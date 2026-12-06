#define _POSIX_C_SOURCE 200809L
#include "leanalign.h"

#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

/*
 * Gate 2: 100,000+ Primitive Equivalence Fuzzing Suite
 * Verifies bit-for-bit identity between all 12 C `@[extern]` SIMD micro-kernels
 * (`SCALAR` and `AVX2`/`AVX512BW`/`NEON` dispatch paths) and Lean `@[noinline] *_pureSpec`
 * across random, block-boundary (63/64/65/127/128/129), unaligned-tail, LCP/LCS suffix,
 * Ukkonen k-threshold cutoffs, BiWFA 3x3 `(stIn, tc)` boundary states, and
 * narrow-lane saturation-boundary (254/255/256 and 65534/65535/65536) inputs.
 */

static uint64_t splitmix64(uint64_t* state) {
    uint64_t z = (*state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static void encode_simple_subspec(uint8_t out[8], int32_t match_sc, int32_t neg_mis_sc) {
    uint32_t m = (uint32_t)match_sc;
    uint32_t x = (uint32_t)neg_mis_sc;
    out[0] = (uint8_t)(m & 0xFFu);
    out[1] = (uint8_t)((m >> 8) & 0xFFu);
    out[2] = (uint8_t)((m >> 16) & 0xFFu);
    out[3] = (uint8_t)((m >> 24) & 0xFFu);
    out[4] = (uint8_t)(x & 0xFFu);
    out[5] = (uint8_t)((x >> 8) & 0xFFu);
    out[6] = (uint8_t)((x >> 16) & 0xFFu);
    out[7] = (uint8_t)((x >> 24) & 0xFFu);
}

static void fail_case(
    const char* label, size_t iter, int isa_mode, uint64_t mask,
    size_t q_len, size_t t_len, int32_t match_sc, int32_t neg_mis_sc,
    uint32_t g_open, uint32_t g_ext, uint8_t mode) {
    fprintf(stderr,
            "PRIMITIVE EQUIV MISMATCH [%s] iter=%zu isa=%d mask=0x%llx "
            "q_len=%zu t_len=%zu match=%d mis=%d open=%u ext=%u mode=%u\n",
            label, iter, isa_mode, (unsigned long long)mask,
            q_len, t_len, match_sc, neg_mis_sc, g_open, g_ext, (unsigned)mode);
    abort();
}

typedef struct {
    int isa_mode;
    size_t start_iter;
    size_t end_iter;
} fuzz_worker_arg_t;

static void* fuzz_worker_main(void* raw_arg) {
    const fuzz_worker_arg_t* arg = (const fuzz_worker_arg_t*)raw_arg;
    uint8_t q[300];
    uint8_t t[300];
    uint8_t sub8[8];

    for (size_t iter = arg->start_iter; iter < arg->end_iter; ++iter) {
        uint64_t rng = 0x20261205BEEFCAFEULL ^ ((uint64_t)arg->isa_mode << 32) ^ (uint64_t)iter;
        uint64_t r0 = splitmix64(&rng);
        size_t ql, tl;
        if ((iter & 7u) == 0u) {
            /* Multi-block sizes up to 140 bp */
            ql = 60u + (size_t)(r0 % 80u);
            tl = 60u + (size_t)((r0 >> 8) % 80u);
        } else {
            ql = (size_t)(r0 % 52u);
            tl = (size_t)((r0 >> 8) % 52u);
        }

        int alpha_kind = (int)((r0 >> 16) & 3u);
        for (size_t k = 0; k < ql; ++k) {
            uint64_t rv = splitmix64(&rng);
            if (alpha_kind == 0) q[k] = (uint8_t)"ACGT"[rv & 3u];
            else if (alpha_kind == 1) q[k] = (uint8_t)"AT"[rv & 1u];
            else q[k] = (uint8_t)(rv & 0xFFu);
        }
        if ((r0 & 32u) != 0u && ql > 0 && tl > 0) {
            /* Shared prefix and/or suffix to exercise SIMD LCP & LCS */
            size_t min_l = (ql < tl) ? ql : tl;
            size_t pref = (size_t)((r0 >> 20) % (min_l / 2u + 1u));
            size_t suff = (size_t)((r0 >> 26) % (min_l - pref + 1u));
            for (size_t k = 0; k < pref; ++k) t[k] = q[k];
            for (size_t k = pref; k < tl - suff; ++k) {
                uint64_t rv = splitmix64(&rng);
                t[k] = (alpha_kind == 0) ? (uint8_t)"ACGT"[rv & 3u] : (uint8_t)(rv & 0xFFu);
            }
            for (size_t k = 0; k < suff; ++k) {
                t[tl - 1u - k] = q[ql - 1u - k];
            }
        } else {
            for (size_t k = 0; k < tl; ++k) {
                uint64_t rv = splitmix64(&rng);
                if (alpha_kind == 0) t[k] = (uint8_t)"ACGT"[rv & 3u];
                else if (alpha_kind == 1) t[k] = (uint8_t)"AT"[rv & 1u];
                else t[k] = (uint8_t)(rv & 0xFFu);
            }
        }

        uint64_t r1 = splitmix64(&rng);
        int32_t match_sc = (int32_t)((int)(r1 % 12u) - 2);     /* [-2 .. +9] */
        int32_t neg_mis  = -(int32_t)((r1 >> 8) % 12u);        /* [-11 .. 0] */
        if ((iter % 32u) == 0u) {
            /* Occasional large scores to trigger 8-bit -> 16-bit -> overflow paths */
            match_sc = (int32_t)(200 + (r1 % 1600u));
        }
        encode_simple_subspec(sub8, match_sc, neg_mis);

        uint32_t g_open = (uint32_t)((r1 >> 16) % 8u);         /* includes 0! */
        uint32_t g_ext  = (uint32_t)((r1 >> 24) % 5u);         /* includes 0! */
        uint8_t mode    = (uint8_t)((r1 >> 32) % 9u);          /* covers all 3 Myers modes & 3x3 BiWFA (stIn, tc)! */
        uint64_t q_off  = (ql > 0) ? ((r1 >> 40) % (ql + 2u)) : 0ULL;
        uint64_t t_off  = (tl > 0) ? ((r1 >> 48) % (tl + 2u)) : 0ULL;
        uint64_t t_slice = (tl > 0) ? ((r1 >> 56) % (tl + 2u)) : 0ULL;

        uint64_t mask = 0;
        leanalign_status_t st = leanalign_debug_simd_equiv_check(
            q, ql, t, tl, sub8, 8u, q_off, t_off, t_slice, g_open, g_ext, mode, &mask);
        if (st != LEANALIGN_OK || mask != 0ULL) {
            fail_case("random_fuzz", iter, arg->isa_mode, mask,
                      ql, tl, match_sc, neg_mis, g_open, g_ext, mode);
        }

        if ((iter & 15u) == 0u) {
            uint64_t q_slice = (ql > (size_t)q_off) ? (uint64_t)(ql - (size_t)q_off) : 0ULL;
            uint64_t max_d = ((iter & 31u) == 0u) ? UINT64_MAX : (uint64_t)((r1 >> 20) % 12u);
            uint32_t tx = (uint32_t)((r1 >> 28) % 5u);         /* includes 0 guard! */
            uint32_t to = (uint32_t)((r1 >> 34) % 6u);
            uint32_t te = (uint32_t)((r1 >> 38) % 4u);         /* includes 0 guard! */
            uint32_t max_steps = ((iter & 63u) == 0u) ? 536870912u : (uint32_t)((r1 >> 44) % 32u);
            uint8_t st_in = (uint8_t)(mode % 3u);
            uint8_t tc    = (uint8_t)((mode / 3u) % 3u);
            uint64_t mask_m4 = 0;
            leanalign_status_t st2 = leanalign_debug_simd_equiv_check_m4(
                q, ql, q_off, q_slice, t, tl, t_off, t_slice,
                max_d, tx, to, te, max_steps, st_in, tc, &mask_m4);
            if (st2 != LEANALIGN_OK || mask_m4 != 0ULL) {
                fail_case("m4_explicit_bounds", iter, arg->isa_mode, mask_m4,
                          ql, tl, (int32_t)tx, (int32_t)to, te, max_steps, mode);
            }
        }
    }
    return NULL;
}

static size_t run_suite_for_isa(int isa_mode, const char* isa_name, size_t random_iters) {
    if (leanalign_debug_set_simd_isa(isa_mode) != LEANALIGN_OK) {
        printf("[Gate 2] ISA mode %d (%s) not supported on host CPU; skipping.\n", isa_mode, isa_name);
        fflush(stdout);
        return 0;
    }

    size_t total_cases = 0;
    uint8_t q[300];
    uint8_t t[300];
    uint8_t sub8[8];

    /* 1. Explicit saturation-boundary tests around 8-bit (254/255/256) and 16-bit (65534/65535/65536). */
    const int sat_targets[] = {
        0, 1, 127, 128, 240, 248, 250, 251, 252, 253, 254, 255, 256, 257, 260, 512,
        32767, 32768, 65000, 65520, 65530, 65533, 65534, 65535, 65536, 65537, 70000
    };
    const int num_sat = (int)(sizeof(sat_targets) / sizeof(sat_targets[0]));
    for (int si = 0; si < num_sat; ++si) {
        int target_score = sat_targets[si];
        int32_t match_sc = (target_score <= 300) ? 1 : 257;
        size_t L = (target_score == 0) ? 0u : (size_t)((target_score + match_sc - 1) / match_sc);
        if (L > 270u) L = 270u;
        memset(q, 'A', L);
        memset(t, 'A', L);
        for (int bias_v = 0; bias_v <= 8; bias_v += 4) {
            encode_simple_subspec(sub8, match_sc, -bias_v);
            for (uint8_t mode = 0; mode <= 2; ++mode) {
                uint64_t mask = 0;
                leanalign_status_t st = leanalign_debug_simd_equiv_check(
                    q, L, t, L, sub8, 8u, 0u, 0u, (uint64_t)L, 4u, 1u, mode, &mask);
                if (st != LEANALIGN_OK || mask != 0ULL) {
                    fail_case("saturation_boundary", total_cases, isa_mode, mask,
                              L, L, match_sc, -bias_v, 4u, 1u, mode);
                }
                ++total_cases;
            }
        }
    }

    /* 2. Explicit SIMD & Myers block-boundary lengths: 0,1,7,8,9,15,16,17,31,32,33,63,64,65,127,128,129,191,192,193 */
    const size_t bnd_lens[] = {
        0, 1, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 191, 192, 193
    };
    const size_t num_bnd = sizeof(bnd_lens) / sizeof(bnd_lens[0]);
    uint64_t bnd_rng = 0x123456789ABCDEF0ULL;
    for (size_t i = 0; i < num_bnd; ++i) {
        for (size_t j = 0; j < num_bnd; ++j) {
            size_t ql = bnd_lens[i];
            size_t tl = bnd_lens[j];
            for (size_t k = 0; k < ql; ++k) q[k] = (uint8_t)"ACGT"[splitmix64(&bnd_rng) & 3u];
            for (size_t k = 0; k < tl; ++k) t[k] = (uint8_t)"ACGT"[splitmix64(&bnd_rng) & 3u];
            size_t pref = (ql < tl ? ql : tl) / 2u;
            if (pref > 0 && ((i + j) & 1u) == 0u) {
                memcpy(t, q, pref);
            }
            encode_simple_subspec(sub8, 2, -4);
            uint8_t mode = (uint8_t)((i + j) % 3u);
            uint64_t q_off = (ql > 3u) ? (uint64_t)(i % 3u) : 0ULL;
            uint64_t t_off = (tl > 3u) ? (uint64_t)(j % 3u) : 0ULL;
            uint64_t mask = 0;
            leanalign_status_t st = leanalign_debug_simd_equiv_check(
                q, ql, t, tl, sub8, 8u, q_off, t_off, (uint64_t)tl, 4u, 2u, mode, &mask);
            if (st != LEANALIGN_OK || mask != 0ULL) {
                fail_case("block_boundary", total_cases, isa_mode, mask,
                          ql, tl, 2, -4, 4u, 2u, mode);
            }
            ++total_cases;
        }
    }

    /* 3. Custom 256x256 matrix (`262144` bytes) checks including negative/positive asymmetric entries. */
    uint8_t* custom256 = (uint8_t*)malloc(262144u);
    if (custom256 == NULL) abort();
    for (size_t idx = 0; idx < 65536u; ++idx) {
        int32_t v = (int32_t)((int)(idx % 17u) - 9);
        uint32_t u = (uint32_t)v;
        custom256[4u * idx + 0u] = (uint8_t)(u & 0xFFu);
        custom256[4u * idx + 1u] = (uint8_t)((u >> 8) & 0xFFu);
        custom256[4u * idx + 2u] = (uint8_t)((u >> 16) & 0xFFu);
        custom256[4u * idx + 3u] = (uint8_t)((u >> 24) & 0xFFu);
    }
    for (size_t c = 0; c < 200u; ++c) {
        size_t ql = (size_t)(splitmix64(&bnd_rng) % 96u);
        size_t tl = (size_t)(splitmix64(&bnd_rng) % 96u);
        for (size_t k = 0; k < ql; ++k) q[k] = (uint8_t)(splitmix64(&bnd_rng) & 0xFFu);
        for (size_t k = 0; k < tl; ++k) t[k] = (uint8_t)(splitmix64(&bnd_rng) & 0xFFu);
        uint64_t mask = 0;
        leanalign_status_t st = leanalign_debug_simd_equiv_check(
            q, ql, t, tl, custom256, 262144u, 0u, 0u, (uint64_t)tl,
            (uint32_t)(c % 6u), (uint32_t)((c % 3u) + 1u), (uint8_t)(c % 3u), &mask);
        if (st != LEANALIGN_OK || mask != 0ULL) {
            fail_case("custom256_matrix", total_cases, isa_mode, mask,
                      ql, tl, 0, 0, (uint32_t)(c % 6u), (uint32_t)((c % 3u) + 1u), (uint8_t)(c % 3u));
        }
        ++total_cases;
    }
    free(custom256);

    /* 4. Parallel 16-thread high-volume randomized fuzzing across alphabets, gapOpen=0, gapExtend=0, and all modes. */
    enum { NUM_WORKERS = 16 };
    pthread_t tids[NUM_WORKERS];
    fuzz_worker_arg_t args[NUM_WORKERS];
    size_t chunk = (random_iters + NUM_WORKERS - 1u) / NUM_WORKERS;
    size_t spawned = 0;
    for (size_t w = 0; w < NUM_WORKERS; ++w) {
        size_t s = w * chunk;
        if (s >= random_iters) break;
        size_t e = s + chunk;
        if (e > random_iters) e = random_iters;
        args[w].isa_mode = isa_mode;
        args[w].start_iter = s;
        args[w].end_iter = e;
        if (pthread_create(&tids[w], NULL, fuzz_worker_main, &args[w]) != 0) abort();
        ++spawned;
    }
    for (size_t w = 0; w < spawned; ++w) {
        (void)pthread_join(tids[w], NULL);
    }
    total_cases += random_iters;

    printf("[Gate 2] Passed %zu bit-for-bit primitive equivalence cases under ISA='%s' "
           "(%zu total 12-primitive invocations).\n",
           total_cases, leanalign_simd_isa(), total_cases * 12u);
    fflush(stdout);
    return total_cases;
}

int main(void) {
#if defined(__SANITIZE_ADDRESS__)
    const size_t per_isa_iters = 6000u;
#else
    const size_t per_isa_iters = 52000u;
#endif
    size_t total = 0;
    total += run_suite_for_isa(1, "scalar", per_isa_iters);
    total += run_suite_for_isa(2, "avx2", per_isa_iters);
    total += run_suite_for_isa(3, "avx512bw", per_isa_iters);
    total += run_suite_for_isa(4, "neon", per_isa_iters);

    /* Restore auto SIMD dispatch */
    (void)leanalign_debug_set_simd_isa(0);

#if !defined(__SANITIZE_ADDRESS__)
    if (total < 100000u) {
        fprintf(stderr, "Expected >= 100,000 cases, ran %zu\n", total);
        return 1;
    }
#endif
    printf("[Gate 2] ALL %zu primitive equivalence fuzzing cases (%zu primitive checks across all 12 kernels) PASSED 100%%!\n",
           total, total * 12u);
    fflush(stdout);
    return 0;
}
