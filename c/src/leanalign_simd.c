#include "leanalign.h"
#include "leanalign_workspace.h"

#include <lean/lean.h>
#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>
#include <stdlib.h>
#include <string.h>

#if defined(__x86_64__) || defined(_M_X64)
  #include <immintrin.h>
  #define LEANALIGN_ARCH_X86_64 1
#elif defined(__aarch64__) || defined(_M_ARM64)
  #include <arm_neon.h>
  #define LEANALIGN_ARCH_ARM64 1
#endif

/* =========================================================================
 * Runtime SIMD ISA Detection & Debug Dispatch Selector (Zero SIGILL)
 * ========================================================================= */

#define LEANALIGN_ISA_AUTO     0
#define LEANALIGN_ISA_SCALAR   1
#define LEANALIGN_ISA_AVX2     2
#define LEANALIGN_ISA_AVX512BW 3
#define LEANALIGN_ISA_NEON     4

#define LEANALIGN_SIMD_OVERFLOW_FLAG (1ULL << 63)
#define LEANALIGN_NW_NEG_INF32       (-1073741824)

static atomic_int g_detected_isa = 0;
static atomic_int g_override_isa = LEANALIGN_ISA_AUTO;

static int detect_host_isa(void) {
    int cached = atomic_load_explicit(&g_detected_isa, memory_order_acquire);
    if (cached != 0) {
        return cached;
    }
    int detected = LEANALIGN_ISA_SCALAR;
#if defined(LEANALIGN_ARCH_X86_64) && (defined(__GNUC__) || defined(__clang__))
    __builtin_cpu_init();
    if (__builtin_cpu_supports("avx512bw") &&
        __builtin_cpu_supports("avx512vl") &&
        __builtin_cpu_supports("bmi2") &&
        __builtin_cpu_supports("popcnt")) {
        detected = LEANALIGN_ISA_AVX512BW;
    } else if (__builtin_cpu_supports("avx2") &&
               __builtin_cpu_supports("bmi2") &&
               __builtin_cpu_supports("popcnt")) {
        detected = LEANALIGN_ISA_AVX2;
    }
#elif defined(LEANALIGN_ARCH_ARM64)
    detected = LEANALIGN_ISA_NEON;
#endif
    atomic_store_explicit(&g_detected_isa, detected, memory_order_release);
    return detected;
}

static inline int active_simd_isa(void) {
    int ov = atomic_load_explicit(&g_override_isa, memory_order_relaxed);
    if (ov != LEANALIGN_ISA_AUTO) {
        return ov;
    }
    return detect_host_isa();
}

LEANALIGN_API const char* leanalign_simd_isa(void) {
    switch (active_simd_isa()) {
        case LEANALIGN_ISA_AVX512BW: return "avx512bw";
        case LEANALIGN_ISA_AVX2:     return "avx2";
        case LEANALIGN_ISA_NEON:     return "neon";
        default:                     return "scalar";
    }
}

LEANALIGN_API leanalign_status_t leanalign_debug_set_simd_isa(int isa_mode) {
    int host = detect_host_isa();
    if (isa_mode == LEANALIGN_ISA_AUTO || isa_mode == LEANALIGN_ISA_SCALAR) {
        atomic_store_explicit(&g_override_isa, isa_mode, memory_order_release);
        return LEANALIGN_OK;
    }
#if defined(LEANALIGN_ARCH_X86_64)
    if (isa_mode == LEANALIGN_ISA_AVX2 &&
        (host == LEANALIGN_ISA_AVX2 || host == LEANALIGN_ISA_AVX512BW)) {
        atomic_store_explicit(&g_override_isa, LEANALIGN_ISA_AVX2, memory_order_release);
        return LEANALIGN_OK;
    }
    if (isa_mode == LEANALIGN_ISA_AVX512BW && host == LEANALIGN_ISA_AVX512BW) {
        atomic_store_explicit(&g_override_isa, LEANALIGN_ISA_AVX512BW, memory_order_release);
        return LEANALIGN_OK;
    }
#elif defined(LEANALIGN_ARCH_ARM64)
    if (isa_mode == LEANALIGN_ISA_NEON && host == LEANALIGN_ISA_NEON) {
        atomic_store_explicit(&g_override_isa, LEANALIGN_ISA_NEON, memory_order_release);
        return LEANALIGN_OK;
    }
#endif
    return LEANALIGN_ERR_UNSUPPORTED_MODE;
}

/* Legacy M0/M2 helper retained for binary symbol continuity. */
uint32_t leanalign_internal_neq_mask8(uint64_t a, uint64_t b) {
    uint64_t diff = a ^ b;
    uint32_t mask = 0;
    for (unsigned i = 0; i < 8; ++i) {
        if (((diff >> (i * 8)) & 0xFFu) != 0) {
            mask |= (1u << i);
        }
    }
    return mask;
}

/* =========================================================================
 * Endian-Safe Unaligned Load/Store Helpers
 * ========================================================================= */

static inline uint32_t load_u32_le(const uint8_t* p) {
    return (uint32_t)p[0] |
           ((uint32_t)p[1] << 8) |
           ((uint32_t)p[2] << 16) |
           ((uint32_t)p[3] << 24);
}

static inline int32_t load_i32_le(const uint8_t* p) {
    return (int32_t)load_u32_le(p);
}

static inline void store_u32_le(uint8_t* p, uint32_t v) {
    p[0] = (uint8_t)(v & 0xFFu);
    p[1] = (uint8_t)((v >> 8) & 0xFFu);
    p[2] = (uint8_t)((v >> 16) & 0xFFu);
    p[3] = (uint8_t)((v >> 24) & 0xFFu);
}

static inline void store_u64_le(uint8_t* p, uint64_t v) {
    store_u32_le(p, (uint32_t)(v & 0xFFFFFFFFULL));
    store_u32_le(p + 4, (uint32_t)(v >> 32));
}

/* =========================================================================
 * Primitive 1: `leanalign_simd_lcp_skip`
 * ========================================================================= */

static uint64_t lcp_skip_scalar(const uint8_t* qp, const uint8_t* tp, size_t rem) {
    size_t i = 0;
    while (i + 8u <= rem) {
        uint64_t wq = 0, wt = 0;
        memcpy(&wq, qp + i, 8u);
        memcpy(&wt, tp + i, 8u);
        uint64_t diff = wq ^ wt;
        if (diff != 0ULL) {
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            return (uint64_t)(i + ((size_t)__builtin_ctzll(diff) >> 3));
#else
            break;
#endif
        }
        i += 8u;
    }
    while (i < rem && qp[i] == tp[i]) {
        ++i;
    }
    return (uint64_t)i;
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2,bmi2,popcnt")))
static uint64_t lcp_skip_avx2(const uint8_t* qp, const uint8_t* tp, size_t rem) {
    size_t i = 0;
    while (i + 32u <= rem) {
        __m256i vq = _mm256_loadu_si256((const __m256i*)(qp + i));
        __m256i vt = _mm256_loadu_si256((const __m256i*)(tp + i));
        uint32_t eq_mask = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(vq, vt));
        if (eq_mask != 0xFFFFFFFFu) {
            return (uint64_t)(i + (size_t)__builtin_ctz(~eq_mask));
        }
        i += 32u;
    }
    return (uint64_t)i + lcp_skip_scalar(qp + i, tp + i, rem - i);
}

__attribute__((target("avx512bw,avx512vl,bmi2,popcnt")))
static uint64_t lcp_skip_avx512(const uint8_t* qp, const uint8_t* tp, size_t rem) {
    size_t i = 0;
    while (i + 64u <= rem) {
        __m512i vq = _mm512_loadu_si512((const void*)(qp + i));
        __m512i vt = _mm512_loadu_si512((const void*)(tp + i));
        uint64_t eq_mask = (uint64_t)_mm512_cmpeq_epi8_mask(vq, vt);
        if (eq_mask != ~0ULL) {
            return (uint64_t)(i + (size_t)__builtin_ctzll(~eq_mask));
        }
        i += 64u;
    }
    return (uint64_t)i + lcp_skip_avx2(qp + i, tp + i, rem - i);
}
#elif defined(LEANALIGN_ARCH_ARM64)
static uint64_t lcp_skip_neon(const uint8_t* qp, const uint8_t* tp, size_t rem) {
    size_t i = 0;
    while (i + 16u <= rem) {
        uint8x16_t vq = vld1q_u8(qp + i);
        uint8x16_t vt = vld1q_u8(tp + i);
        uint8x16_t neq = vmvnq_u8(vceqq_u8(vq, vt));
        if (vmaxvq_u8(neq) != 0) {
            break;
        }
        i += 16u;
    }
    return (uint64_t)i + lcp_skip_scalar(qp + i, tp + i, rem - i);
}
#endif

uint64_t leanalign_simd_lcp_skip(
    b_lean_obj_arg q, uint64_t qOff, b_lean_obj_arg t, uint64_t tOff) {
    size_t q_len = lean_sarray_size(q);
    size_t t_len = lean_sarray_size(t);
    if (qOff >= (uint64_t)q_len || tOff >= (uint64_t)t_len) {
        return 0ULL;
    }
    size_t q_rem = q_len - (size_t)qOff;
    size_t t_rem = t_len - (size_t)tOff;
    size_t rem = (q_rem < t_rem) ? q_rem : t_rem;
    const uint8_t* qp = lean_sarray_cptr(q) + (size_t)qOff;
    const uint8_t* tp = lean_sarray_cptr(t) + (size_t)tOff;

    int isa = active_simd_isa();
#if defined(LEANALIGN_ARCH_X86_64)
    if (isa == LEANALIGN_ISA_AVX512BW) {
        return lcp_skip_avx512(qp, tp, rem);
    }
    if (isa == LEANALIGN_ISA_AVX2) {
        return lcp_skip_avx2(qp, tp, rem);
    }
#elif defined(LEANALIGN_ARCH_ARM64)
    if (isa == LEANALIGN_ISA_NEON) {
        return lcp_skip_neon(qp, tp, rem);
    }
#endif
    return lcp_skip_scalar(qp, tp, rem);
}

/* =========================================================================
 * Primitive 2: `leanalign_simd_hamming`
 * ========================================================================= */

static uint64_t hamming_scalar(const uint8_t* qp, const uint8_t* tp, size_t limit) {
    uint64_t acc = 0;
    for (size_t i = 0; i < limit; ++i) {
        acc += (uint64_t)(qp[i] != tp[i]);
    }
    return acc;
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2,bmi2,popcnt")))
static uint64_t hamming_avx2(const uint8_t* qp, const uint8_t* tp, size_t limit) {
    size_t i = 0;
    uint64_t acc = 0;
    while (i + 32u <= limit) {
        __m256i vq = _mm256_loadu_si256((const __m256i*)(qp + i));
        __m256i vt = _mm256_loadu_si256((const __m256i*)(tp + i));
        uint32_t eq_mask = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(vq, vt));
        acc += (uint64_t)__builtin_popcount(~eq_mask);
        i += 32u;
    }
    return acc + hamming_scalar(qp + i, tp + i, limit - i);
}

__attribute__((target("avx512bw,avx512vl,bmi2,popcnt")))
static uint64_t hamming_avx512(const uint8_t* qp, const uint8_t* tp, size_t limit) {
    size_t i = 0;
    uint64_t acc = 0;
    while (i + 64u <= limit) {
        __m512i vq = _mm512_loadu_si512((const void*)(qp + i));
        __m512i vt = _mm512_loadu_si512((const void*)(tp + i));
        uint64_t eq_mask = (uint64_t)_mm512_cmpeq_epi8_mask(vq, vt);
        acc += (uint64_t)__builtin_popcountll(~eq_mask);
        i += 64u;
    }
    return acc + hamming_avx2(qp + i, tp + i, limit - i);
}
#elif defined(LEANALIGN_ARCH_ARM64)
static uint64_t hamming_neon(const uint8_t* qp, const uint8_t* tp, size_t limit) {
    size_t i = 0;
    uint64_t acc = 0;
    const uint8x16_t ones = vdupq_n_u8(1);
    while (i + 16u <= limit) {
        uint8x16_t vq = vld1q_u8(qp + i);
        uint8x16_t vt = vld1q_u8(tp + i);
        uint8x16_t neq = vandq_u8(vmvnq_u8(vceqq_u8(vq, vt)), ones);
        acc += (uint64_t)vaddlvq_u8(neq);
        i += 16u;
    }
    return acc + hamming_scalar(qp + i, tp + i, limit - i);
}
#endif

uint64_t leanalign_simd_hamming(b_lean_obj_arg q, b_lean_obj_arg t) {
    size_t q_len = lean_sarray_size(q);
    size_t t_len = lean_sarray_size(t);
    size_t limit = (q_len < t_len) ? q_len : t_len;
    const uint8_t* qp = lean_sarray_cptr(q);
    const uint8_t* tp = lean_sarray_cptr(t);

    int isa = active_simd_isa();
#if defined(LEANALIGN_ARCH_X86_64)
    if (isa == LEANALIGN_ISA_AVX512BW) {
        return hamming_avx512(qp, tp, limit);
    }
    if (isa == LEANALIGN_ISA_AVX2) {
        return hamming_avx2(qp, tp, limit);
    }
#elif defined(LEANALIGN_ARCH_ARM64)
    if (isa == LEANALIGN_ISA_NEON) {
        return hamming_neon(qp, tp, limit);
    }
#endif
    return hamming_scalar(qp, tp, limit);
}

/* =========================================================================
 * Multi-Block 64-Bit Myers Core (Primitives 3, 4, 5)
 * Exact register algebra certified by `LeanAlign.Primitives.BitVecSimd.myersStep64`.
 * ========================================================================= */

static inline void myers_step64(
    uint64_t P, uint64_t M, uint64_t Eq, uint64_t hinP, uint64_t hinN,
    uint64_t* Pout, uint64_t* Mout, uint64_t* Ph_out, uint64_t* Mh_out) {
    uint64_t Xv  = Eq | M;
    uint64_t EqH = Eq | hinN;
    uint64_t Xh  = (((EqH & P) + P) ^ P) | EqH;
    uint64_t Ph  = M | ~(Xh | P);
    uint64_t Mh  = P & Xh;
    uint64_t PhS = (Ph << 1) | hinP;
    uint64_t MhS = (Mh << 1) | hinN;
    *Pout   = MhS | ~(Xv | PhS);
    *Mout   = PhS & Xv;
    *Ph_out = Ph;
    *Mh_out = Mh;
}

/* Populate sparse rows `peq[ch * nBlk + b]` from `q` (assumes `peq` starts all-zero). */
static inline void myers_peq_setup(uint64_t* peq, const uint8_t* qp, size_t q_len, size_t nBlk) {
    for (size_t i = 0; i < q_len; ++i) {
        peq[(size_t)qp[i] * nBlk + (i >> 6)] |= (1ULL << (i & 63u));
    }
}

/* Restore zero invariant on `peq` in O(q_len) without touching untouched alphabet rows. */
static inline void myers_peq_clear(uint64_t* peq, const uint8_t* qp, size_t q_len, size_t nBlk) {
    for (size_t i = 0; i < q_len; ++i) {
        peq[(size_t)qp[i] * nBlk + (i >> 6)] = 0ULL;
    }
}

static uint64_t myers_score_impl(
    const uint8_t* qp, size_t q_len,
    const uint8_t* tp, size_t t_len,
    uint8_t mode) {
    if (q_len == 0) {
        if (mode == 0) {
            return (((uint64_t)t_len) << 32) | ((uint64_t)t_len);
        }
        return 0ULL;
    }

    const size_t nBlk = (q_len + 63u) / 64u;
    const unsigned remBit = (unsigned)((q_len - 1u) & 63u);
    const uint64_t hinP0 = (mode != 2u) ? 1ULL : 0ULL;
    const int trackMin = (mode != 0u);

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    uint64_t stack_peq[256];
    uint64_t* peq = NULL;
    int heap_fallback_peq = 0;

    if (nBlk == 1u) {
        memset(stack_peq, 0, sizeof(stack_peq));
        peq = stack_peq;
    } else if (ws != NULL) {
        peq = leanalign_ws_get_peq_zeroed(ws, 256u * nBlk);
    }
    if (peq == NULL) {
        peq = (uint64_t*)calloc(256u * nBlk, sizeof(uint64_t));
        if (peq == NULL) {
            return 0ULL;
        }
        heap_fallback_peq = 1;
    }

    myers_peq_setup(peq, qp, q_len, nBlk);

    size_t score = q_len;
    size_t bestD = q_len;
    size_t bestEnd = 0;

    if (nBlk == 1u) {
        uint64_t P0 = ~0ULL, M0 = 0ULL;
        for (size_t j = 0; j < t_len; ++j) {
            uint64_t Ph, Mh;
            myers_step64(P0, M0, peq[tp[j]], hinP0, 0ULL, &P0, &M0, &Ph, &Mh);
            score += (size_t)((Ph >> remBit) & 1ULL) - (size_t)((Mh >> remBit) & 1ULL);
            if (trackMin) {
                if (score < bestD) { bestD = score; bestEnd = j + 1u; }
            } else {
                bestD = score; bestEnd = j + 1u;
            }
        }
    } else if (nBlk == 2u) {
        uint64_t P0 = ~0ULL, M0 = 0ULL;
        uint64_t P1 = ~0ULL, M1 = 0ULL;
        for (size_t j = 0; j < t_len; ++j) {
            const uint64_t* eqRow = peq + (size_t)tp[j] * 2u;
            uint64_t Ph0, Mh0, Ph1, Mh1;
            myers_step64(P0, M0, eqRow[0], hinP0, 0ULL, &P0, &M0, &Ph0, &Mh0);
            myers_step64(P1, M1, eqRow[1], (Ph0 >> 63) & 1ULL, (Mh0 >> 63) & 1ULL, &P1, &M1, &Ph1, &Mh1);
            score += (size_t)((Ph1 >> remBit) & 1ULL) - (size_t)((Mh1 >> remBit) & 1ULL);
            if (trackMin) {
                if (score < bestD) { bestD = score; bestEnd = j + 1u; }
            } else {
                bestD = score; bestEnd = j + 1u;
            }
        }
    } else if (nBlk == 3u) {
        /* Register-resident 3-block fast path covering 129..192 bp (including 150 bp Illumina reads). */
        uint64_t P0 = ~0ULL, M0 = 0ULL;
        uint64_t P1 = ~0ULL, M1 = 0ULL;
        uint64_t P2 = ~0ULL, M2 = 0ULL;
        for (size_t j = 0; j < t_len; ++j) {
            const uint64_t* eqRow = peq + (size_t)tp[j] * 3u;
            uint64_t Ph0, Mh0, Ph1, Mh1, Ph2, Mh2;
            myers_step64(P0, M0, eqRow[0], hinP0, 0ULL, &P0, &M0, &Ph0, &Mh0);
            myers_step64(P1, M1, eqRow[1], (Ph0 >> 63) & 1ULL, (Mh0 >> 63) & 1ULL, &P1, &M1, &Ph1, &Mh1);
            myers_step64(P2, M2, eqRow[2], (Ph1 >> 63) & 1ULL, (Mh1 >> 63) & 1ULL, &P2, &M2, &Ph2, &Mh2);
            score += (size_t)((Ph2 >> remBit) & 1ULL) - (size_t)((Mh2 >> remBit) & 1ULL);
            if (trackMin) {
                if (score < bestD) { bestD = score; bestEnd = j + 1u; }
            } else {
                bestD = score; bestEnd = j + 1u;
            }
        }
    } else if (nBlk == 4u) {
        uint64_t P0 = ~0ULL, M0 = 0ULL;
        uint64_t P1 = ~0ULL, M1 = 0ULL;
        uint64_t P2 = ~0ULL, M2 = 0ULL;
        uint64_t P3 = ~0ULL, M3 = 0ULL;
        for (size_t j = 0; j < t_len; ++j) {
            const uint64_t* eqRow = peq + (size_t)tp[j] * 4u;
            uint64_t Ph0, Mh0, Ph1, Mh1, Ph2, Mh2, Ph3, Mh3;
            myers_step64(P0, M0, eqRow[0], hinP0, 0ULL, &P0, &M0, &Ph0, &Mh0);
            myers_step64(P1, M1, eqRow[1], (Ph0 >> 63) & 1ULL, (Mh0 >> 63) & 1ULL, &P1, &M1, &Ph1, &Mh1);
            myers_step64(P2, M2, eqRow[2], (Ph1 >> 63) & 1ULL, (Mh1 >> 63) & 1ULL, &P2, &M2, &Ph2, &Mh2);
            myers_step64(P3, M3, eqRow[3], (Ph2 >> 63) & 1ULL, (Mh2 >> 63) & 1ULL, &P3, &M3, &Ph3, &Mh3);
            score += (size_t)((Ph3 >> remBit) & 1ULL) - (size_t)((Mh3 >> remBit) & 1ULL);
            if (trackMin) {
                if (score < bestD) { bestD = score; bestEnd = j + 1u; }
            } else {
                bestD = score; bestEnd = j + 1u;
            }
        }
    } else {
        size_t vec_bytes = nBlk * sizeof(uint64_t);
        int heap_fallback_dp = 0;
        uint64_t* vp = NULL;
        uint64_t* vn = NULL;
        if (ws != NULL) {
            leanalign_ws_reset(ws);
            if (leanalign_ws_ensure_capacity(ws, 2u * leanalign_align64(vec_bytes) + 256u)) {
                vp = (uint64_t*)leanalign_ws_alloc64(ws, vec_bytes);
                vn = (uint64_t*)leanalign_ws_alloc64(ws, vec_bytes);
            }
        }
        if (vp == NULL || vn == NULL) {
            vp = (uint64_t*)malloc(vec_bytes);
            vn = (uint64_t*)malloc(vec_bytes);
            heap_fallback_dp = 1;
        }
        memset(vp, 0xFF, vec_bytes);
        memset(vn, 0x00, vec_bytes);

        const size_t lastBlk = nBlk - 1u;
        for (size_t j = 0; j < t_len; ++j) {
            const uint64_t* eqRow = peq + (size_t)tp[j] * nBlk;
            uint64_t hinP = hinP0;
            uint64_t hinN = 0ULL;
            for (size_t b = 0; b < lastBlk; ++b) {
                uint64_t Ph, Mh;
                myers_step64(vp[b], vn[b], eqRow[b], hinP, hinN, &vp[b], &vn[b], &Ph, &Mh);
                hinP = (Ph >> 63) & 1ULL;
                hinN = (Mh >> 63) & 1ULL;
            }
            uint64_t PhLast, MhLast;
            myers_step64(vp[lastBlk], vn[lastBlk], eqRow[lastBlk], hinP, hinN,
                         &vp[lastBlk], &vn[lastBlk], &PhLast, &MhLast);
            score += (size_t)((PhLast >> remBit) & 1ULL) - (size_t)((MhLast >> remBit) & 1ULL);
            if (trackMin) {
                if (score < bestD) { bestD = score; bestEnd = j + 1u; }
            } else {
                bestD = score; bestEnd = j + 1u;
            }
        }

        if (heap_fallback_dp) {
            free(vp);
            free(vn);
        } else if (ws != NULL) {
            leanalign_ws_reset(ws);
        }
    }

    if (heap_fallback_peq) {
        free(peq);
    } else if (nBlk > 1u) {
        myers_peq_clear(peq, qp, q_len, nBlk);
    }

    size_t finalEnd = (mode == 0u) ? t_len : bestEnd;
    return (((uint64_t)bestD) << 32) | (((uint64_t)finalEnd) & 0xFFFFFFFFULL);
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2,bmi2,popcnt")))
static uint64_t myers_score_avx2(
    const uint8_t* qp, size_t q_len,
    const uint8_t* tp, size_t t_len,
    uint8_t mode) {
    return myers_score_impl(qp, q_len, tp, t_len, mode);
}
#endif

uint64_t leanalign_simd_myers_score(b_lean_obj_arg q, b_lean_obj_arg t, uint8_t mode) {
    size_t q_len = lean_sarray_size(q);
    size_t t_len = lean_sarray_size(t);
    const uint8_t* qp = lean_sarray_cptr(q);
    const uint8_t* tp = lean_sarray_cptr(t);
#if defined(LEANALIGN_ARCH_X86_64)
    int isa = active_simd_isa();
    if (isa == LEANALIGN_ISA_AVX2 || isa == LEANALIGN_ISA_AVX512BW) {
        return myers_score_avx2(qp, q_len, tp, t_len, mode);
    }
#endif
    return myers_score_impl(qp, q_len, tp, t_len, mode);
}

/* =========================================================================
 * Primitive 4: `leanalign_simd_myers_end_scores`
 * ========================================================================= */

lean_obj_res leanalign_simd_myers_end_scores(b_lean_obj_arg q, b_lean_obj_arg t, uint8_t mode) {
    size_t q_len = lean_sarray_size(q);
    size_t t_len = lean_sarray_size(t);
    const uint8_t* qp = lean_sarray_cptr(q);
    const uint8_t* tp = lean_sarray_cptr(t);

    size_t out_bytes = 4u * (t_len + 1u);
    lean_object* out_arr = lean_alloc_sarray(1, out_bytes, out_bytes);
    uint8_t* dst = lean_sarray_cptr(out_arr);

    const int hin0Pos = (mode != 2u);
    if (q_len == 0) {
        for (size_t j = 0; j <= t_len; ++j) {
            uint32_t v = hin0Pos ? (uint32_t)j : 0u;
            store_u32_le(dst + 4u * j, v);
        }
        return out_arr;
    }

    const size_t nBlk = (q_len + 63u) / 64u;
    const unsigned remBit = (unsigned)((q_len - 1u) & 63u);
    const uint64_t hinP0 = hin0Pos ? 1ULL : 0ULL;

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    uint64_t stack_peq[256];
    uint64_t* peq = NULL;
    int heap_peq = 0;
    if (nBlk == 1u) {
        memset(stack_peq, 0, sizeof(stack_peq));
        peq = stack_peq;
    } else if (ws != NULL) {
        peq = leanalign_ws_get_peq_zeroed(ws, 256u * nBlk);
    }
    if (peq == NULL) {
        peq = (uint64_t*)calloc(256u * nBlk, sizeof(uint64_t));
        heap_peq = 1;
    }
    myers_peq_setup(peq, qp, q_len, nBlk);

    size_t vec_bytes = nBlk * sizeof(uint64_t);
    int heap_dp = 0;
    uint64_t* vp = NULL;
    uint64_t* vn = NULL;
    if (ws != NULL) {
        leanalign_ws_reset(ws);
        if (leanalign_ws_ensure_capacity(ws, 2u * leanalign_align64(vec_bytes) + 256u)) {
            vp = (uint64_t*)leanalign_ws_alloc64(ws, vec_bytes);
            vn = (uint64_t*)leanalign_ws_alloc64(ws, vec_bytes);
        }
    }
    if (vp == NULL || vn == NULL) {
        vp = (uint64_t*)malloc(vec_bytes);
        vn = (uint64_t*)malloc(vec_bytes);
        heap_dp = 1;
    }
    memset(vp, 0xFF, vec_bytes);
    memset(vn, 0x00, vec_bytes);

    size_t score = q_len;
    store_u32_le(dst, (uint32_t)score);

    const size_t lastBlk = nBlk - 1u;
    for (size_t j = 0; j < t_len; ++j) {
        const uint64_t* eqRow = peq + (size_t)tp[j] * nBlk;
        uint64_t hinP = hinP0;
        uint64_t hinN = 0ULL;
        for (size_t b = 0; b < lastBlk; ++b) {
            uint64_t Ph, Mh;
            myers_step64(vp[b], vn[b], eqRow[b], hinP, hinN, &vp[b], &vn[b], &Ph, &Mh);
            hinP = (Ph >> 63) & 1ULL;
            hinN = (Mh >> 63) & 1ULL;
        }
        uint64_t PhLast, MhLast;
        myers_step64(vp[lastBlk], vn[lastBlk], eqRow[lastBlk], hinP, hinN,
                     &vp[lastBlk], &vn[lastBlk], &PhLast, &MhLast);
        score += (size_t)((PhLast >> remBit) & 1ULL) - (size_t)((MhLast >> remBit) & 1ULL);
        store_u32_le(dst + 4u * (j + 1u), (uint32_t)score);
    }

    if (heap_dp) {
        free(vp);
        free(vn);
    } else if (ws != NULL) {
        leanalign_ws_reset(ws);
    }
    if (heap_peq) {
        free(peq);
    } else if (nBlk > 1u) {
        myers_peq_clear(peq, qp, q_len, nBlk);
    }

    return out_arr;
}

/* =========================================================================
 * Primitive 5: `leanalign_simd_myers_trace_words`
 * ========================================================================= */

lean_obj_res leanalign_simd_myers_trace_words(
    b_lean_obj_arg q, b_lean_obj_arg t, uint64_t tLen, uint8_t mode) {
    size_t q_len = lean_sarray_size(q);
    size_t t_len = lean_sarray_size(t);
    size_t effLen = (tLen < (uint64_t)t_len) ? (size_t)tLen : t_len;
    size_t nBlk = (q_len + 63u) / 64u;

    if (nBlk == 0u || effLen == 0u) {
        return lean_alloc_sarray(1, 0, 0);
    }

    const uint8_t* qp = lean_sarray_cptr(q);
    const uint8_t* tp = lean_sarray_cptr(t);

    size_t out_bytes = 32u * nBlk * effLen;
    lean_object* out_arr = lean_alloc_sarray(1, out_bytes, out_bytes);
    uint8_t* dst = lean_sarray_cptr(out_arr);

    const uint64_t hinP0 = (mode != 2u) ? 1ULL : 0ULL;

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    uint64_t stack_peq[256];
    uint64_t* peq = NULL;
    int heap_peq = 0;
    if (nBlk == 1u) {
        memset(stack_peq, 0, sizeof(stack_peq));
        peq = stack_peq;
    } else if (ws != NULL) {
        peq = leanalign_ws_get_peq_zeroed(ws, 256u * nBlk);
    }
    if (peq == NULL) {
        peq = (uint64_t*)calloc(256u * nBlk, sizeof(uint64_t));
        heap_peq = 1;
    }
    myers_peq_setup(peq, qp, q_len, nBlk);

    size_t vec_bytes = nBlk * sizeof(uint64_t);
    int heap_dp = 0;
    uint64_t* vp = NULL;
    uint64_t* vn = NULL;
    if (ws != NULL) {
        leanalign_ws_reset(ws);
        if (leanalign_ws_ensure_capacity(ws, 2u * leanalign_align64(vec_bytes) + 256u)) {
            vp = (uint64_t*)leanalign_ws_alloc64(ws, vec_bytes);
            vn = (uint64_t*)leanalign_ws_alloc64(ws, vec_bytes);
        }
    }
    if (vp == NULL || vn == NULL) {
        vp = (uint64_t*)malloc(vec_bytes);
        vn = (uint64_t*)malloc(vec_bytes);
        heap_dp = 1;
    }
    memset(vp, 0xFF, vec_bytes);
    memset(vn, 0x00, vec_bytes);

    uint8_t* ptr = dst;
    for (size_t j = 0; j < effLen; ++j) {
        const uint64_t* eqRow = peq + (size_t)tp[j] * nBlk;
        uint64_t hinP = hinP0;
        uint64_t hinN = 0ULL;
        for (size_t b = 0; b < nBlk; ++b) {
            uint64_t Pout, Mout, Ph, Mh;
            myers_step64(vp[b], vn[b], eqRow[b], hinP, hinN, &Pout, &Mout, &Ph, &Mh);
            vp[b] = Pout;
            vn[b] = Mout;
            store_u64_le(ptr + 0u,  Pout);
            store_u64_le(ptr + 8u,  Mout);
            store_u64_le(ptr + 16u, Ph);
            store_u64_le(ptr + 24u, Mh);
            ptr += 32u;
            hinP = (Ph >> 63) & 1ULL;
            hinN = (Mh >> 63) & 1ULL;
        }
    }

    if (heap_dp) {
        free(vp);
        free(vn);
    } else if (ws != NULL) {
        leanalign_ws_reset(ws);
    }
    if (heap_peq) {
        free(peq);
    } else if (nBlk > 1u) {
        myers_peq_clear(peq, qp, q_len, nBlk);
    }

    return out_arr;
}

/* =========================================================================
 * Substitution Spec Bounds Helper (Shared by Primitives 6 & 7)
 * Supports 8B compact `[match32, negMis32]` (O(1)) and 256KB matrix (SIMD/cached).
 * ========================================================================= */

static atomic_uintptr_t g_cached_pers_sub_ptr = 0;
static atomic_uint_fast64_t g_cached_pers_maxpos = 0;
static atomic_uint_fast64_t g_cached_pers_bias = 0;

static void scan_submat_bounds_scalar(
    const uint8_t* sub_ptr, uint64_t* out_maxpos, uint64_t* out_bias) {
    uint64_t mp = 0, mb = 0;
    for (size_t i = 0; i < 65536u; ++i) {
        int64_t v = (int64_t)load_i32_le(sub_ptr + 4u * i);
        if (v > 0 && (uint64_t)v > mp) {
            mp = (uint64_t)v;
        } else if (v < 0 && (uint64_t)(-v) > mb) {
            mb = (uint64_t)(-v);
        }
    }
    *out_maxpos = mp;
    *out_bias = mb;
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2")))
static void scan_submat_bounds_avx2(
    const uint8_t* sub_ptr, uint64_t* out_maxpos, uint64_t* out_bias) {
    __m256i vmax = _mm256_setzero_si256();
    __m256i vmin = _mm256_setzero_si256();
    for (size_t i = 0; i < 65536u; i += 8u) {
        __m256i v = _mm256_loadu_si256((const __m256i*)(sub_ptr + 4u * i));
        vmax = _mm256_max_epi32(vmax, v);
        vmin = _mm256_min_epi32(vmin, v);
    }
    int32_t max_arr[8], min_arr[8];
    _mm256_storeu_si256((__m256i*)max_arr, vmax);
    _mm256_storeu_si256((__m256i*)min_arr, vmin);
    int64_t best_pos = 0, best_neg = 0;
    for (int k = 0; k < 8; ++k) {
        if ((int64_t)max_arr[k] > best_pos) best_pos = (int64_t)max_arr[k];
        if ((int64_t)min_arr[k] < best_neg) best_neg = (int64_t)min_arr[k];
    }
    *out_maxpos = (uint64_t)best_pos;
    *out_bias = (uint64_t)(-best_neg);
}
#endif

static int compute_subspec_bounds(
    b_lean_obj_arg subSpec, uint64_t* out_maxpos, uint64_t* out_bias) {
    size_t sz = lean_sarray_size(subSpec);
    const uint8_t* ptr = lean_sarray_cptr(subSpec);
    if (sz == 8u) {
        int64_t vm = (int64_t)load_i32_le(ptr);
        int64_t vx = (int64_t)load_i32_le(ptr + 4u);
        uint64_t mp = 0, mb = 0;
        if (vm > 0) mp = (uint64_t)vm;
        if (vx > 0 && (uint64_t)vx > mp) mp = (uint64_t)vx;
        if (vm < 0) mb = (uint64_t)(-vm);
        if (vx < 0 && (uint64_t)(-vx) > mb) mb = (uint64_t)(-vx);
        *out_maxpos = mp;
        *out_bias = mb;
        return 1;
    }
    if (sz == 262144u) {
        /* Persistent Lean objects (such as built-in `blosum62MatBytes`) have immutable lifetime. */
        if (lean_is_persistent(subSpec)) {
            uintptr_t key = (uintptr_t)subSpec;
            if (atomic_load_explicit(&g_cached_pers_sub_ptr, memory_order_acquire) == key) {
                *out_maxpos = atomic_load_explicit(&g_cached_pers_maxpos, memory_order_relaxed);
                *out_bias   = atomic_load_explicit(&g_cached_pers_bias, memory_order_relaxed);
                return 1;
            }
            uint64_t mp = 0, mb = 0;
#if defined(LEANALIGN_ARCH_X86_64)
            int isa = active_simd_isa();
            if (isa == LEANALIGN_ISA_AVX2 || isa == LEANALIGN_ISA_AVX512BW) {
                scan_submat_bounds_avx2(ptr, &mp, &mb);
            } else {
                scan_submat_bounds_scalar(ptr, &mp, &mb);
            }
#else
            scan_submat_bounds_scalar(ptr, &mp, &mb);
#endif
            atomic_store_explicit(&g_cached_pers_maxpos, mp, memory_order_relaxed);
            atomic_store_explicit(&g_cached_pers_bias, mb, memory_order_relaxed);
            atomic_store_explicit(&g_cached_pers_sub_ptr, key, memory_order_release);
            *out_maxpos = mp;
            *out_bias = mb;
            return 1;
        }
#if defined(LEANALIGN_ARCH_X86_64)
        int isa = active_simd_isa();
        if (isa == LEANALIGN_ISA_AVX2 || isa == LEANALIGN_ISA_AVX512BW) {
            scan_submat_bounds_avx2(ptr, out_maxpos, out_bias);
            return 1;
        }
#endif
        scan_submat_bounds_scalar(ptr, out_maxpos, out_bias);
        return 1;
    }
    return 0;
}

static inline int32_t eval_subspec_scalar(const uint8_t* sub_ptr, size_t sub_sz, uint8_t a, uint8_t b) {
    if (sub_sz == 8u) {
        return (a == b) ? load_i32_le(sub_ptr) : load_i32_le(sub_ptr + 4u);
    }
    return load_i32_le(sub_ptr + 4u * (((size_t)a << 8) | (size_t)b));
}

/* =========================================================================
 * Primitive 6: `leanalign_simd_gotoh_sw_narrow`
 * Farrar (2007) Striped Smith-Waterman (`8-bit -> 16-bit`) with Lazy Profile
 * Construction and Certified Saturation Escalation.
 * ========================================================================= */

static inline uint16_t sat_add_u16(uint16_t a, uint16_t b) {
    uint32_t s = (uint32_t)a + (uint32_t)b;
    return (s > 65535u) ? (uint16_t)65535u : (uint16_t)s;
}

static inline uint16_t sat_sub_u16(uint16_t a, uint16_t b) {
    return (a > b) ? (uint16_t)(a - b) : (uint16_t)0u;
}

static inline uint16_t max_u16(uint16_t a, uint16_t b) {
    return (a >= b) ? a : b;
}

static uint16_t sw_narrow_scalar_u16(
    const uint8_t* qp, size_t q_len,
    const uint8_t* tp, size_t t_len,
    const uint8_t* sub_ptr, size_t sub_sz,
    uint16_t bias16, uint16_t openExt16, uint16_t ext16) {
    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    size_t row_bytes = (t_len + 1u) * sizeof(uint16_t);
    int heap_dp = 0;
    uint16_t* dpH = NULL;
    uint16_t* dpE = NULL;
    if (ws != NULL) {
        leanalign_ws_reset(ws);
        if (leanalign_ws_ensure_capacity(ws, 2u * (leanalign_align64(row_bytes) + 128u) + 256u)) {
            dpH = (uint16_t*)leanalign_ws_alloc_guarded(ws, row_bytes, 0u);
            dpE = (uint16_t*)leanalign_ws_alloc_guarded(ws, row_bytes, 0u);
        }
    }
    if (dpH == NULL || dpE == NULL) {
        dpH = (uint16_t*)calloc(t_len + 1u, sizeof(uint16_t));
        dpE = (uint16_t*)calloc(t_len + 1u, sizeof(uint16_t));
        heap_dp = 1;
    } else {
        memset(dpH, 0, row_bytes);
        memset(dpE, 0, row_bytes);
    }

    uint16_t best = 0u;
    for (size_t i = 0; i < q_len; ++i) {
        uint8_t qb = qp[i];
        uint16_t diagH = dpH[0];
        uint16_t prevE0 = dpE[0];
        uint16_t e0 = max_u16(sat_sub_u16(diagH, openExt16), sat_sub_u16(prevE0, ext16));
        dpH[0] = 0u;
        dpE[0] = e0;
        uint16_t leftH = 0u;
        uint16_t leftF = 0u;
        for (size_t j = 0; j < t_len; ++j) {
            uint16_t upH = dpH[j + 1u];
            uint16_t upE = dpE[j + 1u];
            int64_t sub_v = (int64_t)eval_subspec_scalar(sub_ptr, sub_sz, qb, tp[j]) + (int64_t)bias16;
            uint16_t subBiased = (sub_v > 0) ? (uint16_t)sub_v : (uint16_t)0u;
            uint16_t mVal = sat_sub_u16(sat_add_u16(diagH, subBiased), bias16);
            uint16_t eVal = max_u16(sat_sub_u16(upH, openExt16), sat_sub_u16(upE, ext16));
            uint16_t fVal = max_u16(sat_sub_u16(leftH, openExt16), sat_sub_u16(leftF, ext16));
            uint16_t hVal = max_u16(mVal, max_u16(eVal, fVal));
            dpH[j + 1u] = hVal;
            dpE[j + 1u] = eVal;
            if (hVal > best) best = hVal;
            diagH = upH;
            leftH = hVal;
            leftF = fVal;
        }
    }

    if (heap_dp) {
        free(dpH);
        free(dpE);
    } else if (ws != NULL) {
        leanalign_ws_reset(ws);
    }
    return best;
}

#if defined(LEANALIGN_ARCH_X86_64)
/* Shift 256-bit vector left by 1 byte across the 128-bit lane boundary (inserting 0 at byte 0). */
__attribute__((target("avx2")))
static inline __m256i avx2_slli256_u8(__m256i v) {
    __m256i lo_to_hi = _mm256_permute2x128_si256(v, v, 0x08);
    return _mm256_alignr_epi8(v, lo_to_hi, 15);
}

/* Shift 256-bit vector left by 2 bytes (1 uint16_t lane) across the 128-bit lane boundary. */
__attribute__((target("avx2")))
static inline __m256i avx2_slli256_u16(__m256i v) {
    __m256i lo_to_hi = _mm256_permute2x128_si256(v, v, 0x08);
    return _mm256_alignr_epi8(v, lo_to_hi, 14);
}

__attribute__((target("avx2")))
static inline uint8_t avx2_hmax_epu8(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i m = _mm_max_epu8(lo, hi);
    m = _mm_max_epu8(m, _mm_srli_si128(m, 8));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 4));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 2));
    m = _mm_max_epu8(m, _mm_srli_si128(m, 1));
    return (uint8_t)_mm_extract_epi8(m, 0);
}

__attribute__((target("avx2")))
static inline uint16_t avx2_hmax_epu16(__m256i v) {
    __m128i lo = _mm256_castsi256_si128(v);
    __m128i hi = _mm256_extracti128_si256(v, 1);
    __m128i m = _mm_max_epu16(lo, hi);
    m = _mm_max_epu16(m, _mm_srli_si128(m, 8));
    m = _mm_max_epu16(m, _mm_srli_si128(m, 4));
    m = _mm_max_epu16(m, _mm_srli_si128(m, 2));
    return (uint16_t)_mm_extract_epi16(m, 0);
}

/*
 * 32-lane 8-bit Farrar (2007) Striped Smith-Waterman (`AVX2`).
 * Uses lazy per-character query profile generation so DNA (`A,C,G,T`) builds only 4 profile rows.
 */
__attribute__((target("avx2")))
static int sw_striped_u8_avx2(
    const uint8_t* qp, size_t q_len,
    const uint8_t* tp, size_t t_len,
    const uint8_t* sub_ptr, size_t sub_sz,
    uint8_t bias8, uint8_t openExt8, uint8_t ext8,
    uint8_t* out_max8) {
    const size_t segLen = (q_len + 31u) / 32u;
    size_t max_alpha = (t_len < 256u) ? (t_len + 1u) : 256u;

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    if (ws == NULL) {
        return 0;
    }
    leanalign_ws_reset(ws);
    size_t vec_arr_bytes = segLen * sizeof(__m256i);
    size_t prof_bytes = max_alpha * vec_arr_bytes;
    size_t total_need = 5u * (leanalign_align64(vec_arr_bytes) + 128u) + leanalign_align64(prof_bytes) + 512u;
    if (!leanalign_ws_ensure_capacity(ws, total_need)) {
        return 0;
    }

    __m256i* pvQStriped  = (__m256i*)leanalign_ws_alloc64(ws, vec_arr_bytes);
    __m256i* pvValidMask = (__m256i*)leanalign_ws_alloc64(ws, vec_arr_bytes);
    __m256i* pvHPrev     = (__m256i*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    __m256i* pvHCurr     = (__m256i*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    __m256i* pvE         = (__m256i*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    __m256i* pvProfBase  = (__m256i*)leanalign_ws_alloc64(ws, prof_bytes);
    if (!pvQStriped || !pvValidMask || !pvHPrev || !pvHCurr || !pvE || !pvProfBase) {
        leanalign_ws_reset(ws);
        return 0;
    }

    for (size_t s = 0; s < segLen; ++s) {
        uint8_t q_tmp[32];
        uint8_t m_tmp[32];
        for (size_t l = 0; l < 32u; ++l) {
            size_t idx = l * segLen + s;
            if (idx < q_len) {
                q_tmp[l] = qp[idx];
                m_tmp[l] = 0xFFu;
            } else {
                q_tmp[l] = 0u;
                m_tmp[l] = 0x00u;
            }
        }
        _mm256_store_si256(&pvQStriped[s], _mm256_loadu_si256((const __m256i*)q_tmp));
        _mm256_store_si256(&pvValidMask[s], _mm256_loadu_si256((const __m256i*)m_tmp));
        _mm256_store_si256(&pvHPrev[s], _mm256_setzero_si256());
        _mm256_store_si256(&pvE[s], _mm256_setzero_si256());
    }

    int16_t prof_slot[256];
    memset(prof_slot, 0xFF, sizeof(prof_slot));
    int next_slot = 0;

    uint8_t simple_match8 = 0u, simple_mis8 = 0u;
    if (sub_sz == 8u) {
        int64_t vm = (int64_t)load_i32_le(sub_ptr) + (int64_t)bias8;
        int64_t vx = (int64_t)load_i32_le(sub_ptr + 4u) + (int64_t)bias8;
        simple_match8 = (vm > 0) ? (uint8_t)vm : 0u;
        simple_mis8   = (vx > 0) ? (uint8_t)vx : 0u;
    }
    const __m256i vSimpleMatch = _mm256_set1_epi8((char)simple_match8);
    const __m256i vSimpleMis   = _mm256_set1_epi8((char)simple_mis8);

    const __m256i vBias  = _mm256_set1_epi8((char)bias8);
    const __m256i vGapOE = _mm256_set1_epi8((char)openExt8);
    const __m256i vGapE  = _mm256_set1_epi8((char)ext8);
    const __m256i vZero  = _mm256_setzero_si256();
    __m256i vMax = vZero;

    for (size_t j = 0; j < t_len; ++j) {
        uint8_t ch = tp[j];
        int slot = prof_slot[ch];
        if (LEAN_UNLIKELY(slot < 0)) {
            slot = next_slot++;
            prof_slot[ch] = (int16_t)slot;
            __m256i* dst_prof = pvProfBase + (size_t)slot * segLen;
            if (sub_sz == 8u) {
                __m256i vCh = _mm256_set1_epi8((char)ch);
                for (size_t s = 0; s < segLen; ++s) {
                    __m256i eq = _mm256_cmpeq_epi8(pvQStriped[s], vCh);
                    __m256i pr = _mm256_blendv_epi8(vSimpleMis, vSimpleMatch, eq);
                    _mm256_store_si256(&dst_prof[s], _mm256_and_si256(pr, pvValidMask[s]));
                }
            } else {
                uint8_t lut[256];
                for (size_t a = 0; a < 256u; ++a) {
                    int64_t sv = (int64_t)load_i32_le(sub_ptr + 4u * ((a << 8) | (size_t)ch)) + (int64_t)bias8;
                    lut[a] = (sv > 0) ? (uint8_t)sv : 0u;
                }
                for (size_t s = 0; s < segLen; ++s) {
                    uint8_t q_tmp[32], p_tmp[32];
                    _mm256_storeu_si256((__m256i*)q_tmp, pvQStriped[s]);
                    for (size_t l = 0; l < 32u; ++l) {
                        p_tmp[l] = lut[q_tmp[l]];
                    }
                    __m256i pr = _mm256_loadu_si256((const __m256i*)p_tmp);
                    _mm256_store_si256(&dst_prof[s], _mm256_and_si256(pr, pvValidMask[s]));
                }
            }
        }
        const __m256i* vProf = pvProfBase + (size_t)slot * segLen;

        /* Pass A: segment sweep `s = 0 .. segLen - 1`. */
        __m256i vDiagH = avx2_slli256_u8(pvHPrev[segLen - 1u]);
        __m256i vF = vZero;
        for (size_t s = 0; s < segLen; ++s) {
            __m256i vHp = pvHPrev[s];
            __m256i vHorizF = _mm256_max_epu8(_mm256_subs_epu8(vHp, vGapOE),
                                              _mm256_subs_epu8(pvE[s], vGapE));
            pvE[s] = vHorizF;

            __m256i vM = _mm256_subs_epu8(_mm256_adds_epu8(vDiagH, vProf[s]), vBias);
            __m256i vH = _mm256_max_epu8(vM, _mm256_max_epu8(vHorizF, vF));
            vH = _mm256_and_si256(vH, pvValidMask[s]);
            pvHCurr[s] = vH;
            vMax = _mm256_max_epu8(vMax, vH);

            vF = _mm256_max_epu8(_mm256_subs_epu8(vH, vGapOE), _mm256_subs_epu8(vF, vGapE));
            vDiagH = vHp;
        }

        /* Pass B: Lazy-F vertical gap propagation loop. */
        vF = avx2_slli256_u8(vF);
        if (!_mm256_testz_si256(vF, vF)) {
            size_t s = 0;
            for (;;) {
                vF = _mm256_and_si256(vF, pvValidMask[s]);
                __m256i h_cur = pvHCurr[s];
                __m256i h_new = _mm256_max_epu8(h_cur, vF);
                pvHCurr[s] = h_new;
                vMax = _mm256_max_epu8(vMax, h_new);

                vF = _mm256_subs_epu8(vF, vGapE);
                __m256i bound = _mm256_subs_epu8(h_cur, vGapOE);
                __m256i diff = _mm256_subs_epu8(vF, bound);
                if (_mm256_testz_si256(diff, diff)) {
                    break;
                }
                ++s;
                if (s == segLen) {
                    s = 0;
                    vF = avx2_slli256_u8(vF);
                    if (_mm256_testz_si256(vF, vF)) {
                        break;
                    }
                }
            }
        }

        __m256i* tmp = pvHPrev;
        pvHPrev = pvHCurr;
        pvHCurr = tmp;
    }

    *out_max8 = avx2_hmax_epu8(vMax);
    leanalign_ws_reset(ws);
    return 1;
}

/*
 * 16-lane 16-bit Farrar (2007) Striped Smith-Waterman (`AVX2`).
 */
__attribute__((target("avx2")))
static int sw_striped_u16_avx2(
    const uint8_t* qp, size_t q_len,
    const uint8_t* tp, size_t t_len,
    const uint8_t* sub_ptr, size_t sub_sz,
    uint16_t bias16, uint16_t openExt16, uint16_t ext16,
    uint16_t* out_max16) {
    const size_t segLen = (q_len + 15u) / 16u;
    size_t max_alpha = (t_len < 256u) ? (t_len + 1u) : 256u;

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    if (ws == NULL) {
        return 0;
    }
    leanalign_ws_reset(ws);
    size_t vec_arr_bytes = segLen * sizeof(__m256i);
    size_t prof_bytes = max_alpha * vec_arr_bytes;
    size_t total_need = 5u * (leanalign_align64(vec_arr_bytes) + 128u) + leanalign_align64(prof_bytes) + 512u;
    if (!leanalign_ws_ensure_capacity(ws, total_need)) {
        return 0;
    }

    __m256i* pvQStriped  = (__m256i*)leanalign_ws_alloc64(ws, vec_arr_bytes);
    __m256i* pvValidMask = (__m256i*)leanalign_ws_alloc64(ws, vec_arr_bytes);
    __m256i* pvHPrev     = (__m256i*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    __m256i* pvHCurr     = (__m256i*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    __m256i* pvE         = (__m256i*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    __m256i* pvProfBase  = (__m256i*)leanalign_ws_alloc64(ws, prof_bytes);
    if (!pvQStriped || !pvValidMask || !pvHPrev || !pvHCurr || !pvE || !pvProfBase) {
        leanalign_ws_reset(ws);
        return 0;
    }

    for (size_t s = 0; s < segLen; ++s) {
        uint16_t q_tmp[16];
        uint16_t m_tmp[16];
        for (size_t l = 0; l < 16u; ++l) {
            size_t idx = l * segLen + s;
            if (idx < q_len) {
                q_tmp[l] = (uint16_t)qp[idx];
                m_tmp[l] = 0xFFFFu;
            } else {
                q_tmp[l] = 0u;
                m_tmp[l] = 0x0000u;
            }
        }
        _mm256_store_si256(&pvQStriped[s], _mm256_loadu_si256((const __m256i*)q_tmp));
        _mm256_store_si256(&pvValidMask[s], _mm256_loadu_si256((const __m256i*)m_tmp));
        _mm256_store_si256(&pvHPrev[s], _mm256_setzero_si256());
        _mm256_store_si256(&pvE[s], _mm256_setzero_si256());
    }

    int16_t prof_slot[256];
    memset(prof_slot, 0xFF, sizeof(prof_slot));
    int next_slot = 0;

    uint16_t simple_match16 = 0u, simple_mis16 = 0u;
    if (sub_sz == 8u) {
        int64_t vm = (int64_t)load_i32_le(sub_ptr) + (int64_t)bias16;
        int64_t vx = (int64_t)load_i32_le(sub_ptr + 4u) + (int64_t)bias16;
        simple_match16 = (vm > 0) ? (uint16_t)vm : 0u;
        simple_mis16   = (vx > 0) ? (uint16_t)vx : 0u;
    }
    const __m256i vSimpleMatch = _mm256_set1_epi16((short)simple_match16);
    const __m256i vSimpleMis   = _mm256_set1_epi16((short)simple_mis16);

    const __m256i vBias  = _mm256_set1_epi16((short)bias16);
    const __m256i vGapOE = _mm256_set1_epi16((short)openExt16);
    const __m256i vGapE  = _mm256_set1_epi16((short)ext16);
    const __m256i vZero  = _mm256_setzero_si256();
    __m256i vMax = vZero;

    for (size_t j = 0; j < t_len; ++j) {
        uint8_t ch = tp[j];
        int slot = prof_slot[ch];
        if (LEAN_UNLIKELY(slot < 0)) {
            slot = next_slot++;
            prof_slot[ch] = (int16_t)slot;
            __m256i* dst_prof = pvProfBase + (size_t)slot * segLen;
            if (sub_sz == 8u) {
                __m256i vCh = _mm256_set1_epi16((short)(uint16_t)ch);
                for (size_t s = 0; s < segLen; ++s) {
                    __m256i eq = _mm256_cmpeq_epi16(pvQStriped[s], vCh);
                    __m256i pr = _mm256_blendv_epi8(vSimpleMis, vSimpleMatch, eq);
                    _mm256_store_si256(&dst_prof[s], _mm256_and_si256(pr, pvValidMask[s]));
                }
            } else {
                uint16_t lut[256];
                for (size_t a = 0; a < 256u; ++a) {
                    int64_t sv = (int64_t)load_i32_le(sub_ptr + 4u * ((a << 8) | (size_t)ch)) + (int64_t)bias16;
                    lut[a] = (sv > 0) ? (uint16_t)sv : 0u;
                }
                for (size_t s = 0; s < segLen; ++s) {
                    uint16_t q_tmp[16], p_tmp[16];
                    _mm256_storeu_si256((__m256i*)q_tmp, pvQStriped[s]);
                    for (size_t l = 0; l < 16u; ++l) {
                        p_tmp[l] = lut[q_tmp[l] & 0xFFu];
                    }
                    __m256i pr = _mm256_loadu_si256((const __m256i*)p_tmp);
                    _mm256_store_si256(&dst_prof[s], _mm256_and_si256(pr, pvValidMask[s]));
                }
            }
        }
        const __m256i* vProf = pvProfBase + (size_t)slot * segLen;

        __m256i vDiagH = avx2_slli256_u16(pvHPrev[segLen - 1u]);
        __m256i vF = vZero;
        for (size_t s = 0; s < segLen; ++s) {
            __m256i vHp = pvHPrev[s];
            __m256i vHorizF = _mm256_max_epu16(_mm256_subs_epu16(vHp, vGapOE),
                                               _mm256_subs_epu16(pvE[s], vGapE));
            pvE[s] = vHorizF;

            __m256i vM = _mm256_subs_epu16(_mm256_adds_epu16(vDiagH, vProf[s]), vBias);
            __m256i vH = _mm256_max_epu16(vM, _mm256_max_epu16(vHorizF, vF));
            vH = _mm256_and_si256(vH, pvValidMask[s]);
            pvHCurr[s] = vH;
            vMax = _mm256_max_epu16(vMax, vH);

            vF = _mm256_max_epu16(_mm256_subs_epu16(vH, vGapOE), _mm256_subs_epu16(vF, vGapE));
            vDiagH = vHp;
        }

        vF = avx2_slli256_u16(vF);
        if (!_mm256_testz_si256(vF, vF)) {
            size_t s = 0;
            for (;;) {
                vF = _mm256_and_si256(vF, pvValidMask[s]);
                __m256i h_cur = pvHCurr[s];
                __m256i h_new = _mm256_max_epu16(h_cur, vF);
                pvHCurr[s] = h_new;
                vMax = _mm256_max_epu16(vMax, h_new);

                vF = _mm256_subs_epu16(vF, vGapE);
                __m256i bound = _mm256_subs_epu16(h_cur, vGapOE);
                __m256i diff = _mm256_subs_epu16(vF, bound);
                if (_mm256_testz_si256(diff, diff)) {
                    break;
                }
                ++s;
                if (s == segLen) {
                    s = 0;
                    vF = avx2_slli256_u16(vF);
                    if (_mm256_testz_si256(vF, vF)) {
                        break;
                    }
                }
            }
        }

        __m256i* tmp = pvHPrev;
        pvHPrev = pvHCurr;
        pvHCurr = tmp;
    }

    *out_max16 = avx2_hmax_epu16(vMax);
    leanalign_ws_reset(ws);
    return 1;
}
#elif defined(LEANALIGN_ARCH_ARM64)
/*
 * 16-lane 8-bit & 8-lane 16-bit Farrar Striped Smith-Waterman (`ARM NEON`).
 */
static int sw_striped_u8_neon(
    const uint8_t* qp, size_t q_len,
    const uint8_t* tp, size_t t_len,
    const uint8_t* sub_ptr, size_t sub_sz,
    uint8_t bias8, uint8_t openExt8, uint8_t ext8,
    uint8_t* out_max8) {
    const size_t segLen = (q_len + 15u) / 16u;
    size_t max_alpha = (t_len < 256u) ? (t_len + 1u) : 256u;

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    if (ws == NULL) return 0;
    leanalign_ws_reset(ws);
    size_t vec_arr_bytes = segLen * sizeof(uint8x16_t);
    size_t prof_bytes = max_alpha * vec_arr_bytes;
    size_t total_need = 5u * (leanalign_align64(vec_arr_bytes) + 128u) + leanalign_align64(prof_bytes) + 512u;
    if (!leanalign_ws_ensure_capacity(ws, total_need)) return 0;

    uint8x16_t* pvQStriped  = (uint8x16_t*)leanalign_ws_alloc64(ws, vec_arr_bytes);
    uint8x16_t* pvValidMask = (uint8x16_t*)leanalign_ws_alloc64(ws, vec_arr_bytes);
    uint8x16_t* pvHPrev     = (uint8x16_t*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    uint8x16_t* pvHCurr     = (uint8x16_t*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    uint8x16_t* pvE         = (uint8x16_t*)leanalign_ws_alloc_guarded(ws, vec_arr_bytes, 0u);
    uint8x16_t* pvProfBase  = (uint8x16_t*)leanalign_ws_alloc64(ws, prof_bytes);
    if (!pvQStriped || !pvValidMask || !pvHPrev || !pvHCurr || !pvE || !pvProfBase) {
        leanalign_ws_reset(ws);
        return 0;
    }

    const uint8x16_t vZero = vdupq_n_u8(0);
    for (size_t s = 0; s < segLen; ++s) {
        uint8_t q_tmp[16], m_tmp[16];
        for (size_t l = 0; l < 16u; ++l) {
            size_t idx = l * segLen + s;
            q_tmp[l] = (idx < q_len) ? qp[idx] : 0u;
            m_tmp[l] = (idx < q_len) ? 0xFFu : 0u;
        }
        pvQStriped[s]  = vld1q_u8(q_tmp);
        pvValidMask[s] = vld1q_u8(m_tmp);
        pvHPrev[s]     = vZero;
        pvE[s]         = vZero;
    }

    int16_t prof_slot[256];
    memset(prof_slot, 0xFF, sizeof(prof_slot));
    int next_slot = 0;

    const uint8x16_t vBias  = vdupq_n_u8(bias8);
    const uint8x16_t vGapOE = vdupq_n_u8(openExt8);
    const uint8x16_t vGapE  = vdupq_n_u8(ext8);
    uint8x16_t vMax = vZero;

    for (size_t j = 0; j < t_len; ++j) {
        uint8_t ch = tp[j];
        int slot = prof_slot[ch];
        if (slot < 0) {
            slot = next_slot++;
            prof_slot[ch] = (int16_t)slot;
            uint8x16_t* dst_prof = pvProfBase + (size_t)slot * segLen;
            for (size_t s = 0; s < segLen; ++s) {
                uint8_t q_tmp[16], p_tmp[16];
                vst1q_u8(q_tmp, pvQStriped[s]);
                for (size_t l = 0; l < 16u; ++l) {
                    int64_t sv = (int64_t)eval_subspec_scalar(sub_ptr, sub_sz, q_tmp[l], ch) + (int64_t)bias8;
                    p_tmp[l] = (sv > 0) ? (uint8_t)sv : 0u;
                }
                dst_prof[s] = vandq_u8(vld1q_u8(p_tmp), pvValidMask[s]);
            }
        }
        const uint8x16_t* vProf = pvProfBase + (size_t)slot * segLen;

        uint8x16_t vDiagH = vextq_u8(vZero, pvHPrev[segLen - 1u], 15);
        uint8x16_t vF = vZero;
        for (size_t s = 0; s < segLen; ++s) {
            uint8x16_t vHp = pvHPrev[s];
            uint8x16_t vHorizF = vmaxq_u8(vqsubq_u8(vHp, vGapOE), vqsubq_u8(pvE[s], vGapE));
            pvE[s] = vHorizF;
            uint8x16_t vM = vqsubq_u8(vqaddq_u8(vDiagH, vProf[s]), vBias);
            uint8x16_t vH = vandq_u8(vmaxq_u8(vM, vmaxq_u8(vHorizF, vF)), pvValidMask[s]);
            pvHCurr[s] = vH;
            vMax = vmaxq_u8(vMax, vH);
            vF = vmaxq_u8(vqsubq_u8(vH, vGapOE), vqsubq_u8(vF, vGapE));
            vDiagH = vHp;
        }

        vF = vextq_u8(vZero, vF, 15);
        if (vmaxvq_u8(vF) != 0) {
            size_t s = 0;
            for (;;) {
                vF = vandq_u8(vF, pvValidMask[s]);
                uint8x16_t h_cur = pvHCurr[s];
                uint8x16_t h_new = vmaxq_u8(h_cur, vF);
                pvHCurr[s] = h_new;
                vMax = vmaxq_u8(vMax, h_new);
                vF = vqsubq_u8(vF, vGapE);
                uint8x16_t diff = vqsubq_u8(vF, vqsubq_u8(h_cur, vGapOE));
                if (vmaxvq_u8(diff) == 0) break;
                ++s;
                if (s == segLen) {
                    s = 0;
                    vF = vextq_u8(vZero, vF, 15);
                    if (vmaxvq_u8(vF) == 0) break;
                }
            }
        }
        uint8x16_t* tmp = pvHPrev; pvHPrev = pvHCurr; pvHCurr = tmp;
    }

    *out_max8 = vmaxvq_u8(vMax);
    leanalign_ws_reset(ws);
    return 1;
}
#endif

uint64_t leanalign_simd_gotoh_sw_narrow(
    b_lean_obj_arg q, b_lean_obj_arg t, b_lean_obj_arg subSpec,
    uint32_t gapOpen, uint32_t gapExtend) {
    uint64_t maxPos = 0, bias = 0;
    if (!compute_subspec_bounds(subSpec, &maxPos, &bias)) {
        return LEANALIGN_SIMD_OVERFLOW_FLAG;
    }
    uint64_t openExt = (uint64_t)gapOpen + (uint64_t)gapExtend;
    if (bias + maxPos >= 65535ULL || openExt >= 65535ULL) {
        return LEANALIGN_SIMD_OVERFLOW_FLAG;
    }

    size_t q_len = lean_sarray_size(q);
    size_t t_len = lean_sarray_size(t);
    if (q_len == 0u || t_len == 0u) {
        return 0ULL;
    }

    const uint8_t* qp = lean_sarray_cptr(q);
    const uint8_t* tp = lean_sarray_cptr(t);
    const uint8_t* sub_ptr = lean_sarray_cptr(subSpec);
    size_t sub_sz = lean_sarray_size(subSpec);
    uint64_t ceil16 = 65535ULL - bias - maxPos;

    int isa = active_simd_isa();
#if defined(LEANALIGN_ARCH_X86_64)
    if (isa == LEANALIGN_ISA_AVX2 || isa == LEANALIGN_ISA_AVX512BW) {
        /* Tier 1: 8-bit Striped Farrar SW (32 cells/instruction) with hardware ceiling check. */
        if (bias + maxPos < 255ULL && openExt < 255ULL) {
            uint64_t ceil8 = 255ULL - bias - maxPos;
            uint8_t max8 = 0u;
            if (sw_striped_u8_avx2(qp, q_len, tp, t_len, sub_ptr, sub_sz,
                                   (uint8_t)bias, (uint8_t)openExt, (uint8_t)gapExtend, &max8)) {
                if ((uint64_t)max8 < ceil8) {
                    return (uint64_t)max8;
                }
            }
        }
        /* Tier 2: 16-bit Striped Farrar SW (16 cells/instruction) with ceiling check -> Int32 fallback. */
        uint16_t max16 = 0u;
        if (sw_striped_u16_avx2(qp, q_len, tp, t_len, sub_ptr, sub_sz,
                                (uint16_t)bias, (uint16_t)openExt, (uint16_t)gapExtend, &max16)) {
            if ((uint64_t)max16 >= ceil16) {
                return LEANALIGN_SIMD_OVERFLOW_FLAG;
            }
            return (uint64_t)max16;
        }
    }
#elif defined(LEANALIGN_ARCH_ARM64)
    if (isa == LEANALIGN_ISA_NEON && bias + maxPos < 255ULL && openExt < 255ULL) {
        uint64_t ceil8 = 255ULL - bias - maxPos;
        uint8_t max8 = 0u;
        if (sw_striped_u8_neon(qp, q_len, tp, t_len, sub_ptr, sub_sz,
                               (uint8_t)bias, (uint8_t)openExt, (uint8_t)gapExtend, &max8)) {
            if ((uint64_t)max8 < ceil8) {
                return (uint64_t)max8;
            }
        }
    }
#endif

    uint16_t max16_scalar = sw_narrow_scalar_u16(
        qp, q_len, tp, t_len, sub_ptr, sub_sz,
        (uint16_t)bias, (uint16_t)openExt, (uint16_t)gapExtend);
    if ((uint64_t)max16_scalar >= ceil16) {
        return LEANALIGN_SIMD_OVERFLOW_FLAG;
    }
    return (uint64_t)max16_scalar;
}

/* =========================================================================
 * Primitive 7: `leanalign_simd_gotoh_nw_score`
 * 8-Row Anti-Diagonal Wavefront `int32_t` SIMD Kernel (`AVX2`) + Scalar Tail
 * ========================================================================= */

static inline int32_t nw_max32(int32_t a, int32_t b) {
    return (a >= b) ? a : b;
}

static void nw_scalar_rows(
    const uint8_t* qp, size_t i_start, size_t i_end,
    const uint8_t* tp, size_t t_len,
    const uint8_t* sub_ptr, size_t sub_sz,
    int32_t openExt32, int32_t ext32,
    int32_t* dpH, int32_t* dpE) {
    for (size_t i = i_start; i < i_end; ++i) {
        uint8_t qb = qp[i];
        int32_t diagH = dpH[0];
        int32_t prevE0 = dpE[0];
        int32_t e0 = nw_max32(diagH - openExt32, prevE0 - ext32);
        dpH[0] = e0;
        dpE[0] = e0;
        int32_t leftH = e0;
        int32_t leftF = LEANALIGN_NW_NEG_INF32;
        for (size_t j = 0; j < t_len; ++j) {
            int32_t upH = dpH[j + 1u];
            int32_t upE = dpE[j + 1u];
            int32_t sub32 = eval_subspec_scalar(sub_ptr, sub_sz, qb, tp[j]);
            int32_t mVal = diagH + sub32;
            int32_t eVal = nw_max32(upH - openExt32, upE - ext32);
            int32_t fVal = nw_max32(leftH - openExt32, leftF - ext32);
            int32_t hVal = nw_max32(mVal, nw_max32(eVal, fVal));
            dpH[j + 1u] = hVal;
            dpE[j + 1u] = eVal;
            diagH = upH;
            leftH = hVal;
            leftF = fVal;
        }
    }
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2")))
static inline __m256i avx2_shift_left_i32_insert0(__m256i v, int32_t lane0, __m256i perm_idx) {
    __m256i sh = _mm256_permutevar8x32_epi32(v, perm_idx);
    return _mm256_blend_epi32(sh, _mm256_set1_epi32(lane0), 0x01);
}

__attribute__((target("avx2")))
static void nw_wavefront_avx2(
    const uint8_t* qp, size_t q_len,
    const uint8_t* tp, size_t t_len,
    const uint8_t* t_rev,
    const uint8_t* sub_ptr, size_t sub_sz,
    int32_t openExt32, int32_t ext32,
    int32_t* dpH, int32_t* dpE) {
    if (q_len < 8u || t_len < 8u) {
        nw_scalar_rows(qp, 0u, q_len, tp, t_len, sub_ptr, sub_sz, openExt32, ext32, dpH, dpE);
        return;
    }

    const __m256i vOpenExt = _mm256_set1_epi32(openExt32);
    const __m256i vExt     = _mm256_set1_epi32(ext32);
    const __m256i vNegInf  = _mm256_set1_epi32(LEANALIGN_NW_NEG_INF32);
    const __m256i vPermIdx = _mm256_setr_epi32(0, 0, 1, 2, 3, 4, 5, 6);
    const __m256i vLaneIdx = _mm256_setr_epi32(0, 1, 2, 3, 4, 5, 6, 7);

    __m256i vSimpleMatch = _mm256_setzero_si256();
    __m256i vSimpleMis   = _mm256_setzero_si256();
    if (sub_sz == 8u) {
        vSimpleMatch = _mm256_set1_epi32(load_i32_le(sub_ptr));
        vSimpleMis   = _mm256_set1_epi32(load_i32_le(sub_ptr + 4u));
    }

    size_t i0 = 0u;
    for (; i0 + 8u <= q_len; i0 += 8u) {
        int32_t h_i0_0 = dpH[0];
        int32_t col0_H[8];
        int32_t prev_h0 = dpH[0];
        int32_t prev_e0 = dpE[0];
        for (int r = 0; r < 8; ++r) {
            int32_t e0 = nw_max32(prev_h0 - openExt32, prev_e0 - ext32);
            col0_H[r] = e0;
            prev_h0 = e0;
            prev_e0 = e0;
        }
        dpH[0] = col0_H[7];
        dpE[0] = col0_H[7];

        __m128i q8_128 = _mm_loadl_epi64((const __m128i*)(qp + i0));
        __m256i vQBytes = _mm256_cvtepu8_epi32(q8_128);
        __m256i vQShift8 = _mm256_slli_epi32(vQBytes, 8);

        __m256i vH_prev1 = _mm256_setzero_si256();
        __m256i vE_prev1 = vNegInf;
        __m256i vF_prev1 = vNegInf;
        __m256i vDiagH   = _mm256_setzero_si256();

        /* Stage 1: Prologue `s = 0 .. 7` (seeds column 0 boundary at lane `r == s`). */
        for (size_t s = 0u; s < 8u; ++s) {
            int32_t upH_in0 = (s == 0u) ? h_i0_0 : dpH[s];
            int32_t upE_in0 = (s == 0u) ? LEANALIGN_NW_NEG_INF32 : dpE[s];
            __m256i vUpH = avx2_shift_left_i32_insert0(vH_prev1, upH_in0, vPermIdx);
            __m256i vUpE = avx2_shift_left_i32_insert0(vE_prev1, upE_in0, vPermIdx);

            __m128i t8_128 = _mm_loadl_epi64((const __m128i*)(t_rev + (8u + t_len - s)));
            __m256i vTBytes = _mm256_cvtepu8_epi32(t8_128);
            __m256i vSub;
            if (sub_sz == 8u) {
                __m256i eq = _mm256_cmpeq_epi32(vQBytes, vTBytes);
                vSub = _mm256_blendv_epi8(vSimpleMis, vSimpleMatch, eq);
            } else {
                __m256i vIdx = _mm256_or_si256(vQShift8, vTBytes);
                vSub = _mm256_i32gather_epi32((const int*)sub_ptr, vIdx, 4);
            }

            __m256i vM = _mm256_add_epi32(vDiagH, vSub);
            __m256i vE = _mm256_max_epi32(_mm256_sub_epi32(vUpH, vOpenExt),
                                          _mm256_sub_epi32(vUpE, vExt));
            __m256i vF = _mm256_max_epi32(_mm256_sub_epi32(vH_prev1, vOpenExt),
                                          _mm256_sub_epi32(vF_prev1, vExt));
            __m256i vH = _mm256_max_epi32(vM, _mm256_max_epi32(vE, vF));

            __m256i seedMask = _mm256_cmpeq_epi32(vLaneIdx, _mm256_set1_epi32((int)s));
            vH = _mm256_blendv_epi8(vH, _mm256_set1_epi32(col0_H[s]), seedMask);
            vF = _mm256_blendv_epi8(vF, vNegInf, seedMask);

            vH_prev1 = vH;
            vE_prev1 = vE;
            vF_prev1 = vF;
            vDiagH   = vUpH;
        }

        /* Stage 2: Steady-state branchless hot loop `s = 8 .. t_len`. */
        for (size_t s = 8u; s <= t_len; ++s) {
            __m256i vUpH = avx2_shift_left_i32_insert0(vH_prev1, dpH[s], vPermIdx);
            __m256i vUpE = avx2_shift_left_i32_insert0(vE_prev1, dpE[s], vPermIdx);

            __m128i t8_128 = _mm_loadl_epi64((const __m128i*)(t_rev + (8u + t_len - s)));
            __m256i vTBytes = _mm256_cvtepu8_epi32(t8_128);
            __m256i vSub;
            if (sub_sz == 8u) {
                __m256i eq = _mm256_cmpeq_epi32(vQBytes, vTBytes);
                vSub = _mm256_blendv_epi8(vSimpleMis, vSimpleMatch, eq);
            } else {
                __m256i vIdx = _mm256_or_si256(vQShift8, vTBytes);
                vSub = _mm256_i32gather_epi32((const int*)sub_ptr, vIdx, 4);
            }

            __m256i vM = _mm256_add_epi32(vDiagH, vSub);
            __m256i vE = _mm256_max_epi32(_mm256_sub_epi32(vUpH, vOpenExt),
                                          _mm256_sub_epi32(vUpE, vExt));
            __m256i vF = _mm256_max_epi32(_mm256_sub_epi32(vH_prev1, vOpenExt),
                                          _mm256_sub_epi32(vF_prev1, vExt));
            __m256i vH = _mm256_max_epi32(vM, _mm256_max_epi32(vE, vF));

            dpH[s - 7u] = _mm256_extract_epi32(vH, 7);
            dpE[s - 7u] = _mm256_extract_epi32(vE, 7);

            vH_prev1 = vH;
            vE_prev1 = vE;
            vF_prev1 = vF;
            vDiagH   = vUpH;
        }

        /* Stage 3: Epilogue `s = t_len + 1 .. t_len + 7` (drains lanes 1..7 into `dpH[t_len-5..t_len]`). */
        for (size_t s = t_len + 1u; s <= t_len + 7u; ++s) {
            __m256i vUpH = avx2_shift_left_i32_insert0(vH_prev1, 0, vPermIdx);
            __m256i vUpE = avx2_shift_left_i32_insert0(vE_prev1, LEANALIGN_NW_NEG_INF32, vPermIdx);

            __m128i t8_128 = _mm_loadl_epi64((const __m128i*)(t_rev + (8u + t_len - s)));
            __m256i vTBytes = _mm256_cvtepu8_epi32(t8_128);
            __m256i vSub;
            if (sub_sz == 8u) {
                __m256i eq = _mm256_cmpeq_epi32(vQBytes, vTBytes);
                vSub = _mm256_blendv_epi8(vSimpleMis, vSimpleMatch, eq);
            } else {
                __m256i vIdx = _mm256_or_si256(vQShift8, vTBytes);
                vSub = _mm256_i32gather_epi32((const int*)sub_ptr, vIdx, 4);
            }

            __m256i vM = _mm256_add_epi32(vDiagH, vSub);
            __m256i vE = _mm256_max_epi32(_mm256_sub_epi32(vUpH, vOpenExt),
                                          _mm256_sub_epi32(vUpE, vExt));
            __m256i vF = _mm256_max_epi32(_mm256_sub_epi32(vH_prev1, vOpenExt),
                                          _mm256_sub_epi32(vF_prev1, vExt));
            __m256i vH = _mm256_max_epi32(vM, _mm256_max_epi32(vE, vF));

            dpH[s - 7u] = _mm256_extract_epi32(vH, 7);
            dpE[s - 7u] = _mm256_extract_epi32(vE, 7);

            vH_prev1 = vH;
            vE_prev1 = vE;
            vF_prev1 = vF;
            vDiagH   = vUpH;
        }
    }

    if (i0 < q_len) {
        nw_scalar_rows(qp, i0, q_len, tp, t_len, sub_ptr, sub_sz, openExt32, ext32, dpH, dpE);
    }
}
#endif

uint64_t leanalign_simd_gotoh_nw_score(
    b_lean_obj_arg q, b_lean_obj_arg t, b_lean_obj_arg subSpec,
    uint32_t gapOpen, uint32_t gapExtend) {
    uint64_t maxPos = 0, bias = 0;
    if (!compute_subspec_bounds(subSpec, &maxPos, &bias)) {
        return LEANALIGN_SIMD_OVERFLOW_FLAG;
    }
    uint64_t maxAbs = (maxPos >= bias) ? maxPos : bias;
    uint64_t o = (uint64_t)gapOpen;
    uint64_t e = (uint64_t)gapExtend;

    size_t q_len = lean_sarray_size(q);
    size_t t_len = lean_sarray_size(t);

    /* Overflow-safe 128-bit check of `(q_len + t_len + 1) * (maxAbs + o + e) > 536870911`. */
    __uint128_t span = (__uint128_t)q_len + (__uint128_t)t_len + (__uint128_t)1u;
    __uint128_t step = (__uint128_t)maxAbs + (__uint128_t)o + (__uint128_t)e;
    if (span * step > (__uint128_t)536870911u) {
        return LEANALIGN_SIMD_OVERFLOW_FLAG;
    }

    if (q_len == 0u && t_len == 0u) {
        return 0ULL;
    }
    if (q_len == 0u) {
        int32_t res = -(int32_t)(o + e * (uint64_t)t_len);
        return (uint64_t)(uint32_t)res;
    }
    if (t_len == 0u) {
        int32_t res = -(int32_t)(o + e * (uint64_t)q_len);
        return (uint64_t)(uint32_t)res;
    }

    const uint8_t* qp = lean_sarray_cptr(q);
    const uint8_t* tp = lean_sarray_cptr(t);
    const uint8_t* sub_ptr = lean_sarray_cptr(subSpec);
    size_t sub_sz = lean_sarray_size(subSpec);

    int32_t openExt32 = (int32_t)(o + e);
    int32_t ext32     = (int32_t)e;

    size_t dp_bytes = (t_len + 1u) * sizeof(int32_t);
    size_t trev_bytes = t_len + 16u;

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    int heap_dp = 0;
    int32_t* dpH = NULL;
    int32_t* dpE = NULL;
    uint8_t* t_rev = NULL;
    if (ws != NULL) {
        leanalign_ws_reset(ws);
        size_t total_need = 2u * (leanalign_align64(dp_bytes) + 128u) + leanalign_align64(trev_bytes) + 256u;
        if (leanalign_ws_ensure_capacity(ws, total_need)) {
            dpH   = (int32_t*)leanalign_ws_alloc_guarded(ws, dp_bytes, 0u);
            dpE   = (int32_t*)leanalign_ws_alloc_guarded(ws, dp_bytes, 0u);
            t_rev = (uint8_t*)leanalign_ws_alloc64(ws, trev_bytes);
        }
    }
    if (dpH == NULL || dpE == NULL || t_rev == NULL) {
        dpH   = (int32_t*)malloc(dp_bytes);
        dpE   = (int32_t*)malloc(dp_bytes);
        t_rev = (uint8_t*)malloc(trev_bytes);
        heap_dp = 1;
    }

    dpH[0] = 0;
    dpE[0] = LEANALIGN_NW_NEG_INF32;
    int32_t cur_gap = -(int32_t)(o + e);
    for (size_t k = 1u; k <= t_len; ++k) {
        dpH[k] = cur_gap;
        dpE[k] = LEANALIGN_NW_NEG_INF32;
        cur_gap -= ext32;
    }

#if defined(LEANALIGN_ARCH_X86_64)
    int isa = active_simd_isa();
    if ((isa == LEANALIGN_ISA_AVX2 || isa == LEANALIGN_ISA_AVX512BW) && q_len >= 8u && t_len >= 8u) {
        memset(t_rev, 0, 8u);
        for (size_t k = 0u; k < t_len; ++k) {
            t_rev[8u + k] = tp[t_len - 1u - k];
        }
        memset(t_rev + 8u + t_len, 0, 8u);
        nw_wavefront_avx2(qp, q_len, tp, t_len, t_rev, sub_ptr, sub_sz, openExt32, ext32, dpH, dpE);
    } else {
        nw_scalar_rows(qp, 0u, q_len, tp, t_len, sub_ptr, sub_sz, openExt32, ext32, dpH, dpE);
    }
#else
    nw_scalar_rows(qp, 0u, q_len, tp, t_len, sub_ptr, sub_sz, openExt32, ext32, dpH, dpE);
#endif

    int32_t res32 = dpH[t_len];
    if (heap_dp) {
        free(dpH);
        free(dpE);
        free(t_rev);
    } else if (ws != NULL) {
        leanalign_ws_reset(ws);
    }
    return (uint64_t)(uint32_t)res32;
}

/* =========================================================================
 * M4 Slice Clamping & Helper Utilities (Primitives 8..12)
 * ========================================================================= */

static inline void clamp_slice_u64(
    size_t total_sz, uint64_t off, uint64_t len, size_t* out_start, size_t* out_eff) {
    size_t st = (off < (uint64_t)total_sz) ? (size_t)off : total_sz;
    size_t rem = total_sz - st;
    size_t ef = (len < (uint64_t)rem) ? (size_t)len : rem;
    *out_start = st;
    *out_eff = ef;
}

static inline size_t int64_to_nat(int64_t x) {
    return (x <= 0) ? 0u : (size_t)x;
}

/* =========================================================================
 * Primitive 8: `leanalign_simd_lcs_skip`
 * Backward Longest Common Suffix scan (AVX-512BW / AVX2 / NEON / 64-bit SWAR).
 * ========================================================================= */

static uint64_t lcs_skip_scalar(const uint8_t* q_end, const uint8_t* t_end, size_t lim) {
    size_t k = 0;
    while (k + 8u <= lim) {
        uint64_t wq = 0, wt = 0;
        memcpy(&wq, q_end - k - 8u, 8u);
        memcpy(&wt, t_end - k - 8u, 8u);
        uint64_t diff = wq ^ wt;
        if (diff != 0ULL) {
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            return (uint64_t)(k + ((size_t)__builtin_clzll(diff) >> 3));
#else
            break;
#endif
        }
        k += 8u;
    }
    while (k < lim && q_end[-1 - (ptrdiff_t)k] == t_end[-1 - (ptrdiff_t)k]) {
        ++k;
    }
    return (uint64_t)k;
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2,bmi2,popcnt")))
static uint64_t lcs_skip_avx2(const uint8_t* q_end, const uint8_t* t_end, size_t lim) {
    size_t k = 0;
    while (k + 32u <= lim) {
        __m256i vq = _mm256_loadu_si256((const __m256i*)(q_end - k - 32u));
        __m256i vt = _mm256_loadu_si256((const __m256i*)(t_end - k - 32u));
        uint32_t eq_mask = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(vq, vt));
        if (eq_mask != 0xFFFFFFFFu) {
            uint32_t neq = ~eq_mask;
            return (uint64_t)(k + (size_t)__builtin_clz(neq));
        }
        k += 32u;
    }
    return (uint64_t)k + lcs_skip_scalar(q_end - k, t_end - k, lim - k);
}

__attribute__((target("avx512bw,avx512vl,bmi2,popcnt")))
static uint64_t lcs_skip_avx512(const uint8_t* q_end, const uint8_t* t_end, size_t lim) {
    size_t k = 0;
    while (k + 64u <= lim) {
        __m512i vq = _mm512_loadu_si512((const void*)(q_end - k - 64u));
        __m512i vt = _mm512_loadu_si512((const void*)(t_end - k - 64u));
        uint64_t eq_mask = (uint64_t)_mm512_cmpeq_epi8_mask(vq, vt);
        if (eq_mask != ~0ULL) {
            uint64_t neq = ~eq_mask;
            return (uint64_t)(k + (size_t)__builtin_clzll(neq));
        }
        k += 64u;
    }
    return (uint64_t)k + lcs_skip_avx2(q_end - k, t_end - k, lim - k);
}
#elif defined(LEANALIGN_ARCH_ARM64)
static uint64_t lcs_skip_neon(const uint8_t* q_end, const uint8_t* t_end, size_t lim) {
    size_t k = 0;
    while (k + 16u <= lim) {
        uint8x16_t vq = vld1q_u8(q_end - k - 16u);
        uint8x16_t vt = vld1q_u8(t_end - k - 16u);
        uint8x16_t neq = vmvnq_u8(vceqq_u8(vq, vt));
        if (vmaxvq_u8(neq) != 0) {
            break;
        }
        k += 16u;
    }
    return (uint64_t)k + lcs_skip_scalar(q_end - k, t_end - k, lim - k);
}
#endif

uint64_t leanalign_simd_lcs_skip(
    b_lean_obj_arg q, uint64_t qOff, uint64_t qLen,
    b_lean_obj_arg t, uint64_t tOff, uint64_t tLen) {
    size_t qStart = 0, qEff = 0, tStart = 0, tEff = 0;
    clamp_slice_u64(lean_sarray_size(q), qOff, qLen, &qStart, &qEff);
    clamp_slice_u64(lean_sarray_size(t), tOff, tLen, &tStart, &tEff);
    size_t lim = (qEff < tEff) ? qEff : tEff;
    if (lim == 0u) {
        return 0ULL;
    }
    const uint8_t* q_end = lean_sarray_cptr(q) + qStart + qEff;
    const uint8_t* t_end = lean_sarray_cptr(t) + tStart + tEff;

    int isa = active_simd_isa();
#if defined(LEANALIGN_ARCH_X86_64)
    if (isa == LEANALIGN_ISA_AVX512BW) {
        return lcs_skip_avx512(q_end, t_end, lim);
    }
    if (isa == LEANALIGN_ISA_AVX2) {
        return lcs_skip_avx2(q_end, t_end, lim);
    }
#elif defined(LEANALIGN_ARCH_ARM64)
    if (isa == LEANALIGN_ISA_NEON) {
        return lcs_skip_neon(q_end, t_end, lim);
    }
#endif
    return lcs_skip_scalar(q_end, t_end, lim);
}

/* =========================================================================
 * Primitive 9: `leanalign_simd_myers_banded`
 * Active-block `[bLo .. bHi]` Ukkonen k-threshold multi-block 64-bit Myers.
 * ========================================================================= */

static inline uint64_t popcount_u64(uint64_t w) {
    return (uint64_t)__builtin_popcountll(w);
}

static inline uint64_t popcount_prefix64(uint64_t w, size_t rem) {
    uint64_t mask = (rem >= 64u) ? ~0ULL : ((1ULL << rem) - 1ULL);
    return popcount_u64(w & mask);
}

static inline void ukkonen_row_bounds_128(
    size_t n, size_t m, uint64_t T, size_t j1, size_t* out_rMin, size_t* out_rMax) {
    uint64_t abs_diff = (n >= m) ? (uint64_t)(n - m) : (uint64_t)(m - n);
    __int128 p = (__int128)((T - abs_diff) / 2ULL);
    __int128 dMin, dMax;
    if (n <= m) {
        dMin = -(__int128)(m - n) - p;
        dMax = p;
    } else {
        dMin = -p;
        dMax = (__int128)(n - m) + p;
    }
    __int128 rawMin = (__int128)j1 + dMin;
    __int128 rawMax = (__int128)j1 + dMax;
    *out_rMin = (rawMin <= 0) ? 0u : (size_t)rawMin;
    if (rawMax <= 0) {
        *out_rMax = 0u;
    } else if (rawMax >= (__int128)n) {
        *out_rMax = n;
    } else {
        *out_rMax = (size_t)rawMax;
    }
}

uint64_t leanalign_simd_myers_banded(
    b_lean_obj_arg q, uint64_t qOff, uint64_t qLen,
    b_lean_obj_arg t, uint64_t tOff, uint64_t tLen,
    uint64_t maxDist) {
    size_t qStart = 0, n = 0, tStart = 0, m = 0;
    clamp_slice_u64(lean_sarray_size(q), qOff, qLen, &qStart, &n);
    clamp_slice_u64(lean_sarray_size(t), tOff, tLen, &tStart, &m);

    uint64_t exceeded = (maxDist == UINT64_MAX) ? maxDist : (maxDist + 1ULL);
    uint64_t abs_diff = (n >= m) ? (uint64_t)(n - m) : (uint64_t)(m - n);
    if (abs_diff > maxDist) {
        return exceeded;
    }
    if (n == 0u) {
        return ((uint64_t)m <= maxDist) ? (uint64_t)m : exceeded;
    }
    if (m == 0u) {
        return ((uint64_t)n <= maxDist) ? (uint64_t)n : exceeded;
    }

    const uint8_t* qp = lean_sarray_cptr(q) + qStart;
    const uint8_t* tp = lean_sarray_cptr(t) + tStart;
    const size_t nBlk = (n + 63u) / 64u;

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    uint64_t stack_peq[256];
    uint64_t* peq = NULL;
    int heap_peq = 0;
    if (nBlk == 1u) {
        memset(stack_peq, 0, sizeof(stack_peq));
        peq = stack_peq;
    } else if (ws != NULL) {
        peq = leanalign_ws_get_peq_zeroed(ws, 256u * nBlk);
    }
    if (peq == NULL) {
        peq = (uint64_t*)calloc(256u * nBlk, sizeof(uint64_t));
        if (peq == NULL) {
            return exceeded;
        }
        heap_peq = 1;
    }
    myers_peq_setup(peq, qp, n, nBlk);

    uint64_t stack_vp[4], stack_vn[4];
    uint64_t* vp = NULL;
    uint64_t* vn = NULL;
    int heap_dp = 0;
    size_t vec_bytes = nBlk * sizeof(uint64_t);

    if (nBlk <= 4u) {
        vp = stack_vp;
        vn = stack_vn;
    } else if (ws != NULL) {
        leanalign_ws_reset(ws);
        if (leanalign_ws_ensure_capacity(ws, 2u * leanalign_align64(vec_bytes) + 256u)) {
            vp = (uint64_t*)leanalign_ws_alloc64(ws, vec_bytes);
            vn = (uint64_t*)leanalign_ws_alloc64(ws, vec_bytes);
        }
    }
    if (vp == NULL || vn == NULL) {
        vp = (uint64_t*)malloc(vec_bytes);
        vn = (uint64_t*)malloc(vec_bytes);
        heap_dp = 1;
    }
    memset(vp, 0xFF, vec_bytes);
    memset(vn, 0x00, vec_bytes);

    size_t bLo = 0u;
    uint64_t topScore = 0ULL;

    for (size_t j = 0u; j < m; ++j) {
        size_t rMin = 0u, rMax = 0u;
        ukkonen_row_bounds_128(n, m, maxDist, j + 1u, &rMin, &rMax);
        size_t reqLo = 0u;
        if (rMin > 0u) {
            size_t qBlk = (rMin - 1u) >> 6;
            reqLo = (qBlk < nBlk - 1u) ? qBlk : (nBlk - 1u);
        }
        size_t bLoNext = (bLo >= reqLo) ? bLo : reqLo;
        size_t hiCand = rMax >> 6;
        if (hiCand > nBlk - 1u) {
            hiCand = nBlk - 1u;
        }
        size_t bHiNext = (bLoNext >= hiCand) ? bLoNext : hiCand;

        for (size_t b = bLo; b < bLoNext; ++b) {
            topScore = (topScore + popcount_u64(vp[b])) - popcount_u64(vn[b]);
        }
        topScore += 1ULL;
        bLo = bLoNext;

        const uint64_t* eqRow = peq + (size_t)tp[j] * nBlk;
        uint64_t hinP = 1ULL;
        uint64_t hinN = 0ULL;
        for (size_t b = bLo; b <= bHiNext; ++b) {
            uint64_t Ph, Mh;
            myers_step64(vp[b], vn[b], eqRow[b], hinP, hinN, &vp[b], &vn[b], &Ph, &Mh);
            hinP = (Ph >> 63) & 1ULL;
            hinN = (Mh >> 63) & 1ULL;
        }
    }

    uint64_t scoreBeforeLast = topScore;
    for (size_t b = bLo; b < nBlk - 1u; ++b) {
        scoreBeforeLast = (scoreBeforeLast + popcount_u64(vp[b])) - popcount_u64(vn[b]);
    }
    size_t remBits = n - 64u * (nBlk - 1u);
    uint64_t finalDist =
        (scoreBeforeLast + popcount_prefix64(vp[nBlk - 1u], remBits)) -
        popcount_prefix64(vn[nBlk - 1u], remBits);

    if (heap_dp) {
        free(vp);
        free(vn);
    } else if (nBlk > 4u && ws != NULL) {
        leanalign_ws_reset(ws);
    }
    if (heap_peq) {
        free(peq);
    } else if (nBlk > 1u) {
        myers_peq_clear(peq, qp, n, nBlk);
    }

    return (finalDist <= maxDist) ? finalDist : exceeded;
}

/* =========================================================================
 * Primitive 10: `leanalign_simd_myers_hirschberg_split`
 * O(m)-space Bidirectional Myers Hirschberg Midpoint Split.
 * ========================================================================= */

static inline void myers_peq_setup_rev(uint64_t* peq, const uint8_t* qp, size_t n, size_t nBlk) {
    for (size_t i = 0; i < n; ++i) {
        uint8_t ch = qp[n - 1u - i];
        peq[(size_t)ch * nBlk + (i >> 6)] |= (1ULL << (i & 63u));
    }
}

static inline void myers_peq_clear_rev(uint64_t* peq, const uint8_t* qp, size_t n, size_t nBlk) {
    for (size_t i = 0; i < n; ++i) {
        uint8_t ch = qp[n - 1u - i];
        peq[(size_t)ch * nBlk + (i >> 6)] = 0ULL;
    }
}

static void compute_myers_row_scores(
    leanalign_workspace_t* ws,
    const uint8_t* qp, size_t n, int revQ,
    const uint8_t* tp, size_t m, int revT,
    uint32_t* out_scores,
    uint64_t* vp_scratch, uint64_t* vn_scratch) {
    if (n == 0u) {
        for (size_t j = 0u; j <= m; ++j) {
            out_scores[j] = (uint32_t)j;
        }
        return;
    }

    const size_t nBlk = (n + 63u) / 64u;
    const unsigned remBit = (unsigned)((n - 1u) & 63u);

    uint64_t stack_peq[256];
    uint64_t* peq = NULL;
    int heap_peq = 0;
    if (nBlk == 1u) {
        memset(stack_peq, 0, sizeof(stack_peq));
        peq = stack_peq;
    } else if (ws != NULL) {
        peq = leanalign_ws_get_peq_zeroed(ws, 256u * nBlk);
    }
    if (peq == NULL) {
        peq = (uint64_t*)calloc(256u * nBlk, sizeof(uint64_t));
        heap_peq = 1;
    }

    if (revQ) {
        myers_peq_setup_rev(peq, qp, n, nBlk);
    } else {
        myers_peq_setup(peq, qp, n, nBlk);
    }

    uint32_t score = (uint32_t)n;
    out_scores[0] = score;

    if (nBlk == 1u) {
        uint64_t P0 = ~0ULL, M0 = 0ULL;
        for (size_t j = 0u; j < m; ++j) {
            uint8_t tb = revT ? tp[m - 1u - j] : tp[j];
            uint64_t Ph, Mh;
            myers_step64(P0, M0, peq[tb], 1ULL, 0ULL, &P0, &M0, &Ph, &Mh);
            score += (uint32_t)((Ph >> remBit) & 1ULL) - (uint32_t)((Mh >> remBit) & 1ULL);
            out_scores[j + 1u] = score;
        }
    } else if (nBlk == 2u) {
        uint64_t P0 = ~0ULL, M0 = 0ULL, P1 = ~0ULL, M1 = 0ULL;
        for (size_t j = 0u; j < m; ++j) {
            uint8_t tb = revT ? tp[m - 1u - j] : tp[j];
            const uint64_t* eqRow = peq + (size_t)tb * 2u;
            uint64_t Ph0, Mh0, Ph1, Mh1;
            myers_step64(P0, M0, eqRow[0], 1ULL, 0ULL, &P0, &M0, &Ph0, &Mh0);
            myers_step64(P1, M1, eqRow[1], (Ph0 >> 63) & 1ULL, (Mh0 >> 63) & 1ULL, &P1, &M1, &Ph1, &Mh1);
            score += (uint32_t)((Ph1 >> remBit) & 1ULL) - (uint32_t)((Mh1 >> remBit) & 1ULL);
            out_scores[j + 1u] = score;
        }
    } else {
        memset(vp_scratch, 0xFF, nBlk * sizeof(uint64_t));
        memset(vn_scratch, 0x00, nBlk * sizeof(uint64_t));
        const size_t lastBlk = nBlk - 1u;
        for (size_t j = 0u; j < m; ++j) {
            uint8_t tb = revT ? tp[m - 1u - j] : tp[j];
            const uint64_t* eqRow = peq + (size_t)tb * nBlk;
            uint64_t hinP = 1ULL, hinN = 0ULL;
            for (size_t b = 0u; b < lastBlk; ++b) {
                uint64_t Ph, Mh;
                myers_step64(vp_scratch[b], vn_scratch[b], eqRow[b], hinP, hinN,
                             &vp_scratch[b], &vn_scratch[b], &Ph, &Mh);
                hinP = (Ph >> 63) & 1ULL;
                hinN = (Mh >> 63) & 1ULL;
            }
            uint64_t PhLast, MhLast;
            myers_step64(vp_scratch[lastBlk], vn_scratch[lastBlk], eqRow[lastBlk], hinP, hinN,
                         &vp_scratch[lastBlk], &vn_scratch[lastBlk], &PhLast, &MhLast);
            score += (uint32_t)((PhLast >> remBit) & 1ULL) - (uint32_t)((MhLast >> remBit) & 1ULL);
            out_scores[j + 1u] = score;
        }
    }

    if (heap_peq) {
        free(peq);
    } else if (nBlk > 1u) {
        if (revQ) {
            myers_peq_clear_rev(peq, qp, n, nBlk);
        } else {
            myers_peq_clear(peq, qp, n, nBlk);
        }
    }
}

uint64_t leanalign_simd_myers_hirschberg_split(
    b_lean_obj_arg q, uint64_t qOff, uint64_t qLen,
    b_lean_obj_arg t, uint64_t tOff, uint64_t tLen) {
    size_t qStart = 0, n = 0, tStart = 0, m = 0;
    clamp_slice_u64(lean_sarray_size(q), qOff, qLen, &qStart, &n);
    clamp_slice_u64(lean_sarray_size(t), tOff, tLen, &tStart, &m);

    const uint8_t* qp = lean_sarray_cptr(q) + qStart;
    const uint8_t* tp = lean_sarray_cptr(t) + tStart;
    const size_t mid = n / 2u;
    const size_t remQ = n - mid;
    const size_t maxBlk = ((remQ > mid ? remQ : mid) + 63u) / 64u;

    size_t row_bytes = (m + 1u) * sizeof(uint32_t);
    size_t blk_bytes = (maxBlk > 0u ? maxBlk : 1u) * sizeof(uint64_t);

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    uint32_t* fwd = NULL;
    uint32_t* rev = NULL;
    uint64_t* vp_s = NULL;
    uint64_t* vn_s = NULL;
    int heap_buf = 0;

    if (ws != NULL) {
        leanalign_ws_reset(ws);
        size_t need = 2u * leanalign_align64(row_bytes) + 2u * leanalign_align64(blk_bytes) + 256u;
        if (leanalign_ws_ensure_capacity(ws, need)) {
            fwd  = (uint32_t*)leanalign_ws_alloc64(ws, row_bytes);
            rev  = (uint32_t*)leanalign_ws_alloc64(ws, row_bytes);
            vp_s = (uint64_t*)leanalign_ws_alloc64(ws, blk_bytes);
            vn_s = (uint64_t*)leanalign_ws_alloc64(ws, blk_bytes);
        }
    }
    if (fwd == NULL || rev == NULL || vp_s == NULL || vn_s == NULL) {
        fwd  = (uint32_t*)malloc(row_bytes);
        rev  = (uint32_t*)malloc(row_bytes);
        vp_s = (uint64_t*)malloc(blk_bytes);
        vn_s = (uint64_t*)malloc(blk_bytes);
        heap_buf = 1;
    }

    compute_myers_row_scores(ws, qp, mid, 0, tp, m, 0, fwd, vp_s, vn_s);
    compute_myers_row_scores(ws, qp + mid, remQ, 1, tp, m, 1, rev, vp_s, vn_s);

    uint64_t bestD = (uint64_t)fwd[0] + (uint64_t)rev[m];
    size_t bestJ = 0u;
    for (size_t j = 1u; j <= m; ++j) {
        uint64_t tot = (uint64_t)fwd[j] + (uint64_t)rev[m - j];
        if (tot < bestD) {
            bestD = tot;
            bestJ = j;
        }
    }

    if (heap_buf) {
        free(fwd);
        free(rev);
        free(vp_s);
        free(vn_s);
    } else if (ws != NULL) {
        leanalign_ws_reset(ws);
    }

    return (bestD << 32) | ((uint64_t)bestJ & 0xFFFFFFFFULL);
}

/* =========================================================================
 * Primitives 11 & 12: Exact Gap-Affine WFA & Linear-Space BiWFA
 * O(s) Centered Ring-Buffer Wavefronts in `leanalign_workspace_t` +
 * AVX2 8-Lane `WF_NEXT` + 64B Sentinel-Padded SWAR/AVX2 `WF_EXTEND`.
 * ========================================================================= */

#define LEANALIGN_WF_NULL32 (-1073741824)
#define LEANALIGN_WF_GUARD  16

typedef struct {
    int64_t  lo;
    int64_t  hi;
    int32_t  max_m;
    int32_t  max_i;
    int32_t  max_d;
    int32_t* m_ctr;
    int32_t* i_ctr;
    int32_t* d_ctr;
} wf_slot_t;

typedef struct {
    wf_slot_t* slots;
    size_t     ring_len;
    size_t     diag_cap;
    int32_t*   null_ctr;
    int32_t*   raw_slab;
    int        heap_slab;
} wf_ring_t;

static inline void fill_i32(int32_t* dst, size_t count, int32_t val) {
    for (size_t i = 0u; i < count; ++i) {
        dst[i] = val;
    }
}

/* Extend diagonal `k` from `j0` over 64-byte sentinel-padded buffers (`0x00` vs `0xFF`). */
static inline size_t wf_extend_padded_scalar(
    const uint8_t* q_pad, size_t n,
    const uint8_t* t_pad, size_t m,
    int64_t k, size_t j0) {
    int64_t i0_s = (int64_t)j0 - k;
    if (i0_s < 0) {
        return j0;
    }
    size_t i0 = (size_t)i0_s;
    if (i0 >= n || j0 >= m) {
        return j0;
    }
    size_t q_rem = n - i0;
    size_t t_rem = m - j0;
    size_t rem = (q_rem < t_rem) ? q_rem : t_rem;
    const uint8_t* qp = q_pad + i0;
    const uint8_t* tp = t_pad + j0;
    size_t step = 0u;
    while (step < rem) {
        uint64_t wq = 0, wt = 0;
        memcpy(&wq, qp + step, 8u);
        memcpy(&wt, tp + step, 8u);
        uint64_t diff = wq ^ wt;
        if (diff != 0ULL) {
#if defined(__BYTE_ORDER__) && (__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__)
            step += ((size_t)__builtin_ctzll(diff) >> 3);
            return j0 + (step < rem ? step : rem);
#else
            while (step < rem && qp[step] == tp[step]) {
                ++step;
            }
            return j0 + step;
#endif
        }
        step += 8u;
    }
    return j0 + rem;
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2,bmi2,popcnt")))
static inline size_t wf_extend_padded_avx2(
    const uint8_t* q_pad, size_t n,
    const uint8_t* t_pad, size_t m,
    int64_t k, size_t j0) {
    int64_t i0_s = (int64_t)j0 - k;
    if (i0_s < 0) {
        return j0;
    }
    size_t i0 = (size_t)i0_s;
    if (i0 >= n || j0 >= m) {
        return j0;
    }
    size_t q_rem = n - i0;
    size_t t_rem = m - j0;
    size_t rem = (q_rem < t_rem) ? q_rem : t_rem;
    const uint8_t* qp = q_pad + i0;
    const uint8_t* tp = t_pad + j0;

    /* Fast 8-byte SWAR check handles short runs (< 8 matches) in 3 cycles without AVX port latency. */
    uint64_t wq0 = 0, wt0 = 0;
    memcpy(&wq0, qp, 8u);
    memcpy(&wt0, tp, 8u);
    uint64_t diff0 = wq0 ^ wt0;
    if (diff0 != 0ULL) {
        size_t d = (size_t)__builtin_ctzll(diff0) >> 3;
        return j0 + (d < rem ? d : rem);
    }
    if (rem <= 8u) {
        return j0 + rem;
    }

    size_t step = 8u;
    while (step < rem) {
        __m256i vq = _mm256_loadu_si256((const __m256i*)(qp + step));
        __m256i vt = _mm256_loadu_si256((const __m256i*)(tp + step));
        uint32_t eq_mask = (uint32_t)_mm256_movemask_epi8(_mm256_cmpeq_epi8(vq, vt));
        if (eq_mask != 0xFFFFFFFFu) {
            step += (size_t)__builtin_ctz(~eq_mask);
            return j0 + (step < rem ? step : rem);
        }
        step += 32u;
    }
    return j0 + rem;
}
#endif

static int wf_ring_init(
    wf_ring_t* ring, leanalign_workspace_t* ws, size_t ring_len, size_t init_diag_cap) {
    memset(ring, 0, sizeof(*ring));
    ring->ring_len = ring_len;
    ring->diag_cap = init_diag_cap;

    size_t stride = 2u * init_diag_cap + 1u + 2u * (size_t)LEANALIGN_WF_GUARD;
    size_t num_arrays = 3u * ring_len + 1u;
    size_t slab_bytes = num_arrays * stride * sizeof(int32_t);
    size_t meta_bytes = ring_len * sizeof(wf_slot_t);

    if (ws != NULL) {
        ring->slots    = (wf_slot_t*)leanalign_ws_alloc64(ws, meta_bytes);
        ring->raw_slab = (int32_t*)leanalign_ws_alloc64(ws, slab_bytes);
    }
    if (ring->slots == NULL || ring->raw_slab == NULL) {
        ring->slots    = (wf_slot_t*)calloc(ring_len, sizeof(wf_slot_t));
        ring->raw_slab = (int32_t*)malloc(slab_bytes);
        if (ring->slots == NULL || ring->raw_slab == NULL) {
            free(ring->slots);
            free(ring->raw_slab);
            return 0;
        }
        ring->heap_slab = 1;
    }

    fill_i32(ring->raw_slab, num_arrays * stride, LEANALIGN_WF_NULL32);
    size_t center_off = (size_t)LEANALIGN_WF_GUARD + init_diag_cap;
    ring->null_ctr = ring->raw_slab + center_off;
    for (size_t r = 0u; r < ring_len; ++r) {
        int32_t* base = ring->raw_slab + (1u + 3u * r) * stride + center_off;
        ring->slots[r].lo    = 1;
        ring->slots[r].hi    = 0;
        ring->slots[r].max_m = LEANALIGN_WF_NULL32;
        ring->slots[r].max_i = LEANALIGN_WF_NULL32;
        ring->slots[r].max_d = LEANALIGN_WF_NULL32;
        ring->slots[r].m_ctr = base;
        ring->slots[r].i_ctr = base + stride;
        ring->slots[r].d_ctr = base + 2u * stride;
    }
    return 1;
}

static void wf_ring_destroy(wf_ring_t* ring) {
    if (ring->heap_slab) {
        free(ring->slots);
        free(ring->raw_slab);
    }
    memset(ring, 0, sizeof(*ring));
}

static int wf_ring_ensure_diag(
    wf_ring_t* ring, leanalign_workspace_t* ws, size_t needed_abs_k) {
    if (needed_abs_k <= ring->diag_cap) {
        return 1;
    }
    size_t new_cap = ring->diag_cap;
    while (new_cap < needed_abs_k) {
        new_cap *= 2u;
    }
    size_t stride = 2u * new_cap + 1u + 2u * (size_t)LEANALIGN_WF_GUARD;
    size_t num_arrays = 3u * ring->ring_len + 1u;
    size_t slab_bytes = num_arrays * stride * sizeof(int32_t);

    int32_t* new_slab = NULL;
    int new_heap = 0;
    if (!ring->heap_slab && ws != NULL) {
        new_slab = (int32_t*)leanalign_ws_alloc64(ws, slab_bytes);
    }
    if (new_slab == NULL) {
        new_slab = (int32_t*)malloc(slab_bytes);
        if (new_slab == NULL) {
            return 0;
        }
        new_heap = 1;
    }

    fill_i32(new_slab, num_arrays * stride, LEANALIGN_WF_NULL32);
    size_t center_off = (size_t)LEANALIGN_WF_GUARD + new_cap;
    int32_t* new_null_ctr = new_slab + center_off;

    for (size_t r = 0u; r < ring->ring_len; ++r) {
        int32_t* base = new_slab + (1u + 3u * r) * stride + center_off;
        int32_t* nm = base;
        int32_t* ni = base + stride;
        int32_t* nd = base + 2u * stride;
        int64_t lo = ring->slots[r].lo;
        int64_t hi = ring->slots[r].hi;
        if (lo <= hi) {
            size_t cnt = (size_t)(hi - lo + 1);
            memcpy(nm + lo, ring->slots[r].m_ctr + lo, cnt * sizeof(int32_t));
            memcpy(ni + lo, ring->slots[r].i_ctr + lo, cnt * sizeof(int32_t));
            memcpy(nd + lo, ring->slots[r].d_ctr + lo, cnt * sizeof(int32_t));
        }
        ring->slots[r].m_ctr = nm;
        ring->slots[r].i_ctr = ni;
        ring->slots[r].d_ctr = nd;
    }

    if (ring->heap_slab) {
        free(ring->raw_slab);
        if (!new_heap) {
            /* Keep slots metadata if allocated on heap earlier */
        }
    } else if (new_heap) {
        /* Copy slot metadata to heap so destroy frees cleanly */
        wf_slot_t* heap_slots = (wf_slot_t*)malloc(ring->ring_len * sizeof(wf_slot_t));
        if (heap_slots == NULL) {
            free(new_slab);
            return 0;
        }
        memcpy(heap_slots, ring->slots, ring->ring_len * sizeof(wf_slot_t));
        ring->slots = heap_slots;
    }

    ring->raw_slab  = new_slab;
    ring->null_ctr  = new_null_ctr;
    ring->diag_cap  = new_cap;
    ring->heap_slab = new_heap;
    return 1;
}

static inline void wf_slot_clear_active(wf_slot_t* slot) {
    if (slot->lo <= slot->hi) {
        for (int64_t k = slot->lo; k <= slot->hi; ++k) {
            slot->m_ctr[k] = LEANALIGN_WF_NULL32;
            slot->i_ctr[k] = LEANALIGN_WF_NULL32;
            slot->d_ctr[k] = LEANALIGN_WF_NULL32;
        }
        slot->lo = 1;
        slot->hi = 0;
    }
    slot->max_m = LEANALIGN_WF_NULL32;
    slot->max_i = LEANALIGN_WF_NULL32;
    slot->max_d = LEANALIGN_WF_NULL32;
}

static inline int32_t wf_inc32_scalar(int32_t v) {
    return (v < 0) ? LEANALIGN_WF_NULL32 : (v + 1);
}

static inline int32_t wf_max32_scalar(int32_t a, int32_t b) {
    return (a >= b) ? a : b;
}

static int wf_bounds_union(
    const wf_slot_t* b1, const wf_slot_t* b2, const wf_slot_t* b3,
    int64_t* out_lo, int64_t* out_hi) {
    int has = 0;
    int64_t lo = 1, hi = 0;
    if (b1 != NULL && b1->lo <= b1->hi) {
        lo = b1->lo;
        hi = b1->hi;
        has = 1;
    }
    if (b2 != NULL && b2->lo <= b2->hi) {
        int64_t l2 = b2->lo - 1;
        int64_t h2 = b2->hi + 1;
        if (!has) { lo = l2; hi = h2; has = 1; }
        else { if (l2 < lo) lo = l2; if (h2 > hi) hi = h2; }
    }
    if (b3 != NULL && b3->lo <= b3->hi) {
        int64_t l3 = b3->lo - 1;
        int64_t h3 = b3->hi + 1;
        if (!has) { lo = l3; hi = h3; has = 1; }
        else { if (l3 < lo) lo = l3; if (h3 > hi) hi = h3; }
    }
    *out_lo = lo;
    *out_hi = hi;
    return has;
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2,bmi2,popcnt")))
static inline int32_t hmax8_epi32_avx2(__m256i v) {
    int32_t tmp[8];
    _mm256_storeu_si256((__m256i*)tmp, v);
    int32_t best = tmp[0];
    for (int i = 1; i < 8; ++i) {
        if (tmp[i] > best) best = tmp[i];
    }
    return best;
}

__attribute__((target("avx2,bmi2,popcnt")))
static void wf_step_band_avx2(
    const uint8_t* q_pad, size_t n,
    const uint8_t* t_pad, size_t m,
    const int32_t* subM, const int32_t* oeM, const int32_t* eI, const int32_t* eD,
    int64_t lo, int64_t hi,
    int32_t* curM, int32_t* curI, int32_t* curD,
    int32_t* out_max_m, int32_t* out_max_i, int32_t* out_max_d) {
    const __m256i v_null   = _mm256_set1_epi32(LEANALIGN_WF_NULL32);
    const __m256i v_one    = _mm256_set1_epi32(1);
    const __m256i v_minus1 = _mm256_set1_epi32(-1);
    __m256i vmax_i = v_null;
    __m256i vmax_d = v_null;

    int64_t k = lo;
    for (; k + 7 <= hi; k += 8) {
        __m256i v_oe_p1 = _mm256_loadu_si256((const __m256i*)(oeM + k + 1));
        __m256i v_ei_p1 = _mm256_loadu_si256((const __m256i*)(eI  + k + 1));
        __m256i v_iv    = _mm256_max_epi32(v_oe_p1, v_ei_p1);

        __m256i v_oe_m1 = _mm256_loadu_si256((const __m256i*)(oeM + k - 1));
        __m256i v_ed_m1 = _mm256_loadu_si256((const __m256i*)(eD  + k - 1));
        __m256i v_dv_r  = _mm256_max_epi32(v_oe_m1, v_ed_m1);
        __m256i v_dv    = _mm256_blendv_epi8(
            v_null, _mm256_add_epi32(v_dv_r, v_one), _mm256_cmpgt_epi32(v_dv_r, v_minus1));

        __m256i v_sub0  = _mm256_loadu_si256((const __m256i*)(subM + k));
        __m256i v_msub  = _mm256_blendv_epi8(
            v_null, _mm256_add_epi32(v_sub0, v_one), _mm256_cmpgt_epi32(v_sub0, v_minus1));

        __m256i v_m0    = _mm256_max_epi32(v_msub, _mm256_max_epi32(v_iv, v_dv));
        vmax_i = _mm256_max_epi32(vmax_i, v_iv);
        vmax_d = _mm256_max_epi32(vmax_d, v_dv);
        _mm256_storeu_si256((__m256i*)(curI + k), v_iv);
        _mm256_storeu_si256((__m256i*)(curD + k), v_dv);
        _mm256_storeu_si256((__m256i*)(curM + k), v_m0);
    }

    int32_t max_i = hmax8_epi32_avx2(vmax_i);
    int32_t max_d = hmax8_epi32_avx2(vmax_d);
    for (; k <= hi; ++k) {
        int32_t iv = wf_max32_scalar(oeM[k + 1], eI[k + 1]);
        int32_t dv = wf_max32_scalar(wf_inc32_scalar(oeM[k - 1]), wf_inc32_scalar(eD[k - 1]));
        int32_t mSub = wf_inc32_scalar(subM[k]);
        int32_t m0 = wf_max32_scalar(mSub, wf_max32_scalar(iv, dv));
        curI[k] = iv;
        curD[k] = dv;
        curM[k] = m0;
        if (iv > max_i) max_i = iv;
        if (dv > max_d) max_d = dv;
    }

    int32_t max_m = LEANALIGN_WF_NULL32;
    for (int64_t d = lo; d <= hi; ++d) {
        int32_t m0 = curM[d];
        if (m0 >= 0 && (int64_t)m0 >= d) {
            int32_t ext = (int32_t)wf_extend_padded_avx2(q_pad, n, t_pad, m, d, (size_t)m0);
            curM[d] = ext;
            if (ext > max_m) max_m = ext;
        } else {
            curM[d] = LEANALIGN_WF_NULL32;
        }
    }
    *out_max_m = max_m;
    *out_max_i = max_i;
    *out_max_d = max_d;
}
#endif

static void wf_step_band_scalar(
    const uint8_t* q_pad, size_t n,
    const uint8_t* t_pad, size_t m,
    const int32_t* subM, const int32_t* oeM, const int32_t* eI, const int32_t* eD,
    int64_t lo, int64_t hi,
    int32_t* curM, int32_t* curI, int32_t* curD,
    int32_t* out_max_m, int32_t* out_max_i, int32_t* out_max_d) {
    int32_t max_m = LEANALIGN_WF_NULL32;
    int32_t max_i = LEANALIGN_WF_NULL32;
    int32_t max_d = LEANALIGN_WF_NULL32;
    for (int64_t d = lo; d <= hi; ++d) {
        int32_t iv = wf_max32_scalar(oeM[d + 1], eI[d + 1]);
        int32_t dv = wf_max32_scalar(wf_inc32_scalar(oeM[d - 1]), wf_inc32_scalar(eD[d - 1]));
        int32_t mSub = wf_inc32_scalar(subM[d]);
        int32_t m0 = wf_max32_scalar(mSub, wf_max32_scalar(iv, dv));
        curI[d] = iv;
        curD[d] = dv;
        if (iv > max_i) max_i = iv;
        if (dv > max_d) max_d = dv;
        if (m0 >= 0 && (int64_t)m0 >= d) {
            int32_t ext = (int32_t)wf_extend_padded_scalar(q_pad, n, t_pad, m, d, (size_t)m0);
            curM[d] = ext;
            if (ext > max_m) max_m = ext;
        } else {
            curM[d] = LEANALIGN_WF_NULL32;
        }
    }
    *out_max_m = max_m;
    *out_max_i = max_i;
    *out_max_d = max_d;
}

static int wf_step_ring_slot(
    wf_ring_t* ring, leanalign_workspace_t* ws, int use_avx2,
    const uint8_t* q_pad, size_t n,
    const uint8_t* t_pad, size_t m,
    int clamp_diag,
    size_t tx, size_t to, size_t te, size_t s) {
    const size_t rlen = ring->ring_len;
    const wf_slot_t* bSub = (s >= tx) ? &ring->slots[(s - tx) % rlen] : NULL;
    const wf_slot_t* bOE  = (s >= to + te) ? &ring->slots[(s - (to + te)) % rlen] : NULL;
    const wf_slot_t* bE   = (s >= te) ? &ring->slots[(s - te) % rlen] : NULL;

    wf_slot_t* dst = &ring->slots[s % rlen];
    int64_t rawLo = 1, rawHi = 0;
    if (!wf_bounds_union(bSub, bOE, bE, &rawLo, &rawHi)) {
        wf_slot_clear_active(dst);
        return 1;
    }

    int64_t lo = rawLo;
    int64_t hi = rawHi;
    if (clamp_diag) {
        int64_t minK = -(int64_t)n;
        int64_t maxK = (int64_t)m;
        if (lo < minK) lo = minK;
        if (hi > maxK) hi = maxK;
    }
    if (lo > hi) {
        wf_slot_clear_active(dst);
        return 1;
    }

    size_t absLo = (lo < 0) ? (size_t)(-lo) : (size_t)lo;
    size_t absHi = (hi < 0) ? (size_t)(-hi) : (size_t)hi;
    size_t needAbs = ((absLo > absHi) ? absLo : absHi) + 8u;
    if (!wf_ring_ensure_diag(ring, ws, needAbs)) {
        return 0;
    }

    /* Re-fetch pointers after potential ring growth! */
    bSub = (s >= tx) ? &ring->slots[(s - tx) % rlen] : NULL;
    bOE  = (s >= to + te) ? &ring->slots[(s - (to + te)) % rlen] : NULL;
    bE   = (s >= te) ? &ring->slots[(s - te) % rlen] : NULL;
    dst  = &ring->slots[s % rlen];

    int64_t oldLo = dst->lo;
    int64_t oldHi = dst->hi;

    const int32_t* subM = (bSub != NULL && bSub->lo <= bSub->hi) ? bSub->m_ctr : ring->null_ctr;
    const int32_t* oeM  = (bOE  != NULL && bOE->lo  <= bOE->hi)  ? bOE->m_ctr  : ring->null_ctr;
    const int32_t* eI   = (bE   != NULL && bE->lo   <= bE->hi)   ? bE->i_ctr   : ring->null_ctr;
    const int32_t* eD   = (bE   != NULL && bE->lo   <= bE->hi)   ? bE->d_ctr   : ring->null_ctr;

#if defined(LEANALIGN_ARCH_X86_64)
    if (use_avx2) {
        wf_step_band_avx2(q_pad, n, t_pad, m, subM, oeM, eI, eD, lo, hi,
                          dst->m_ctr, dst->i_ctr, dst->d_ctr,
                          &dst->max_m, &dst->max_i, &dst->max_d);
    } else {
        wf_step_band_scalar(q_pad, n, t_pad, m, subM, oeM, eI, eD, lo, hi,
                            dst->m_ctr, dst->i_ctr, dst->d_ctr,
                            &dst->max_m, &dst->max_i, &dst->max_d);
    }
#else
    (void)use_avx2;
    wf_step_band_scalar(q_pad, n, t_pad, m, subM, oeM, eI, eD, lo, hi,
                        dst->m_ctr, dst->i_ctr, dst->d_ctr,
                        &dst->max_m, &dst->max_i, &dst->max_d);
#endif

    /* Clear any stale entries from `oldLo .. oldHi` outside `[lo .. hi]`. */
    if (oldLo <= oldHi) {
        int64_t leftEnd = (oldHi < lo - 1) ? oldHi : (lo - 1);
        for (int64_t u = oldLo; u <= leftEnd; ++u) {
            dst->m_ctr[u] = LEANALIGN_WF_NULL32;
            dst->i_ctr[u] = LEANALIGN_WF_NULL32;
            dst->d_ctr[u] = LEANALIGN_WF_NULL32;
        }
        int64_t rightStart = (oldLo > hi + 1) ? oldLo : (hi + 1);
        for (int64_t u = rightStart; u <= oldHi; ++u) {
            dst->m_ctr[u] = LEANALIGN_WF_NULL32;
            dst->i_ctr[u] = LEANALIGN_WF_NULL32;
            dst->d_ctr[u] = LEANALIGN_WF_NULL32;
        }
    }

    /* Trim leading and trailing empty diagonals (`m < 0 && i < 0 && d < 0`). */
    int64_t tLo = lo;
    while (tLo <= hi &&
           dst->m_ctr[tLo] < 0 && dst->i_ctr[tLo] < 0 && dst->d_ctr[tLo] < 0) {
        ++tLo;
    }
    if (tLo > hi) {
        dst->lo = 1;
        dst->hi = 0;
        dst->max_m = LEANALIGN_WF_NULL32;
        dst->max_i = LEANALIGN_WF_NULL32;
        dst->max_d = LEANALIGN_WF_NULL32;
        return 1;
    }
    int64_t tHi = hi;
    while (tHi > tLo &&
           dst->m_ctr[tHi] < 0 && dst->i_ctr[tHi] < 0 && dst->d_ctr[tHi] < 0) {
        --tHi;
    }
    dst->lo = tLo;
    dst->hi = tHi;
    return 1;
}

uint64_t leanalign_simd_wfa_score(
    b_lean_obj_arg q, uint64_t qOff, uint64_t qLen,
    b_lean_obj_arg t, uint64_t tOff, uint64_t tLen,
    uint32_t tx, uint32_t to, uint32_t te, uint32_t maxSteps) {
    size_t qStart = 0, n = 0, tStart = 0, m = 0;
    clamp_slice_u64(lean_sarray_size(q), qOff, qLen, &qStart, &n);
    clamp_slice_u64(lean_sarray_size(t), tOff, tLen, &tStart, &m);

    if (tx == 0u || te == 0u || maxSteps >= 536870912u ||
        n >= 536870912u || m >= 536870912u) {
        return LEANALIGN_SIMD_OVERFLOW_FLAG;
    }

    const uint8_t* qp = lean_sarray_cptr(q) + qStart;
    const uint8_t* tp = lean_sarray_cptr(t) + tStart;
    const int64_t kEnd = (int64_t)m - (int64_t)n;

    int isa = active_simd_isa();
    int use_avx2 = (isa == LEANALIGN_ISA_AVX2 || isa == LEANALIGN_ISA_AVX512BW);

    /* Fast O(1) check for identical sequences (`s = 0`). */
    if (kEnd == 0) {
        uint64_t lcp0 = (isa == LEANALIGN_ISA_SCALAR)
            ? lcp_skip_scalar(qp, tp, n < m ? n : m)
#if defined(LEANALIGN_ARCH_X86_64)
            : (isa == LEANALIGN_ISA_AVX512BW ? lcp_skip_avx512(qp, tp, n < m ? n : m)
                                             : lcp_skip_avx2(qp, tp, n < m ? n : m));
#elif defined(LEANALIGN_ARCH_ARM64)
            : lcp_skip_neon(qp, tp, n < m ? n : m);
#else
            : lcp_skip_scalar(qp, tp, n < m ? n : m);
#endif
        if (lcp0 >= (uint64_t)m) {
            return 0ULL;
        }
        if (maxSteps == 0u) {
            return LEANALIGN_SIMD_OVERFLOW_FLAG;
        }
    } else if (maxSteps == 0u) {
        return LEANALIGN_SIMD_OVERFLOW_FLAG;
    }

    size_t maxLag = ((size_t)tx >= (size_t)to + (size_t)te)
        ? (size_t)tx
        : ((size_t)to + (size_t)te);
    size_t ringLen = maxLag + 2u;
    size_t initDiagCap = 256u;

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    uint8_t* q_pad = NULL;
    uint8_t* t_pad = NULL;
    int heap_seq = 0;

    if (ws != NULL) {
        leanalign_ws_reset(ws);
        size_t est_diag = (n + m < 2048u) ? (n + m + 64u) : (1024u + (n + m) / 3u);
        size_t est_stride = 2u * est_diag + 1u + 2u * (size_t)LEANALIGN_WF_GUARD;
        size_t init_need =
            leanalign_align64(n + 64u) + leanalign_align64(m + 64u) +
            leanalign_align64(ringLen * sizeof(wf_slot_t)) +
            2u * leanalign_align64((3u * ringLen + 1u) * est_stride * sizeof(int32_t)) + 512u;
        if (leanalign_ws_ensure_capacity(ws, init_need)) {
            (void)leanalign_ws_stage_padded_seqs(ws, qp, n, tp, m, &q_pad, &t_pad);
        }
    }
    if (q_pad == NULL || t_pad == NULL) {
        q_pad = (uint8_t*)malloc(n + 64u);
        t_pad = (uint8_t*)malloc(m + 64u);
        if (q_pad == NULL || t_pad == NULL) {
            free(q_pad);
            free(t_pad);
            return LEANALIGN_SIMD_OVERFLOW_FLAG;
        }
        if (n > 0u) memcpy(q_pad, qp, n);
        memset(q_pad + n, LEANALIGN_SENTINEL_QUERY, 64u);
        if (m > 0u) memcpy(t_pad, tp, m);
        memset(t_pad + m, LEANALIGN_SENTINEL_TARGET, 64u);
        heap_seq = 1;
    }

    wf_ring_t ring;
    if (!wf_ring_init(&ring, heap_seq ? NULL : ws, ringLen, initDiagCap)) {
        if (heap_seq) { free(q_pad); free(t_pad); }
        else if (ws != NULL) leanalign_ws_reset(ws);
        return LEANALIGN_SIMD_OVERFLOW_FLAG;
    }

    /* Initialize s = 0 */
    size_t j0 =
#if defined(LEANALIGN_ARCH_X86_64)
        use_avx2 ? wf_extend_padded_avx2(q_pad, n, t_pad, m, 0, 0u)
                 : wf_extend_padded_scalar(q_pad, n, t_pad, m, 0, 0u);
#else
        wf_extend_padded_scalar(q_pad, n, t_pad, m, 0, 0u);
#endif
    ring.slots[0].lo = 0;
    ring.slots[0].hi = 0;
    ring.slots[0].m_ctr[0] = (int32_t)j0;
    ring.slots[0].i_ctr[0] = LEANALIGN_WF_NULL32;
    ring.slots[0].d_ctr[0] = LEANALIGN_WF_NULL32;

    uint64_t result = LEANALIGN_SIMD_OVERFLOW_FLAG;
    size_t maxS = (size_t)maxSteps;
    for (size_t s = 1u; s <= maxS; ++s) {
        if (!wf_step_ring_slot(&ring, heap_seq ? NULL : ws, use_avx2,
                               q_pad, n, t_pad, m, 0,
                               (size_t)tx, (size_t)to, (size_t)te, s)) {
            break;
        }
        const wf_slot_t* cur = &ring.slots[s % ringLen];
        if (cur->lo <= kEnd && kEnd <= cur->hi) {
            int32_t mEnd = cur->m_ctr[kEnd];
            if (mEnd >= 0 && (int64_t)m <= (int64_t)mEnd) {
                result = (uint64_t)s;
                break;
            }
        }
    }

    wf_ring_destroy(&ring);
    if (heap_seq) {
        free(q_pad);
        free(t_pad);
    } else if (ws != NULL) {
        leanalign_ws_reset(ws);
    }
    return result;
}

typedef struct {
    int    found;
    size_t bestS;
    size_t stMid;
    size_t iMid;
    size_t jMid;
} bi_mid_acc_t;

static inline int pick_interior_mid_c(
    size_t n, size_t m, int64_t kf, int64_t jLo, int64_t jHi,
    size_t* out_iM, size_t* out_jM) {
    if (jLo > jHi) {
        return 0;
    }
    size_t jMid0 = int64_to_nat(jLo + jHi) / 2u;
    size_t iMid0 = int64_to_nat((int64_t)jMid0 - kf);
    size_t iM = iMid0, jM = jMid0;
    if (iMid0 + jMid0 == 0u && jLo < jHi) {
        size_t j1 = int64_to_nat(jHi);
        iM = int64_to_nat((int64_t)j1 - kf);
        jM = j1;
    } else if (iMid0 + jMid0 == n + m && jLo < jHi) {
        size_t j1 = int64_to_nat(jLo);
        iM = int64_to_nat((int64_t)j1 - kf);
        jM = j1;
    }
    if (iM <= n && jM <= m && (iM + jM) > 0u && (iM + jM) < (n + m)) {
        *out_iM = iM;
        *out_jM = jM;
        return 1;
    }
    return 0;
}

static inline int64_t max_i64(int64_t a, int64_t b) { return (a >= b) ? a : b; }
static inline int64_t min_i64(int64_t a, int64_t b) { return (a <= b) ? a : b; }

static inline void bi_check_diag_scalar_one(
    size_t n, size_t m, size_t to, size_t sumS, int64_t kEnd, int64_t kf,
    const int32_t* fM, const int32_t* fI, const int32_t* fD,
    const int32_t* rM, const int32_t* rI, const int32_t* rD,
    bi_mid_acc_t* acc) {
    int64_t kr = kEnd - kf;

    /* 1. M + M overlap (`stMid = 0`, penalty `sf + sr`) */
    if (!acc->found || sumS < acc->bestS) {
        int32_t jf32 = fM[kf];
        int32_t jr32 = rM[kr];
        if (jf32 >= 0 && jr32 >= 0 && (int64_t)jf32 + (int64_t)jr32 >= (int64_t)m) {
            int64_t jLo = max_i64(0, max_i64(kf, (int64_t)m - (int64_t)jr32));
            int64_t jHi = min_i64((int64_t)m, min_i64((int64_t)n + kf, (int64_t)jf32));
            size_t iM = 0, jM = 0;
            if (pick_interior_mid_c(n, m, kf, jLo, jHi, &iM, &jM)) {
                acc->found = 1;
                acc->bestS = sumS;
                acc->stMid = 0u;
                acc->iMid  = iM;
                acc->jMid  = jM;
            }
        }
    }

    /* 2. I + I overlap (`stMid = 1`, penalty `sf + sr - to`, requires `1 <= iMid <= n - 1`) */
    if (n >= 2u && sumS >= to) {
        size_t totI = sumS - to;
        if (!acc->found || totI < acc->bestS) {
            int32_t jf32 = fI[kf];
            int32_t jr32 = rI[kr];
            if (jf32 >= 0 && jr32 >= 0 && (int64_t)jf32 + (int64_t)jr32 >= (int64_t)m) {
                int64_t jLo = max_i64(0, max_i64(kf + 1, (int64_t)m - (int64_t)jr32));
                int64_t jHi = min_i64((int64_t)m, min_i64((int64_t)(n - 1u) + kf, (int64_t)jf32));
                size_t iM = 0, jM = 0;
                if (pick_interior_mid_c(n, m, kf, jLo, jHi, &iM, &jM)) {
                    acc->found = 1;
                    acc->bestS = totI;
                    acc->stMid = 1u;
                    acc->iMid  = iM;
                    acc->jMid  = jM;
                }
            }
        }
    }

    /* 3. D + D overlap (`stMid = 2`, penalty `sf + sr - to`, requires `1 <= jMid <= m - 1`) */
    if (m >= 2u && sumS >= to) {
        size_t totD = sumS - to;
        if (!acc->found || totD < acc->bestS) {
            int32_t jf32 = fD[kf];
            int32_t jr32 = rD[kr];
            if (jf32 >= 0 && jr32 >= 0 && (int64_t)jf32 + (int64_t)jr32 >= (int64_t)m) {
                int64_t jLo = max_i64(1, max_i64(kf, (int64_t)m - (int64_t)jr32));
                int64_t jHi = min_i64((int64_t)(m - 1u), min_i64((int64_t)n + kf, (int64_t)jf32));
                size_t iM = 0, jM = 0;
                if (pick_interior_mid_c(n, m, kf, jLo, jHi, &iM, &jM)) {
                    acc->found = 1;
                    acc->bestS = totD;
                    acc->stMid = 2u;
                    acc->iMid  = iM;
                    acc->jMid  = jM;
                }
            }
        }
    }
}

#if defined(LEANALIGN_ARCH_X86_64)
__attribute__((target("avx2,bmi2,popcnt")))
static void bi_scan_overlap_avx2(
    size_t n, size_t m, size_t to, size_t sumS, int64_t kEnd,
    int64_t kfLo, int64_t kfHi,
    const int32_t* fM, const int32_t* fI, const int32_t* fD,
    const int32_t* rM, const int32_t* rI, const int32_t* rD,
    bi_mid_acc_t* acc) {
    const __m256i v_rev_idx = _mm256_setr_epi32(7, 6, 5, 4, 3, 2, 1, 0);
    const __m256i v_m_m1    = _mm256_set1_epi32((int32_t)m - 1);

    int64_t kf = kfLo;
    for (; kf + 7 <= kfHi; kf += 8) {
        int64_t kr_base = kEnd - kf - 7;
        __m256i vfM = _mm256_loadu_si256((const __m256i*)(fM + kf));
        __m256i vrM = _mm256_permutevar8x32_epi32(
            _mm256_loadu_si256((const __m256i*)(rM + kr_base)), v_rev_idx);
        __m256i hitM = _mm256_cmpgt_epi32(_mm256_add_epi32(vfM, vrM), v_m_m1);

        __m256i vfI = _mm256_loadu_si256((const __m256i*)(fI + kf));
        __m256i vrI = _mm256_permutevar8x32_epi32(
            _mm256_loadu_si256((const __m256i*)(rI + kr_base)), v_rev_idx);
        __m256i hitI = _mm256_cmpgt_epi32(_mm256_add_epi32(vfI, vrI), v_m_m1);

        __m256i vfD = _mm256_loadu_si256((const __m256i*)(fD + kf));
        __m256i vrD = _mm256_permutevar8x32_epi32(
            _mm256_loadu_si256((const __m256i*)(rD + kr_base)), v_rev_idx);
        __m256i hitD = _mm256_cmpgt_epi32(_mm256_add_epi32(vfD, vrD), v_m_m1);

        __m256i any_hit = _mm256_or_si256(hitM, _mm256_or_si256(hitI, hitD));
        if (_mm256_testz_si256(any_hit, any_hit)) {
            continue;
        }
        for (int64_t u = kf; u < kf + 8; ++u) {
            bi_check_diag_scalar_one(n, m, to, sumS, kEnd, u, fM, fI, fD, rM, rI, rD, acc);
        }
    }
    for (; kf <= kfHi; ++kf) {
        bi_check_diag_scalar_one(n, m, to, sumS, kEnd, kf, fM, fI, fD, rM, rI, rD, acc);
    }
}
#endif

static void bi_check_pair_c(
    int use_avx2,
    size_t n, size_t m, size_t to, size_t sf, size_t sr, int64_t kEnd,
    const wf_slot_t* fB, const wf_slot_t* rB, bi_mid_acc_t* acc) {
    if (fB->lo > fB->hi || rB->lo > rB->hi) {
        return;
    }
    size_t sumS = sf + sr;
    if (acc->found && sumS >= acc->bestS + to && sumS >= acc->bestS) {
        return;
    }

    /* Exact O(1) wavefront-reach upper-bound pruning:
     * Since `fM[k] <= fB->max_m` and `rM[kr] <= rB->max_m` for every diagonal,
     * if none of M+M, I+I, D+D can even reach `m` (or beat `acc->bestS`),
     * zero diagonals in `[kfLo .. kfHi]` can overlap! */
    int canM = (!acc->found || sumS < acc->bestS) &&
               (fB->max_m >= 0 && rB->max_m >= 0 &&
                (int64_t)fB->max_m + (int64_t)rB->max_m >= (int64_t)m);
    int canI = (n >= 2u && sumS >= to) && (!acc->found || (sumS - to) < acc->bestS) &&
               (fB->max_i >= 0 && rB->max_i >= 0 &&
                (int64_t)fB->max_i + (int64_t)rB->max_i >= (int64_t)m);
    int canD = (m >= 2u && sumS >= to) && (!acc->found || (sumS - to) < acc->bestS) &&
               (fB->max_d >= 0 && rB->max_d >= 0 &&
                (int64_t)fB->max_d + (int64_t)rB->max_d >= (int64_t)m);
    if (!canM && !canI && !canD) {
        return;
    }

    int64_t kfLo = max_i64(-(int64_t)n, max_i64(fB->lo, kEnd - rB->hi));
    int64_t kfHi = min_i64((int64_t)m, min_i64(fB->hi, kEnd - rB->lo));
    if (kfLo > kfHi) {
        return;
    }

    const int32_t* fM = fB->m_ctr;
    const int32_t* fI = fB->i_ctr;
    const int32_t* fD = fB->d_ctr;
    const int32_t* rM = rB->m_ctr;
    const int32_t* rI = rB->i_ctr;
    const int32_t* rD = rB->d_ctr;

#if defined(LEANALIGN_ARCH_X86_64)
    if (use_avx2) {
        bi_scan_overlap_avx2(n, m, to, sumS, kEnd, kfLo, kfHi, fM, fI, fD, rM, rI, rD, acc);
        return;
    }
#else
    (void)use_avx2;
#endif
    for (int64_t kf = kfLo; kf <= kfHi; ++kf) {
        bi_check_diag_scalar_one(n, m, to, sumS, kEnd, kf, fM, fI, fD, rM, rI, rD, acc);
    }
}

uint64_t leanalign_simd_biwfa_split(
    b_lean_obj_arg q, uint64_t qOff, uint64_t qLen,
    b_lean_obj_arg t, uint64_t tOff, uint64_t tLen,
    uint32_t tx, uint32_t to, uint32_t te,
    uint8_t stIn, uint8_t tc) {
    size_t qStart = 0, n = 0, tStart = 0, m = 0;
    clamp_slice_u64(lean_sarray_size(q), qOff, qLen, &qStart, &n);
    clamp_slice_u64(lean_sarray_size(t), tOff, tLen, &tStart, &m);

    if (tx == 0u || te == 0u || (n + m) <= 2u ||
        n >= 1048576u || m >= 1048576u ||
        tx > 16384u || to > 16384u || te > 16384u) {
        return 0ULL;
    }

    const uint8_t* qp = lean_sarray_cptr(q) + qStart;
    const uint8_t* tp = lean_sarray_cptr(t) + tStart;

    const size_t x = (size_t)tx;
    const size_t o = (size_t)to;
    const size_t e = (size_t)te;
    const size_t maxStep = (x >= o + e) ? x : (o + e);
    size_t rawHalf = ((n + m + 2u) * (o + e + x)) / 2u + maxStep + 2u;
    const size_t maxHalfS = (rawHalf < 1048575u) ? rawHalf : 1048575u;
    const int64_t kEnd = (int64_t)m - (int64_t)n;
    const size_t ringLen = maxStep + 2u;
    const size_t initDiagCap = 256u;

    int isa = active_simd_isa();
    int use_avx2 = (isa == LEANALIGN_ISA_AVX2 || isa == LEANALIGN_ISA_AVX512BW);

    leanalign_workspace_t* ws = leanalign_tls_active_ws();
    uint8_t* q_pad     = NULL;
    uint8_t* t_pad     = NULL;
    uint8_t* q_rev_pad = NULL;
    uint8_t* t_rev_pad = NULL;
    int heap_seq = 0;

    if (ws != NULL) {
        leanalign_ws_reset(ws);
        size_t est_diag = (n + m < 2048u) ? (n + m + 64u) : (1024u + (n + m) / 3u);
        size_t est_stride = 2u * est_diag + 1u + 2u * (size_t)LEANALIGN_WF_GUARD;
        size_t one_ring_bytes =
            leanalign_align64(ringLen * sizeof(wf_slot_t)) +
            2u * leanalign_align64((3u * ringLen + 1u) * est_stride * sizeof(int32_t));
        size_t init_need =
            2u * leanalign_align64(n + 64u) +
            2u * leanalign_align64(m + 64u) +
            2u * one_ring_bytes + 1024u;
        if (leanalign_ws_ensure_capacity(ws, init_need)) {
            (void)leanalign_ws_stage_padded_seqs(ws, qp, n, tp, m, &q_pad, &t_pad);
            q_rev_pad = (uint8_t*)leanalign_ws_alloc64(ws, n + 64u);
            t_rev_pad = (uint8_t*)leanalign_ws_alloc64(ws, m + 64u);
        }
    }
    if (q_pad == NULL || t_pad == NULL || q_rev_pad == NULL || t_rev_pad == NULL) {
        q_pad     = (uint8_t*)malloc(n + 64u);
        t_pad     = (uint8_t*)malloc(m + 64u);
        q_rev_pad = (uint8_t*)malloc(n + 64u);
        t_rev_pad = (uint8_t*)malloc(m + 64u);
        if (!q_pad || !t_pad || !q_rev_pad || !t_rev_pad) {
            free(q_pad); free(t_pad); free(q_rev_pad); free(t_rev_pad);
            return 0ULL;
        }
        if (n > 0u) memcpy(q_pad, qp, n);
        memset(q_pad + n, LEANALIGN_SENTINEL_QUERY, 64u);
        if (m > 0u) memcpy(t_pad, tp, m);
        memset(t_pad + m, LEANALIGN_SENTINEL_TARGET, 64u);
        heap_seq = 1;
    }

    for (size_t i = 0u; i < n; ++i) {
        q_rev_pad[i] = qp[n - 1u - i];
    }
    memset(q_rev_pad + n, LEANALIGN_SENTINEL_QUERY, 64u);
    for (size_t j = 0u; j < m; ++j) {
        t_rev_pad[j] = tp[m - 1u - j];
    }
    memset(t_rev_pad + m, LEANALIGN_SENTINEL_TARGET, 64u);

    wf_ring_t fRing, rRing;
    if (!wf_ring_init(&fRing, heap_seq ? NULL : ws, ringLen, initDiagCap)) {
        if (heap_seq) { free(q_pad); free(t_pad); free(q_rev_pad); free(t_rev_pad); }
        else if (ws != NULL) leanalign_ws_reset(ws);
        return 0ULL;
    }
    if (!wf_ring_init(&rRing, heap_seq ? NULL : ws, ringLen, initDiagCap)) {
        wf_ring_destroy(&fRing);
        if (heap_seq) { free(q_pad); free(t_pad); free(q_rev_pad); free(t_rev_pad); }
        else if (ws != NULL) leanalign_ws_reset(ws);
        return 0ULL;
    }

    bi_mid_acc_t acc;
    acc.found = 0;
    acc.bestS = 0u;
    acc.stMid = 0u;
    acc.iMid  = 0u;
    acc.jMid  = 0u;

    for (size_t s = 0u; s <= maxHalfS; ++s) {
        if (s == 0u) {
            size_t jf0 =
#if defined(LEANALIGN_ARCH_X86_64)
                use_avx2 ? wf_extend_padded_avx2(q_pad, n, t_pad, m, 0, 0u)
                         : wf_extend_padded_scalar(q_pad, n, t_pad, m, 0, 0u);
#else
                wf_extend_padded_scalar(q_pad, n, t_pad, m, 0, 0u);
#endif
            fRing.slots[0].lo = 0;
            fRing.slots[0].hi = 0;
            fRing.slots[0].m_ctr[0] = (int32_t)jf0;
            fRing.slots[0].i_ctr[0] = (stIn == 1u) ? 0 : LEANALIGN_WF_NULL32;
            fRing.slots[0].d_ctr[0] = (stIn == 2u) ? 0 : LEANALIGN_WF_NULL32;
            fRing.slots[0].max_m = fRing.slots[0].m_ctr[0];
            fRing.slots[0].max_i = fRing.slots[0].i_ctr[0];
            fRing.slots[0].max_d = fRing.slots[0].d_ctr[0];

            rRing.slots[0].lo = 0;
            rRing.slots[0].hi = 0;
            if (tc == 1u) {
                rRing.slots[0].m_ctr[0] = LEANALIGN_WF_NULL32;
                rRing.slots[0].i_ctr[0] = 0;
                rRing.slots[0].d_ctr[0] = LEANALIGN_WF_NULL32;
            } else if (tc == 2u) {
                rRing.slots[0].m_ctr[0] = LEANALIGN_WF_NULL32;
                rRing.slots[0].i_ctr[0] = LEANALIGN_WF_NULL32;
                rRing.slots[0].d_ctr[0] = 0;
            } else {
                size_t jr0 =
#if defined(LEANALIGN_ARCH_X86_64)
                    use_avx2 ? wf_extend_padded_avx2(q_rev_pad, n, t_rev_pad, m, 0, 0u)
                             : wf_extend_padded_scalar(q_rev_pad, n, t_rev_pad, m, 0, 0u);
#else
                    wf_extend_padded_scalar(q_rev_pad, n, t_rev_pad, m, 0, 0u);
#endif
                rRing.slots[0].m_ctr[0] = (int32_t)jr0;
                rRing.slots[0].i_ctr[0] = LEANALIGN_WF_NULL32;
                rRing.slots[0].d_ctr[0] = LEANALIGN_WF_NULL32;
            }
            rRing.slots[0].max_m = rRing.slots[0].m_ctr[0];
            rRing.slots[0].max_i = rRing.slots[0].i_ctr[0];
            rRing.slots[0].max_d = rRing.slots[0].d_ctr[0];
        } else {
            if (!wf_step_ring_slot(&fRing, heap_seq ? NULL : ws, use_avx2,
                                   q_pad, n, t_pad, m, 1, x, o, e, s) ||
                !wf_step_ring_slot(&rRing, heap_seq ? NULL : ws, use_avx2,
                                   q_rev_pad, n, t_rev_pad, m, 1, x, o, e, s)) {
                acc.found = 0;
                break;
            }
        }

        size_t win = (s < maxStep) ? s : maxStep;
        const wf_slot_t* fCur = &fRing.slots[s % ringLen];
        for (size_t sr = s - win; sr <= s; ++sr) {
            bi_check_pair_c(use_avx2, n, m, o, s, sr, kEnd, fCur, &rRing.slots[sr % ringLen], &acc);
        }
        const wf_slot_t* rCur = &rRing.slots[s % ringLen];
        for (size_t sf = s - win; sf < s; ++sf) {
            bi_check_pair_c(use_avx2, n, m, o, sf, s, kEnd, &fRing.slots[sf % ringLen], rCur, &acc);
        }

        if (acc.found && (2u * s >= acc.bestS + o + maxStep)) {
            break;
        }
    }

    wf_ring_destroy(&rRing);
    wf_ring_destroy(&fRing);
    if (heap_seq) {
        free(q_pad);
        free(t_pad);
        free(q_rev_pad);
        free(t_rev_pad);
    } else if (ws != NULL) {
        leanalign_ws_reset(ws);
    }

    if (!acc.found || acc.bestS >= 2097152u || acc.iMid >= 1048576u || acc.jMid >= 1048576u) {
        return 0ULL;
    }
    return (1ULL << 63) |
           (((uint64_t)acc.stMid & 0x3ULL) << 61) |
           (((uint64_t)acc.bestS & 0x1FFFFFULL) << 40) |
           (((uint64_t)acc.iMid  & 0xFFFFFULL)  << 20) |
           ((uint64_t)acc.jMid   & 0xFFFFFULL);
}
