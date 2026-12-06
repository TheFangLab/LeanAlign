#define _POSIX_C_SOURCE 200809L
#include "leanalign.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

/*
 * Gate 4 Native C11 Long-Read Throughput & Linear-Memory Benchmark
 * Evaluates 1,000 bp, 10,000 bp, and 100,000 bp pairs at 1% (PacBio HiFi),
 * 5% (ONT), and 15% divergence, measuring single-core `leanalign_align_ws`
 * latency, exact `leanalign_workspace_peak_bytes`, and hot-path reallocations.
 */

static uint64_t splitmix64(uint64_t* state) {
    uint64_t z = (*state += 0x9E3779B97F4A7C15ULL);
    z = (z ^ (z >> 30)) * 0xBF58476D1CE4E5B9ULL;
    z = (z ^ (z >> 27)) * 0x94D049BB133111EBULL;
    return z ^ (z >> 31);
}

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static size_t mutate_dna(
    uint64_t* rng, const uint8_t* src, size_t len, uint32_t rate_permille,
    uint8_t* dst, size_t dst_cap) {
    static const uint8_t alpha[4] = { 'A', 'C', 'G', 'T' };
    size_t out = 0u;
    for (size_t i = 0u; i < len && out + 8u < dst_cap; ++i) {
        uint64_t r = splitmix64(rng);
        uint32_t roll = (uint32_t)(r % 1000ULL);
        if (roll < rate_permille) {
            uint32_t kind = (uint32_t)((r >> 16) % 10u);
            if (kind < 5u) {
                /* Substitution (guaranteed different base) */
                uint8_t cur = src[i];
                uint8_t rep = alpha[((r >> 24) % 3u)];
                if (rep == cur) rep = 'T';
                if (rep == cur) rep = 'G';
                dst[out++] = rep;
            } else if (kind < 8u) {
                /* Insertion of 1..2 bases */
                size_t ins = 1u + (size_t)((r >> 28) & 1u);
                for (size_t k = 0u; k < ins && out + 2u < dst_cap; ++k) {
                    dst[out++] = alpha[(splitmix64(rng)) & 3u];
                }
                dst[out++] = src[i];
            } else {
                /* Deletion of 1 base */
                continue;
            }
        } else {
            dst[out++] = src[i];
        }
    }
    if (out == 0u) {
        dst[out++] = 'A';
    }
    return out;
}

typedef struct {
    uint8_t** qs;
    uint8_t** ts;
    size_t*   qls;
    size_t*   tls;
    size_t    count;
} pair_batch_t;

static pair_batch_t make_dataset(size_t seq_len, uint32_t div_permille, size_t count) {
    pair_batch_t b;
    b.count = count;
    b.qs  = (uint8_t**)calloc(count, sizeof(uint8_t*));
    b.ts  = (uint8_t**)calloc(count, sizeof(uint8_t*));
    b.qls = (size_t*)calloc(count, sizeof(size_t));
    b.tls = (size_t*)calloc(count, sizeof(size_t));

    uint64_t rng = 0x20261206ULL ^ ((uint64_t)seq_len << 16) ^ (uint64_t)div_permille;
    static const uint8_t alpha[4] = { 'A', 'C', 'G', 'T' };
    size_t t_cap = seq_len + seq_len / 2u + 64u;

    for (size_t i = 0u; i < count; ++i) {
        b.qs[i] = (uint8_t*)malloc(seq_len);
        b.ts[i] = (uint8_t*)malloc(t_cap);
        for (size_t k = 0u; k < seq_len; ++k) {
            b.qs[i][k] = alpha[splitmix64(&rng) & 3u];
        }
        b.qls[i] = seq_len;
        b.tls[i] = mutate_dna(&rng, b.qs[i], seq_len, div_permille, b.ts[i], t_cap);
    }
    return b;
}

static void free_dataset(pair_batch_t* b) {
    for (size_t i = 0u; i < b->count; ++i) {
        free(b->qs[i]);
        free(b->ts[i]);
    }
    free(b->qs);
    free(b->ts);
    free(b->qls);
    free(b->tls);
}

static void bench_one(
    const char* track, size_t seq_len, uint32_t div_pct,
    const char* engine, const char* task_lbl,
    const pair_batch_t* batch, const leanalign_options_t* opts, int repeats) {
    leanalign_workspace_t* ws = leanalign_workspace_create(65536u);
    leanalign_result_t res;

    /* Warmup & ensure all pairs warm the workspace ceiling before checking hot-path realloc == 0 */
    for (size_t i = 0u; i < batch->count; ++i) {
        if (leanalign_align_ws(ws, batch->qs[i], batch->qls[i],
                               batch->ts[i], batch->tls[i], opts, &res) != LEANALIGN_OK) {
            fprintf(stderr, "Benchmark call failed on %s / %s\n", engine, task_lbl);
            abort();
        }
        leanalign_result_free(&res);
    }
    uint64_t realloc_before = leanalign_workspace_realloc_count(ws);

    double best_sec = 1e30;
    for (int r = 0; r < repeats; ++r) {
        double t0 = now_sec();
        for (size_t i = 0u; i < batch->count; ++i) {
            (void)leanalign_align_ws(ws, batch->qs[i], batch->qls[i],
                                     batch->ts[i], batch->tls[i], opts, &res);
            leanalign_result_free(&res);
        }
        double dt = now_sec() - t0;
        if (dt < best_sec) best_sec = dt;
    }

    uint64_t hot_reallocs = leanalign_workspace_realloc_count(ws) - realloc_before;
    double ws_kb = (double)leanalign_workspace_peak_bytes(ws) / 1024.0;
    double lat_ms = (best_sec * 1000.0) / (double)batch->count;

    printf("%-10s | %7zu | %3u%% | %-26s | %-5s | %10.3f ms | %9.1f KB | %llu\n",
           track, seq_len, div_pct, engine, task_lbl,
           lat_ms, ws_kb, (unsigned long long)hot_reallocs);
    fflush(stdout);

    leanalign_workspace_free(ws);
}

int main(void) {
    if (leanalign_init() != LEANALIGN_OK) {
        return 1;
    }

    printf("LeanAlign M4 Native Long-Read Benchmark | version=%s | isa=%s\n",
           leanalign_version(), leanalign_simd_isa());
    printf("====================================================================================================\n");
    printf("%-10s | %7s | %4s | %-26s | %-5s | %13s | %12s | %s\n",
           "Track", "Length", "Div", "Engine", "Task", "Latency/Pair", "WS Peak Mem", "HotRealloc");
    printf("----------------------------------------------------------------------------------------------------\n");

    const size_t lengths[3]  = { 1000u, 10000u, 100000u };
    const size_t counts[3]   = { 50u,   10u,    1u      };
    const int    repeats[3]  = { 3,     2,      1       };
    const uint32_t divs[3]   = { 1u,    5u,     15u     };

    for (int li = 0; li < 3; ++li) {
        size_t len = lengths[li];
        size_t cnt = counts[li];
        int rep = repeats[li];

        for (int di = 0; di < 3; ++di) {
            uint32_t div_pct = divs[di];
            pair_batch_t ds = make_dataset(len, div_pct * 10u, cnt);

            /* 1. Track 1: Edit Distance & Hirschberg */
            leanalign_options_t opt_ed = leanalign_default_options();
            opt_ed.mode = LEANALIGN_MODE_NW;
            opt_ed.backend = LEANALIGN_BACKEND_MYERS;

            opt_ed.task = LEANALIGN_TASK_DISTANCE;
            opt_ed.k = -1;
            bench_one("EditDist", len, div_pct, "M4 Banded Myers (k=-1)", "SCORE", &ds, &opt_ed, rep);

            opt_ed.k = (int64_t)((len * div_pct * 2u) / 100u + 32u);
            bench_one("EditDist", len, div_pct, "M4 Banded Myers (k=2d)", "SCORE", &ds, &opt_ed, rep);

            opt_ed.k = -1;
            opt_ed.task = LEANALIGN_TASK_PATH;
            bench_one("EditDist", len, div_pct, "M4 Hirschberg Linear", "PATH", &ds, &opt_ed, rep);

            /* 2. Track 2: Gap-Affine WFA / BiWFA vs M3 Gotoh SIMD */
            leanalign_options_t opt_wfa = leanalign_default_options();
            opt_wfa.mode = LEANALIGN_MODE_NW;
            opt_wfa.score_model = LEANALIGN_SCORE_AFFINE;
            opt_wfa.scoring.match_score = 2;
            opt_wfa.scoring.mismatch_penalty = 4u;
            opt_wfa.scoring.gap_open = 4u;
            opt_wfa.scoring.gap_extend = 2u;
            opt_wfa.backend = LEANALIGN_BACKEND_WFA;

            opt_wfa.task = LEANALIGN_TASK_DISTANCE;
            bench_one("GapAffine", len, div_pct, "M4 Exact WFA", "SCORE", &ds, &opt_wfa, rep);

            opt_wfa.task = LEANALIGN_TASK_PATH;
            bench_one("GapAffine", len, div_pct, "M4 Linear BiWFA", "PATH", &ds, &opt_wfa, rep);

            if (len <= 10000u || div_pct == 1u) {
                leanalign_options_t opt_gotoh = opt_wfa;
                opt_gotoh.backend = LEANALIGN_BACKEND_GOTOH;
                opt_gotoh.task = LEANALIGN_TASK_DISTANCE;
                bench_one("GapAffine", len, div_pct, "M3 Gotoh AVX2", "SCORE", &ds, &opt_gotoh,
                          (len == 100000u) ? 1 : rep);
                if (len <= 10000u) {
                    opt_gotoh.task = LEANALIGN_TASK_PATH;
                    bench_one("GapAffine", len, div_pct, "M3 Gotoh O(nm) Trace", "PATH", &ds, &opt_gotoh, 1);
                }
            }

            free_dataset(&ds);
        }
    }

    return 0;
}
