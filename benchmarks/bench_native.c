#define _POSIX_C_SOURCE 200809L
#include "leanalign.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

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

static void free_batch_results(leanalign_result_t* results, size_t count) {
    for (size_t i = 0; i < count; ++i) {
        leanalign_result_free(&results[i]);
    }
}

static void run_length_bench(size_t len, size_t count, size_t mt_threads) {
    uint8_t** qs = (uint8_t**)calloc(count, sizeof(uint8_t*));
    uint8_t** ts = (uint8_t**)calloc(count, sizeof(uint8_t*));
    size_t* qls = (size_t*)calloc(count, sizeof(size_t));
    size_t* tls = (size_t*)calloc(count, sizeof(size_t));
    leanalign_result_t* results = (leanalign_result_t*)calloc(count, sizeof(leanalign_result_t));

    uint64_t rng = 0x20261205ULL ^ (uint64_t)len;
    uint64_t total_cells = 0;
    for (size_t i = 0; i < count; ++i) {
        qs[i] = (uint8_t*)malloc(len);
        ts[i] = (uint8_t*)malloc(len);
        qls[i] = len;
        tls[i] = len;
        for (size_t k = 0; k < len; ++k) {
            uint8_t b = (uint8_t)"ACGT"[splitmix64(&rng) & 3u];
            qs[i][k] = b;
            ts[i][k] = ((splitmix64(&rng) % 16u) == 0u) ? (uint8_t)"ACGT"[splitmix64(&rng) & 3u] : b;
        }
        total_cells += (uint64_t)len * (uint64_t)len;
    }

    leanalign_workspace_t* ws = leanalign_workspace_create(len * 4u);
    leanalign_options_t opt_myers = leanalign_default_options();
    opt_myers.mode = LEANALIGN_MODE_NW;
    opt_myers.task = LEANALIGN_TASK_DISTANCE;

    leanalign_options_t opt_hw = leanalign_default_options();
    opt_hw.mode = LEANALIGN_MODE_HW;
    opt_hw.task = LEANALIGN_TASK_DISTANCE;

    leanalign_options_t opt_sw = leanalign_default_options();
    opt_sw.mode = LEANALIGN_MODE_SW;
    opt_sw.task = LEANALIGN_TASK_DISTANCE;
    opt_sw.score_model = LEANALIGN_SCORE_AFFINE;
    opt_sw.scoring.match_score = 2;
    opt_sw.scoring.mismatch_penalty = 4u;
    opt_sw.scoring.gap_open = 4u;
    opt_sw.scoring.gap_extend = 2u;

    /* Warmup */
    (void)leanalign_align_ws(ws, qs[0], qls[0], ts[0], tls[0], &opt_myers, &results[0]);
    leanalign_result_free(&results[0]);

    /* 1. Explicit Workspace single-core Myers NW */
    double t0 = now_sec();
    for (size_t i = 0; i < count; ++i) {
        (void)leanalign_align_ws(ws, qs[i], qls[i], ts[i], tls[i], &opt_myers, &results[i]);
        leanalign_result_free(&results[i]);
    }
    double dt_myers_ws = now_sec() - t0;

    /* 2. Batch MT Myers NW */
    t0 = now_sec();
    (void)leanalign_align_batch(
        count, (const uint8_t* const*)qs, qls, (const uint8_t* const*)ts, tls,
        &opt_myers, mt_threads, results);
    double dt_myers_mt = now_sec() - t0;
    free_batch_results(results, count);

    /* 3. Explicit Workspace single-core Myers HW */
    t0 = now_sec();
    for (size_t i = 0; i < count; ++i) {
        (void)leanalign_align_ws(ws, qs[i], qls[i], ts[i], tls[i], &opt_hw, &results[i]);
        leanalign_result_free(&results[i]);
    }
    double dt_hw_ws = now_sec() - t0;

    /* 4. Batch MT Myers HW */
    t0 = now_sec();
    (void)leanalign_align_batch(
        count, (const uint8_t* const*)qs, qls, (const uint8_t* const*)ts, tls,
        &opt_hw, mt_threads, results);
    double dt_hw_mt = now_sec() - t0;
    free_batch_results(results, count);

    /* 5. Explicit Workspace single-core Gotoh SW Narrow SIMD */
    t0 = now_sec();
    for (size_t i = 0; i < count; ++i) {
        (void)leanalign_align_ws(ws, qs[i], qls[i], ts[i], tls[i], &opt_sw, &results[i]);
        leanalign_result_free(&results[i]);
    }
    double dt_sw_ws = now_sec() - t0;

    /* 6. Batch MT Gotoh SW Narrow SIMD */
    t0 = now_sec();
    (void)leanalign_align_batch(
        count, (const uint8_t* const*)qs, qls, (const uint8_t* const*)ts, tls,
        &opt_sw, mt_threads, results);
    double dt_sw_mt = now_sec() - t0;
    free_batch_results(results, count);

    printf("C Native | %5zu bp | Myers NW  | 1T ws: %8.2f us (%7.3f GCUPS) | %2zuT batch: %8.2f us (%7.3f GCUPS)\n",
           len, (dt_myers_ws * 1e6) / (double)count, ((double)total_cells / dt_myers_ws) / 1e9,
           mt_threads, (dt_myers_mt * 1e6) / (double)count, ((double)total_cells / dt_myers_mt) / 1e9);
    printf("C Native | %5zu bp | Myers HW  | 1T ws: %8.2f us (%7.3f GCUPS) | %2zuT batch: %8.2f us (%7.3f GCUPS)\n",
           len, (dt_hw_ws * 1e6) / (double)count, ((double)total_cells / dt_hw_ws) / 1e9,
           mt_threads, (dt_hw_mt * 1e6) / (double)count, ((double)total_cells / dt_hw_mt) / 1e9);
    printf("C Native | %5zu bp | Gotoh SW  | 1T ws: %8.2f us (%7.3f GCUPS) | %2zuT batch: %8.2f us (%7.3f GCUPS)\n",
           len, (dt_sw_ws * 1e6) / (double)count, ((double)total_cells / dt_sw_ws) / 1e9,
           mt_threads, (dt_sw_mt * 1e6) / (double)count, ((double)total_cells / dt_sw_mt) / 1e9);
    printf("--------------------------------------------------------------------------------------------------------\n");

    leanalign_workspace_free(ws);
    for (size_t i = 0; i < count; ++i) {
        free(qs[i]);
        free(ts[i]);
    }
    free(qs);
    free(ts);
    free(qls);
    free(tls);
    free(results);
}

int main(void) {
    printf("LeanAlign Pure C11 Native Benchmark | version=%s | simd_isa=%s\n",
           leanalign_version(), leanalign_simd_isa());
    printf("========================================================================================================\n");
    run_length_bench(150u, 4000u, 16u);
    run_length_bench(1000u, 800u, 16u);
    run_length_bench(10000u, 32u, 16u);
    return 0;
}
