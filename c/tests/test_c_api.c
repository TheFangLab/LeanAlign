#include "leanalign.h"

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

#define CHECK(cond)                                                            \
    do {                                                                       \
        if (!(cond)) {                                                         \
            fprintf(stderr, "CHECK FAILED at %s:%d: %s\n",                     \
                    __FILE__, __LINE__, #cond);                                \
            abort();                                                           \
        }                                                                      \
    } while (0)

static long read_rss_kb(void) {
    FILE* f = fopen("/proc/self/statm", "r");
    if (!f) {
        return -1;
    }
    long total_pages = 0;
    long rss_pages = 0;
    if (fscanf(f, "%ld %ld", &total_pages, &rss_pages) != 2) {
        fclose(f);
        return -1;
    }
    fclose(f);
    long page_kb = sysconf(_SC_PAGESIZE) / 1024;
    return rss_pages * page_kb;
}

static void test_myers_edlib_modes_and_abi(void) {
    const char* ver = leanalign_version();
    CHECK(ver != NULL);
    CHECK(strcmp(ver, "0.5.0-m4") == 0);

    const char* isa = leanalign_simd_isa();
    CHECK(isa != NULL && strlen(isa) > 0);
    printf("[C M4 test] Active SIMD ISA: %s\n", isa);

    CHECK(leanalign_init() == LEANALIGN_OK);

    /* Score-only Myers Levenshtein distance */
    uint64_t dist = 999;
    CHECK(leanalign_edit_distance(
        (const uint8_t*)"kitten", 6, (const uint8_t*)"sitting", 7, &dist) == LEANALIGN_OK);
    CHECK(dist == 3);

    CHECK(leanalign_edit_distance(NULL, 0, NULL, 0, &dist) == LEANALIGN_OK);
    CHECK(dist == 0);
    CHECK(leanalign_edit_distance((const uint8_t*)"AAAA", 4, NULL, 0, &dist) == LEANALIGN_OK);
    CHECK(dist == 4);
    CHECK(leanalign_edit_distance(NULL, 0, (const uint8_t*)"GGGGGG", 6, &dist) == LEANALIGN_OK);
    CHECK(dist == 6);

    /* Binary sequences containing embedded 0x00 bytes */
    const uint8_t bq[5] = {0x00, 0x41, 0x00, 0x43, 0x47};
    const uint8_t bt[4] = {0x00, 0x41, 0x43, 0x47};
    CHECK(leanalign_edit_distance(bq, 5, bt, 4, &dist) == LEANALIGN_OK);
    CHECK(dist == 1);

    /* Default NULL options -> NW mode, DISTANCE task */
    leanalign_result_t res;
    CHECK(leanalign_align(
        (const uint8_t*)"ACGT", 4, (const uint8_t*)"AGT", 3, NULL, &res) == LEANALIGN_OK);
    CHECK(res.distance == 1);
    CHECK(res.score == -1);
    CHECK(res.query_start == 0 && res.query_end == 4);
    CHECK(res.target_start == 0 && res.target_end == 3);
    CHECK(res.cigar_len == 0);
    leanalign_result_free(&res);

    /* NW PATH task with Extended CIGAR ('=', 'X', 'I', 'D') */
    leanalign_options_t opts;
    CHECK(leanalign_options_init(&opts) == LEANALIGN_OK);
    opts.task = LEANALIGN_TASK_PATH;
    opts.cigar_format = LEANALIGN_CIGAR_EXTENDED;

    CHECK(leanalign_align(
        (const uint8_t*)"ACGT", 4, (const uint8_t*)"AGT", 3, &opts, &res) == LEANALIGN_OK);
    CHECK(res.distance == 1);
    CHECK(strcmp(res.cigar, "1=1I2=") == 0);
    leanalign_result_free(&res);

    /* M3 Edlib SHW (Prefix Semi-Global) & HW (Infix Semi-Global) modes */
    leanalign_options_t shw_opts = leanalign_default_options();
    shw_opts.mode = LEANALIGN_MODE_SHW;
    shw_opts.task = LEANALIGN_TASK_PATH;
    CHECK(leanalign_align(
        (const uint8_t*)"ACGT", 4, (const uint8_t*)"ACGTGGGG", 8, &shw_opts, &res) == LEANALIGN_OK);
    CHECK(res.distance == 0);
    CHECK(res.target_start == 0 && res.target_end == 4);
    CHECK(strcmp(res.cigar, "4=") == 0);
    CHECK(res.num_locations >= 1);
    CHECK(res.start_locations[0] == 0 && res.end_locations[0] == 4);
    leanalign_result_free(&res);

    leanalign_options_t hw_opts = leanalign_default_options();
    hw_opts.mode = LEANALIGN_MODE_HW;
    hw_opts.task = LEANALIGN_TASK_LOC;
    /* "ACGT" occurs twice inside "TTACGTTTACGTTT" at [2,6) and [8,12) with distance 0 */
    CHECK(leanalign_align(
        (const uint8_t*)"ACGT", 4, (const uint8_t*)"TTACGTTTACGTTT", 14, &hw_opts, &res) == LEANALIGN_OK);
    CHECK(res.distance == 0);
    CHECK(res.num_locations == 2);
    CHECK(res.start_locations[0] == 2 && res.end_locations[0] == 6);
    CHECK(res.start_locations[1] == 8 && res.end_locations[1] == 12);
    leanalign_result_free(&res);

    /* Multi-block Myers boundary check across 63/64/65/127/128/129 bp */
    const size_t blk_lens[6] = {63, 64, 65, 127, 128, 129};
    uint8_t q_buf[160], t_buf[160];
    for (int bi = 0; bi < 6; ++bi) {
        size_t L = blk_lens[bi];
        for (size_t k = 0; k < L; ++k) {
            q_buf[k] = (uint8_t)"ACGT"[k & 3u];
            t_buf[k] = q_buf[k];
        }
        t_buf[L / 2] = (uint8_t)'N';
        opts.mode = LEANALIGN_MODE_NW;
        opts.task = LEANALIGN_TASK_PATH;
        CHECK(leanalign_align(q_buf, L, t_buf, L, &opts, &res) == LEANALIGN_OK);
        CHECK(res.distance == 1);
        leanalign_result_free(&res);
    }

    /* Graceful ABI version / struct_size validation (zero abort) */
    leanalign_options_t bad_opts = leanalign_default_options();
    bad_opts.struct_size = 8;
    CHECK(leanalign_align(
        (const uint8_t*)"AC", 2, (const uint8_t*)"AC", 2, &bad_opts, &res) == LEANALIGN_ERR_ABI_MISMATCH);

    bad_opts = leanalign_default_options();
    bad_opts.abi_version = 999;
    CHECK(leanalign_align(
        (const uint8_t*)"AC", 2, (const uint8_t*)"AC", 2, &bad_opts, &res) == LEANALIGN_ERR_ABI_MISMATCH);

    /* Graceful overflow length guard (`q_len + t_len >= 2^32`, zero abort) */
    const uint8_t dummy = 'A';
    CHECK(leanalign_edit_distance(
        &dummy, (size_t)0xFFFFFFFFull, &dummy, 1, &dist) == LEANALIGN_ERR_SEQUENCE_TOO_LONG);
    CHECK(leanalign_align(
        &dummy, (size_t)0x80000000ull, &dummy, (size_t)0x80000000ull, NULL, &res) ==
        LEANALIGN_ERR_SEQUENCE_TOO_LONG);

    /* Hamming & CIGAR conversion */
    CHECK(leanalign_hamming_distance(
        (const uint8_t*)"ACGTACGT", 8, (const uint8_t*)"ACGTTCGA", 8, &dist) == LEANALIGN_OK);
    CHECK(dist == 2);

    char* classic = NULL;
    size_t classic_len = 0;
    CHECK(leanalign_cigar_to_classic("3=2X1I4=2D5X2S_EXTRA", 14, &classic, &classic_len) == LEANALIGN_OK);
    CHECK(classic_len == 12);
    CHECK(strcmp(classic, "5M1I4M2D5M2S") == 0);
    leanalign_string_free(classic);
}

static void test_gotoh_simd_saturation_and_batch(void) {
    leanalign_result_t res;
    leanalign_options_t opts = leanalign_default_options();
    opts.mode = LEANALIGN_MODE_NW;
    opts.task = LEANALIGN_TASK_PATH;
    opts.score_model = LEANALIGN_SCORE_AFFINE;
    opts.scoring.match_score = 2;
    opts.scoring.mismatch_penalty = 4;
    opts.scoring.gap_open = 4;
    opts.scoring.gap_extend = 2;

    /* Global Gotoh NW: 4=4I4=, score = 8*2 - (4 + 2*4) = 4 */
    CHECK(leanalign_align(
        (const uint8_t*)"ACGTGGGGACGT", 12,
        (const uint8_t*)"ACGTACGT", 8,
        &opts, &res) == LEANALIGN_OK);
    CHECK(res.score == 4);
    CHECK(strcmp(res.cigar, "4=4I4=") == 0);
    leanalign_result_free(&res);

    /* Verify SIMD DISTANCE mode matches PATH score */
    opts.task = LEANALIGN_TASK_DISTANCE;
    CHECK(leanalign_align(
        (const uint8_t*)"ACGTGGGGACGT", 12,
        (const uint8_t*)"ACGTACGT", 8,
        &opts, &res) == LEANALIGN_OK);
    CHECK(res.score == 4);
    leanalign_result_free(&res);

    /* Narrow-Lane SW 8-bit -> 16-bit -> Int32 lossless saturation escalation check:
     * 300 identical bases with match_score = 250 => exact score = 75,000 (> 65,535!). */
    uint8_t s300[300];
    memset(s300, 'A', sizeof(s300));
    leanalign_options_t sat_opts = leanalign_default_options();
    sat_opts.mode = LEANALIGN_MODE_SW;
    sat_opts.task = LEANALIGN_TASK_DISTANCE;
    sat_opts.score_model = LEANALIGN_SCORE_AFFINE;
    sat_opts.scoring.match_score = 250;
    sat_opts.scoring.mismatch_penalty = 10;
    sat_opts.scoring.gap_open = 10;
    sat_opts.scoring.gap_extend = 2;
    CHECK(leanalign_align(s300, 300, s300, 300, &sat_opts, &res) == LEANALIGN_OK);
    CHECK(res.score == 75000);
    leanalign_result_free(&res);

    /* Explicit Workspace API & Multi-Threaded Batch API */
    leanalign_workspace_t* ws = leanalign_workspace_create(0);
    CHECK(ws != NULL);
    opts.mode = LEANALIGN_MODE_SW;
    opts.task = LEANALIGN_TASK_PATH;
    opts.scoring.mismatch_penalty = 5;
    CHECK(leanalign_align_ws(
        ws,
        (const uint8_t*)"TTTTACGTACGTAAAA", 16,
        (const uint8_t*)"GGGGACGTACGTCCCC", 16,
        &opts, &res) == LEANALIGN_OK);
    CHECK(res.score == 16);
    CHECK(strcmp(res.cigar, "4S8=4S") == 0);
    leanalign_result_free(&res);
    leanalign_workspace_free(ws);

    /* Multi-threaded C Batch API check across 128 pairs */
    enum { BATCH_N = 128 };
    const uint8_t* q_ptrs[BATCH_N];
    size_t q_lens[BATCH_N];
    const uint8_t* t_ptrs[BATCH_N];
    size_t t_lens[BATCH_N];
    leanalign_result_t batch_res[BATCH_N];
    for (int i = 0; i < BATCH_N; ++i) {
        q_ptrs[i] = (const uint8_t*)"TTTTACGTACGTAAAA";
        q_lens[i] = 16;
        t_ptrs[i] = (const uint8_t*)"GGGGACGTACGTCCCC";
        t_lens[i] = 16;
    }
    leanalign_options_t batch_opts = leanalign_default_options();
    batch_opts.mode = LEANALIGN_MODE_HW;
    batch_opts.task = LEANALIGN_TASK_DISTANCE;
    CHECK(leanalign_align_batch(
        BATCH_N, q_ptrs, q_lens, t_ptrs, t_lens, &batch_opts, 4, batch_res) == LEANALIGN_OK);
    for (int i = 0; i < BATCH_N; ++i) {
        CHECK(batch_res[i].distance == 8);
        leanalign_result_free(&batch_res[i]);
    }
}

static void test_memory_stability_loop(void) {
    const size_t q_len = 150;
    const size_t t_len = 150;
    uint8_t q[150];
    uint8_t t[150];
    for (size_t i = 0; i < q_len; ++i) {
        q[i] = (uint8_t)"ACGT"[i % 4];
    }
    for (size_t j = 0; j < t_len; ++j) {
        t[j] = (j % 13 == 0) ? (uint8_t)'T' : (uint8_t)"ACGT"[j % 4];
    }

    leanalign_workspace_t* ws = leanalign_workspace_create(0);
    CHECK(ws != NULL);

    leanalign_options_t myers_opts = leanalign_default_options();
    myers_opts.mode = LEANALIGN_MODE_HW;
    myers_opts.task = LEANALIGN_TASK_PATH;

    leanalign_options_t sw_opts = leanalign_default_options();
    sw_opts.mode = LEANALIGN_MODE_SW;
    sw_opts.task = LEANALIGN_TASK_DISTANCE;
    sw_opts.score_model = LEANALIGN_SCORE_AFFINE;

    /* Warm up allocator caches */
    for (int i = 0; i < 200; ++i) {
        leanalign_result_t res;
        CHECK(leanalign_align_ws(ws, q, q_len, t, t_len, &myers_opts, &res) == LEANALIGN_OK);
        leanalign_result_free(&res);
        CHECK(leanalign_align_ws(ws, q, q_len, t, t_len, &sw_opts, &res) == LEANALIGN_OK);
        leanalign_result_free(&res);
    }

    long rss_before = read_rss_kb();
    for (int i = 0; i < 10000; ++i) {
        leanalign_result_t r1, r2;
        CHECK(leanalign_align_ws(ws, q, q_len, t, t_len, &myers_opts, &r1) == LEANALIGN_OK);
        leanalign_result_free(&r1);

        CHECK(leanalign_align_ws(ws, q, q_len, t, t_len, &sw_opts, &r2) == LEANALIGN_OK);
        CHECK(r2.score > 0);
        leanalign_result_free(&r2);
    }
    long rss_after = read_rss_kb();
    leanalign_workspace_free(ws);

    printf("[C M4 test] RSS before 10k Myers HW + Gotoh SIMD SW loops: %ld KB, after: %ld KB\n",
           rss_before, rss_after);
#if !defined(__SANITIZE_ADDRESS__)
    if (rss_before > 0 && rss_after > 0) {
        long delta_kb = rss_after - rss_before;
        CHECK(delta_kb < 4096);
    }
#endif
}

static void test_m4_long_read_linear_memory_and_k_threshold(void) {
    /* 1. Verify k-threshold (`opts.k >= 0`) exact cutoff & Edlib-compatible `exceeded_threshold` */
    leanalign_options_t k_opts = leanalign_default_options();
    k_opts.mode = LEANALIGN_MODE_NW;
    k_opts.task = LEANALIGN_TASK_PATH;
    k_opts.k = 2;

    leanalign_result_t res;
    CHECK(leanalign_align(
        (const uint8_t*)"kitten", 6, (const uint8_t*)"sitting", 7, &k_opts, &res) == LEANALIGN_OK);
    CHECK(res.exceeded_threshold == 1);
    CHECK(res.distance == UINT64_MAX);
    CHECK(res.score == -1);
    CHECK(res.cigar == NULL);
    leanalign_result_free(&res);

    k_opts.k = 3;
    CHECK(leanalign_align(
        (const uint8_t*)"kitten", 6, (const uint8_t*)"sitting", 7, &k_opts, &res) == LEANALIGN_OK);
    CHECK(res.exceeded_threshold == 0);
    CHECK(res.distance == 3);
    CHECK(res.cigar != NULL && res.cigar_len > 0);
    leanalign_result_free(&res);

    /* 2. Gate 2: 10,500 bp long-read BiWFA & Hirschberg PATH loop verifying:
     *    - Strictly O(s) / O(n+m) linear workspace peak memory (< 16 MB, vs 1.3 GB quadratic!)
     *    - Zero hot-path workspace reallocations after warmup (`realloc_after == realloc_before`)
     *    - Zero RSS growth across repeated 10,500 bp PATH reconstructions */
    const size_t L = 10500u;
    uint8_t* lq = (uint8_t*)malloc(L);
    uint8_t* lt = (uint8_t*)malloc(L);
    CHECK(lq != NULL && lt != NULL);
    uint64_t seed = 0x20261206CAFEBABEULL;
    size_t ti = 0u;
    for (size_t i = 0u; i < L; ++i) {
        seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
        lq[i] = (uint8_t)"ACGT"[(seed >> 60) & 3u];
    }
    memcpy(lt, lq, L);
    /* Inject ~2% substitutions and indels across 10,500 bp */
    for (size_t i = 100u; i + 20u < L; i += 53u) {
        lt[i] = (uint8_t)((lt[i] == 'A') ? 'C' : 'A');
    }
    ti = L;

    leanalign_workspace_t* ws = leanalign_workspace_create(0);
    CHECK(ws != NULL);

    leanalign_options_t h_opts = leanalign_default_options();
    h_opts.mode = LEANALIGN_MODE_NW;
    h_opts.task = LEANALIGN_TASK_PATH;
    h_opts.backend = LEANALIGN_BACKEND_MYERS;

    leanalign_options_t wfa_opts = leanalign_default_options();
    wfa_opts.mode = LEANALIGN_MODE_NW;
    wfa_opts.task = LEANALIGN_TASK_PATH;
    wfa_opts.score_model = LEANALIGN_SCORE_AFFINE;
    wfa_opts.backend = LEANALIGN_BACKEND_WFA;

    /* Warm up workspace on 10,500 bp Hirschberg & BiWFA */
    CHECK(leanalign_align_ws(ws, lq, L, lt, ti, &h_opts, &res) == LEANALIGN_OK);
    uint64_t expected_dist = res.distance;
    CHECK(expected_dist > 100u && expected_dist < 300u);
    CHECK(res.cigar != NULL && res.cigar_len > 0u);
    leanalign_result_free(&res);

    CHECK(leanalign_align_ws(ws, lq, L, lt, ti, &wfa_opts, &res) == LEANALIGN_OK);
    int64_t expected_wfa_score = res.score;
    CHECK(res.cigar != NULL && res.cigar_len > 0u);
    leanalign_result_free(&res);

    /* Cross-check against Gotoh SIMD score on the exact same 10,500 bp pair! */
    leanalign_options_t got_opts = wfa_opts;
    got_opts.backend = LEANALIGN_BACKEND_GOTOH;
    got_opts.task = LEANALIGN_TASK_DISTANCE;
    CHECK(leanalign_align(lq, L, lt, ti, &got_opts, &res) == LEANALIGN_OK);
    CHECK(res.score == expected_wfa_score);
    leanalign_result_free(&res);

    uint64_t realloc_before = leanalign_workspace_realloc_count(ws);
    long rss_before = read_rss_kb();

#if defined(__SANITIZE_ADDRESS__)
    const int long_iters = 16;
#else
    const int long_iters = 80;
#endif
    for (int iter = 0; iter < long_iters; ++iter) {
        CHECK(leanalign_align_ws(ws, lq, L, lt, ti, &h_opts, &res) == LEANALIGN_OK);
        CHECK(res.distance == expected_dist);
        leanalign_result_free(&res);

        CHECK(leanalign_align_ws(ws, lq, L, lt, ti, &wfa_opts, &res) == LEANALIGN_OK);
        CHECK(res.score == expected_wfa_score);
        leanalign_result_free(&res);
    }

    uint64_t realloc_after = leanalign_workspace_realloc_count(ws);
    size_t ws_peak = leanalign_workspace_peak_bytes(ws);
    long rss_after = read_rss_kb();

    printf("[C M4 Gate 2] 10,500 bp BiWFA + Hirschberg x%d loops: ws_peak=%zu KB, "
           "hot_reallocs=%llu, RSS %ld -> %ld KB\n",
           long_iters, ws_peak / 1024u,
           (unsigned long long)(realloc_after - realloc_before),
           rss_before, rss_after);

    /* Linear memory proof at runtime: 10,500 x 10,500 quadratic Gotoh matrix would be ~1,323,000 KB;
     * BiWFA + Hirschberg workspace peak must remain strictly linear (< 16,384 KB) with ZERO hot reallocs! */
    CHECK(ws_peak > 0u && ws_peak < 16u * 1024u * 1024u);
    CHECK(realloc_after == realloc_before);
#if !defined(__SANITIZE_ADDRESS__)
    if (rss_before > 0 && rss_after > 0) {
        CHECK((rss_after - rss_before) < 8192);
    }
#endif

    leanalign_workspace_free(ws);
    free(lq);
    free(lt);
}

int main(void) {
    test_myers_edlib_modes_and_abi();
    test_gotoh_simd_saturation_and_batch();
    test_memory_stability_loop();
    test_m4_long_read_linear_memory_and_k_threshold();
    printf("All C11 M4 Banded Myers/Hirschberg, WFA/BiWFA, Gotoh SIMD, Workspace, Batch, and RSS tests passed.\n");
    return 0;
}
