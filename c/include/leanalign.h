#ifndef LEANALIGN_H
#define LEANALIGN_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

#if defined(_WIN32)
  #define LEANALIGN_API __declspec(dllexport)
#else
  #define LEANALIGN_API __attribute__((visibility("default")))
#endif

/** Current ABI version for `leanalign_options_t` binary compatibility checks. */
#define LEANALIGN_OPTIONS_ABI_VERSION 4u

/** Number of entries in a flat 256x256 byte-indexed substitution matrix. */
#define LEANALIGN_CUSTOM_MATRIX_SIZE 65536u

/** Maximum combined sequence length (`query_len + target_len < 2^32`) guaranteed overflow-free. */
#define LEANALIGN_MAX_COMBINED_LEN 0xFFFFFFFFull

/** Status codes returned by all LeanAlign C API functions (never triggers abort()). */
typedef enum leanalign_status {
    LEANALIGN_OK                    = 0,
    LEANALIGN_ERR_LENGTH_MISMATCH   = 1,
    LEANALIGN_ERR_INVALID_ARGUMENT  = 2,
    LEANALIGN_ERR_OUT_OF_MEMORY     = 3,
    LEANALIGN_ERR_RUNTIME_INIT      = 4,
    LEANALIGN_ERR_UNSUPPORTED_MODE  = 5,
    LEANALIGN_ERR_SEQUENCE_TOO_LONG = 6,
    LEANALIGN_ERR_ABI_MISMATCH      = 7,
    LEANALIGN_ERR_WORKSPACE_IN_USE  = 8
} leanalign_status_t;

/**
 * Alignment objective mode (modeled on Edlib's mode taxonomy, extended with Smith-Waterman):
 *   - LEANALIGN_MODE_NW  : Global end-to-end alignment (Myers Levenshtein or Gotoh Needleman-Wunsch)
 *   - LEANALIGN_MODE_SHW : Prefix semi-global alignment (free trailing gaps on target)
 *   - LEANALIGN_MODE_HW  : Infix semi-global alignment (free leading & trailing gaps on target)
 *   - LEANALIGN_MODE_SW  : Local substring alignment (Gotoh Smith-Waterman)
 */
typedef enum leanalign_mode {
    LEANALIGN_MODE_NW  = 0,
    LEANALIGN_MODE_SHW = 1,
    LEANALIGN_MODE_HW  = 2,
    LEANALIGN_MODE_SW  = 3
} leanalign_mode_t;

/**
 * Computation granularity task (modeled on Edlib's EdlibAlignTask):
 *   - LEANALIGN_TASK_DISTANCE : Compute optimal distance / score only
 *   - LEANALIGN_TASK_LOC      : Compute optimal distance / score and all optimal start/end locations
 *   - LEANALIGN_TASK_PATH     : Compute full verified CIGAR alignment path and coordinates
 */
typedef enum leanalign_task {
    LEANALIGN_TASK_DISTANCE = 0,
    LEANALIGN_TASK_LOC      = 1,
    LEANALIGN_TASK_PATH     = 2
} leanalign_task_t;

/** Output SAM CIGAR dialect selector. */
typedef enum leanalign_cigar_mode {
    /** Default: Extended SAM CIGAR ('=', 'X', 'I', 'D', 'S'). */
    LEANALIGN_CIGAR_EXTENDED = 0,
    /** Classic SAM CIGAR merging '=' and 'X' into 'M' ('M', 'I', 'D', 'S'). */
    LEANALIGN_CIGAR_CLASSIC  = 1
} leanalign_cigar_mode_t;

/**
 * Scoring model selector for `leanalign_align`:
 *   - LEANALIGN_SCORE_DEFAULT       : Unit-cost Myers in NW/SHW/HW modes; `options->scoring` affine in SW mode
 *   - LEANALIGN_SCORE_AFFINE        : Parameterized `(match_score, mismatch_penalty, gap_open, gap_extend)`
 *   - LEANALIGN_SCORE_BLOSUM62      : Certified NCBI 24x24 `BLOSUM62` + `(gap_open, gap_extend)`
 *   - LEANALIGN_SCORE_CUSTOM_MATRIX : User 256x256 `int32_t` matrix (`custom_matrix`) + `(gap_open, gap_extend)`
 */
typedef enum leanalign_score_model {
    LEANALIGN_SCORE_DEFAULT       = 0,
    LEANALIGN_SCORE_AFFINE        = 1,
    LEANALIGN_SCORE_BLOSUM62      = 2,
    LEANALIGN_SCORE_CUSTOM_MATRIX = 3
} leanalign_score_model_t;

/**
 * Execution backend selector (`AUTO` adaptively chooses optimal verified engine):
 *   - LEANALIGN_BACKEND_AUTO  : Adaptive dispatcher (Ukkonen Myers / Hirschberg for unit-cost NW,
 *                               WFA / BiWFA for positive-match affine NW, Gotoh SIMD for SW/matrices)
 *   - LEANALIGN_BACKEND_MYERS : Explicit 64-bit / Banded Myers + Hirschberg unit-cost engine
 *   - LEANALIGN_BACKEND_GOTOH : Explicit Gotoh SIMD / DP affine engine
 *   - LEANALIGN_BACKEND_WFA   : Explicit Exact Gap-Affine WFA / Linear-Space BiWFA engine
 */
typedef enum leanalign_backend {
    LEANALIGN_BACKEND_AUTO  = 0,
    LEANALIGN_BACKEND_MYERS = 1,
    LEANALIGN_BACKEND_GOTOH = 2,
    LEANALIGN_BACKEND_WFA   = 3
} leanalign_backend_t;

/**
 * Affine gap scoring parameters aligned with ksw2 / minimap2 / WFA2-lib:
 *   g(0) = 0
 *   g(k) = gap_open + gap_extend * k   (for k >= 1)
 */
typedef struct leanalign_affine_scoring {
    int32_t  match_score;
    uint32_t mismatch_penalty;
    uint32_t gap_open;
    uint32_t gap_extend;
} leanalign_affine_scoring_t;

/**
 * Versioned, size-checked alignment options struct for forward-compatible ABI evolution.
 * Always initialize via `leanalign_default_options()` or `leanalign_options_init(&opts)`.
 */
typedef struct leanalign_options {
    /** Must equal `sizeof(leanalign_options_t)`. */
    size_t                     struct_size;
    /** Must equal `LEANALIGN_OPTIONS_ABI_VERSION`. */
    uint32_t                   abi_version;
    leanalign_mode_t           mode;
    leanalign_task_t           task;
    leanalign_cigar_mode_t     cigar_format;
    /** Maximum edit distance threshold (-1 disables banding, matching Edlib's k = -1). */
    int64_t                    k;
    /** Affine gap scoring configuration (`match_score`, `mismatch_penalty`, `gap_open`, `gap_extend`). */
    leanalign_affine_scoring_t scoring;
    /** Scoring model selector (`DEFAULT`, `AFFINE`, `BLOSUM62`, or `CUSTOM_MATRIX`). */
    leanalign_score_model_t    score_model;
    /** Whether local alignment (`SW`) wraps unaligned query flanks in SAM `'S'` soft-clip runs (default 1). */
    int                        soft_clip;
    /** Optional pointer to flat 256x256 (`65536`-entry) `int32_t` table when `LEANALIGN_SCORE_CUSTOM_MATRIX`. */
    const int32_t*             custom_matrix;
    /** Execution backend selector (`AUTO`, `MYERS`, `GOTOH`, or `WFA`; default `AUTO`). */
    leanalign_backend_t        backend;
} leanalign_options_t;

/**
 * Pairwise alignment output with heap-allocated CIGAR and Edlib-style half-open `[start, end)`
 * target location arrays (`num_locations` entries when `task >= LEANALIGN_TASK_LOC`).
 * When `options->k >= 0` and optimal edit distance strictly exceeds `k`, `leanalign_align` returns
 * `LEANALIGN_OK` with `exceeded_threshold = 1`, `distance = UINT64_MAX`, `score = -1`, `cigar = NULL`.
 */
typedef struct leanalign_result {
    int64_t  score;
    uint64_t distance;
    size_t   query_start;
    size_t   query_end;
    size_t   target_start;
    size_t   target_end;
    char*    cigar;
    size_t   cigar_len;
    size_t*  start_locations;
    size_t*  end_locations;
    size_t   num_locations;
    int      exceeded_threshold;
} leanalign_result_t;

/** Opaque 64-byte aligned zero-allocation bump-pointer arena workspace. */
typedef struct leanalign_workspace leanalign_workspace_t;

/** Explicitly initialize the LeanAlign runtime (idempotent and thread-safe; called automatically on first use). */
LEANALIGN_API leanalign_status_t leanalign_init(void);

/** Return static NUL-terminated library version string (do not free). */
LEANALIGN_API const char* leanalign_version(void);

/** Return active SIMD instruction set name ("avx512bw", "avx2", "neon", or "scalar"). */
LEANALIGN_API const char* leanalign_simd_isa(void);

/** Override SIMD dispatch mode for testing (0=auto, 1=scalar, 2=avx2, 3=avx512bw, 4=neon). */
LEANALIGN_API leanalign_status_t leanalign_debug_set_simd_isa(int isa_mode);

/** Return static human-readable description for a status code (do not free). */
LEANALIGN_API const char* leanalign_status_str(leanalign_status_t status);

/** Return default `leanalign_options_t` (NW global mode, DISTANCE task, EXTENDED CIGAR, DEFAULT score model, k = -1). */
LEANALIGN_API leanalign_options_t leanalign_default_options(void);

/** Populate `*opts` with default options and valid `struct_size` / `abi_version` fields. */
LEANALIGN_API leanalign_status_t leanalign_options_init(leanalign_options_t* opts);

/** Return default DNA affine scoring configuration (match=2, mismatch=4, open=4, extend=2). */
LEANALIGN_API leanalign_affine_scoring_t leanalign_default_dna_scoring(void);

/** Return default protein BLOSUM62 gap configuration (open=10, extend=1). */
LEANALIGN_API leanalign_affine_scoring_t leanalign_default_protein_scoring(void);

/**
 * Populate a 256x256 (`65536`-entry) byte-indexed substitution matrix from an alphabet of length
 * `alphabet_len` and an `alphabet_len * alphabet_len` row-major table `sub_matrix`.
 */
LEANALIGN_API leanalign_status_t leanalign_build_custom_matrix(
    const uint8_t* alphabet, size_t alphabet_len,
    const int32_t* sub_matrix,
    int32_t default_score,
    int case_insensitive,
    int32_t out_matrix_256x256[LEANALIGN_CUSTOM_MATRIX_SIZE]);

/** Create, reset, or free a 64-byte aligned execution workspace (`0` selects default 256 KiB slab). */
LEANALIGN_API leanalign_workspace_t* leanalign_workspace_create(size_t initial_capacity);
LEANALIGN_API void leanalign_workspace_free(leanalign_workspace_t* ws);
LEANALIGN_API void leanalign_workspace_destroy(leanalign_workspace_t* ws);
LEANALIGN_API void leanalign_workspace_reset(leanalign_workspace_t* ws);
LEANALIGN_API size_t leanalign_workspace_peak_bytes(const leanalign_workspace_t* ws);
LEANALIGN_API uint64_t leanalign_workspace_realloc_count(const leanalign_workspace_t* ws);

/** Release heap buffers owned by `res` and zero all fields (NULL-safe, idempotent). */
LEANALIGN_API void leanalign_result_free(leanalign_result_t* res);

/** Free a heap-allocated C buffer returned by LeanAlign helper functions (NULL-safe). */
LEANALIGN_API void leanalign_string_free(char* str);

/**
 * Compute formally verified Levenshtein edit distance over explicit-length byte slices `(ptr, len)`.
 * Powered by multi-block 64-bit Myers + SIMD LCP skip.
 */
LEANALIGN_API leanalign_status_t leanalign_edit_distance(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    uint64_t* out_distance);

/**
 * Unified Edlib/Parasail-style pairwise sequence alignment using an explicit `leanalign_workspace_t`
 * (or pass `ws == NULL` to use the thread-local default workspace).
 * Returns `LEANALIGN_ERR_WORKSPACE_IN_USE` if `ws` is concurrently borrowed on another thread.
 */
LEANALIGN_API leanalign_status_t leanalign_align_ws(
    leanalign_workspace_t* ws,
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    const leanalign_options_t* options,
    leanalign_result_t* out_result);

/**
 * Stateless convenience pairwise alignment entrypoint (automatically borrows thread-local workspace).
 */
LEANALIGN_API leanalign_status_t leanalign_align(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    const leanalign_options_t* options,
    leanalign_result_t* out_result);

/**
 * Multi-threaded batch pairwise sequence alignment over `count` `(query, target)` pairs.
 * Pass `num_threads == 0` to automatically use hardware CPU concurrency.
 * Each worker thread initializes its own `leanalign_workspace_t` once and processes chunks
 * with zero cross-thread lock contention.
 * Caller must release each `out_results[i]` via `leanalign_result_free(&out_results[i])` when `LEANALIGN_OK`.
 */
LEANALIGN_API leanalign_status_t leanalign_align_batch(
    size_t count,
    const uint8_t* const* queries, const size_t* query_lens,
    const uint8_t* const* targets, const size_t* target_lens,
    const leanalign_options_t* options,
    size_t num_threads,
    leanalign_result_t* out_results);

/**
 * Compute exact Hamming mismatch distance between equal-length `(ptr, len)` byte slices.
 */
LEANALIGN_API leanalign_status_t leanalign_hamming_distance(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    uint64_t* out_distance);

/**
 * Compute gap-free Hamming alignment over equal-length `(ptr, len)` byte slices.
 */
LEANALIGN_API leanalign_status_t leanalign_hamming_align(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    leanalign_cigar_mode_t cigar_mode,
    int compute_cigar,
    leanalign_result_t* out_result);

/**
 * Convert an Extended CIGAR byte slice `(ext_cigar, ext_cigar_len)` ('=', 'X', 'I', 'D', 'S')
 * into a canonical Classic 'M'-merged CIGAR string ('M', 'I', 'D', 'S').
 */
LEANALIGN_API leanalign_status_t leanalign_cigar_to_classic(
    const char* ext_cigar, size_t ext_cigar_len,
    char** out_classic_cigar, size_t* out_classic_len);

/**
 * Gate 2 diagnostic entrypoint comparing all 12 `@[extern]` C SIMD primitives directly against
 * their `@[noinline]` pure Lean `*_pureSpec` shadows (`*out_mismatch_mask == 0` iff all 12 match).
 */
LEANALIGN_API leanalign_status_t leanalign_debug_simd_equiv_check(
    const uint8_t* q, size_t q_len,
    const uint8_t* t, size_t t_len,
    const uint8_t* sub_spec, size_t sub_spec_len,
    uint64_t q_off, uint64_t t_off, uint64_t t_slice_len,
    uint32_t gap_open, uint32_t gap_extend,
    uint8_t mode,
    uint64_t* out_mismatch_mask);

/**
 * Extended M4 Gate 2 diagnostic entrypoint with explicit parameter control over Primitives 8..12
 * (`lcsSkip`, `myersBandedScore`, `myersHirschbergSplit`, `wfaScoreSlice`, `wfaBiSplitSlice`).
 */
LEANALIGN_API leanalign_status_t leanalign_debug_simd_equiv_check_m4(
    const uint8_t* q, size_t q_len, uint64_t q_off, uint64_t q_slice_len,
    const uint8_t* t, size_t t_len, uint64_t t_off, uint64_t t_slice_len,
    uint64_t max_dist,
    uint32_t tx, uint32_t to, uint32_t te, uint32_t max_steps,
    uint8_t st_in, uint8_t tc,
    uint64_t* out_mismatch_mask);

#ifdef __cplusplus
}
#endif

#endif /* LEANALIGN_H */
