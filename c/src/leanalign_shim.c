#define _XOPEN_SOURCE 700
#include "leanalign.h"
#include "leanalign_workspace.h"

#include <lean/lean.h>
#include <pthread.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

/* Lean runtime lifecycle symbols exported by libleanrt_pic.a / libleanrt.a. */
extern void lean_initialize_runtime_module(void);
extern void lean_initialize_thread(void);
extern void lean_finalize_thread(void);

/* Generated LeanAlign FFI module initializer and @[export] entrypoints.
 * Calling convention: all lean_object* arguments and return values are OWNED (+1 refcount). */
extern lean_object* initialize_leanalign_LeanAlign_FFI_Exports(uint8_t builtin);
extern lean_object* leanalign_core_version(lean_object* unit);
extern uint64_t leanalign_core_levenshtein_distance(lean_object* q, lean_object* t);
extern lean_object* leanalign_core_align(
    lean_object* q, lean_object* t, uint8_t mode, uint8_t task, uint8_t cigar_format);
extern lean_object* leanalign_core_align_ex(
    lean_object* q, lean_object* t, uint8_t mode, uint8_t task, uint8_t cigar_format,
    uint64_t max_distance, uint8_t backend);
extern lean_object* leanalign_core_gotoh_align(
    lean_object* q,
    lean_object* t,
    uint8_t mode,
    uint8_t task,
    uint8_t cigar_format,
    uint8_t score_model,
    uint8_t soft_clip,
    uint64_t match_score,
    uint64_t mismatch_penalty,
    uint64_t gap_open,
    uint64_t gap_extend,
    lean_object* custom_matrix_bytes);
extern lean_object* leanalign_core_gotoh_align_ex(
    lean_object* q,
    lean_object* t,
    uint8_t mode,
    uint8_t task,
    uint8_t cigar_format,
    uint8_t score_model,
    uint8_t soft_clip,
    uint64_t match_score,
    uint64_t mismatch_penalty,
    uint64_t gap_open,
    uint64_t gap_extend,
    lean_object* custom_matrix_bytes,
    uint8_t backend);
extern uint64_t leanalign_core_hamming_distance(lean_object* q, lean_object* t);
extern lean_object* leanalign_core_hamming_align(
    lean_object* q, lean_object* t, uint8_t cigar_mode, uint8_t compute_cigar);
extern lean_object* leanalign_core_cigar_to_classic(lean_object* ext_cigar);
extern uint64_t leanalign_core_simd_equiv_check(
    lean_object* q,
    lean_object* t,
    lean_object* sub_spec,
    uint64_t q_off,
    uint64_t t_off,
    uint64_t t_len,
    uint32_t gap_open,
    uint32_t gap_extend,
    uint8_t mode);
extern uint64_t leanalign_core_simd_equiv_check_m4(
    lean_object* q, uint64_t q_off, uint64_t q_len,
    lean_object* t, uint64_t t_off, uint64_t t_len,
    uint64_t max_dist,
    uint32_t tx, uint32_t to, uint32_t te, uint32_t max_steps,
    uint8_t st_in, uint8_t tc);

static pthread_once_t g_init_once = PTHREAD_ONCE_INIT;
static pthread_key_t g_thread_key;
static leanalign_status_t g_init_status = LEANALIGN_OK;
static char g_version_buf[64] = "0.5.0-m4";

static _Thread_local int t_thread_initialized = 0;

/* Automatic per-thread destructor invoked by pthreads when any attached worker exits. */
static void leanalign_on_thread_exit(void* value) {
    leanalign_tls_workspace_cleanup();
    if (value != NULL && t_thread_initialized != 0) {
        t_thread_initialized = 0;
        lean_finalize_thread();
    }
}

static void leanalign_main_thread_atexit(void) {
    leanalign_tls_workspace_cleanup();
}

static void leanalign_do_global_init(void) {
    if (pthread_key_create(&g_thread_key, leanalign_on_thread_exit) != 0) {
        g_init_status = LEANALIGN_ERR_RUNTIME_INIT;
        return;
    }

    /* Preserve any pre-existing host alternate signal stack (e.g., Python faulthandler,
     * Rust/JVM runtime, or AddressSanitizer) across lean_initialize_runtime_module(). */
    stack_t prev_sigstack;
    int restore_sigstack = (sigaltstack(NULL, &prev_sigstack) == 0 &&
                            (prev_sigstack.ss_flags & SS_DISABLE) == 0);

    lean_initialize_runtime_module();

    if (restore_sigstack) {
        (void)sigaltstack(&prev_sigstack, NULL);
    }

    lean_initialize_thread();

    lean_object* res = initialize_leanalign_LeanAlign_FFI_Exports(1);
    if (lean_io_result_is_error(res)) {
        lean_dec(res);
        g_init_status = LEANALIGN_ERR_RUNTIME_INIT;
        return;
    }
    lean_dec(res);
    lean_io_mark_end_initialization();

    lean_object* ver_obj = leanalign_core_version(lean_box(0));
    const char* ver_cstr = lean_string_cstr(ver_obj);
    size_t ver_bytes = lean_string_size(ver_obj);
    if (ver_bytes > 0 && ver_bytes <= sizeof(g_version_buf)) {
        memcpy(g_version_buf, ver_cstr, ver_bytes);
    }
    lean_dec(ver_obj);

    t_thread_initialized = 1;
    (void)pthread_setspecific(g_thread_key, (void*)(uintptr_t)1);
    (void)atexit(leanalign_main_thread_atexit);
}

static inline leanalign_status_t leanalign_ensure_ready(void) {
    if (LEAN_LIKELY(t_thread_initialized != 0)) {
        return g_init_status;
    }

    pthread_once(&g_init_once, leanalign_do_global_init);
    if (LEAN_UNLIKELY(g_init_status != LEANALIGN_OK)) {
        return g_init_status;
    }

    if (t_thread_initialized == 0) {
        lean_initialize_thread();
        t_thread_initialized = 1;
        (void)pthread_setspecific(g_thread_key, (void*)(uintptr_t)1);
    }

    return LEANALIGN_OK;
}

/* Check overflow precondition `q_len + t_len < 2^32` without size_t wraparound. */
static inline int combined_len_within_u32(size_t q_len, size_t t_len) {
    if (q_len > LEANALIGN_MAX_COMBINED_LEN || t_len > LEANALIGN_MAX_COMBINED_LEN) {
        return 0;
    }
    return ((uint64_t)q_len + (uint64_t)t_len) <= LEANALIGN_MAX_COMBINED_LEN;
}

/* Allocate a fresh owned (+1 RC) Lean ByteArray copying `len` bytes from `data`. */
static inline lean_object* mk_lean_byte_array(const uint8_t* data, size_t len) {
    lean_object* arr = lean_alloc_sarray(1, len, len);
    if (len > 0) {
        memcpy(lean_sarray_cptr(arr), data, len);
    }
    return arr;
}

/* Serialize 65536 int32_t entries into a 262144-byte little-endian owned Lean ByteArray. */
static lean_object* mk_custom_matrix_byte_array(const int32_t* mat) {
    const size_t total_bytes = (size_t)LEANALIGN_CUSTOM_MATRIX_SIZE * 4u;
    lean_object* arr = lean_alloc_sarray(1, total_bytes, total_bytes);
    uint8_t* dst = lean_sarray_cptr(arr);
    for (size_t i = 0; i < (size_t)LEANALIGN_CUSTOM_MATRIX_SIZE; ++i) {
        uint32_t u = (uint32_t)mat[i];
        dst[4u * i + 0u] = (uint8_t)(u & 0xFFu);
        dst[4u * i + 1u] = (uint8_t)((u >> 8) & 0xFFu);
        dst[4u * i + 2u] = (uint8_t)((u >> 16) & 0xFFu);
        dst[4u * i + 3u] = (uint8_t)((u >> 24) & 0xFFu);
    }
    return arr;
}

static inline uint64_t decode_u64_le(const uint8_t* p) {
    uint64_t lo = (uint64_t)p[0] |
                  ((uint64_t)p[1] << 8) |
                  ((uint64_t)p[2] << 16) |
                  ((uint64_t)p[3] << 24);
    uint64_t hi = (uint64_t)p[4] |
                  ((uint64_t)p[5] << 8) |
                  ((uint64_t)p[6] << 16) |
                  ((uint64_t)p[7] << 24);
    return lo | (hi << 32);
}

static leanalign_status_t unpack_raw_align_result(
    lean_object* raw, int alloc_empty_cigar, leanalign_result_t* out_result) {
    const unsigned base = (unsigned)(2u * sizeof(void*));
    uint64_t status = lean_ctor_get_uint64(raw, base + 0u);
    if (status == 9u) {
        lean_dec(raw);
        memset(out_result, 0, sizeof(*out_result));
        out_result->score              = -1;
        out_result->distance           = UINT64_MAX;
        out_result->exceeded_threshold = 1;
        return LEANALIGN_OK;
    }
    if (status != 0) {
        lean_dec(raw);
        switch (status) {
            case 1:  return LEANALIGN_ERR_LENGTH_MISMATCH;
            case 5:  return LEANALIGN_ERR_UNSUPPORTED_MODE;
            case 6:  return LEANALIGN_ERR_SEQUENCE_TOO_LONG;
            default: return LEANALIGN_ERR_INVALID_ARGUMENT;
        }
    }

    int64_t  score    = (int64_t)lean_ctor_get_uint64(raw, base + 8u);
    uint64_t distance = lean_ctor_get_uint64(raw, base + 16u);
    uint64_t q_start  = lean_ctor_get_uint64(raw, base + 24u);
    uint64_t q_end    = lean_ctor_get_uint64(raw, base + 32u);
    uint64_t t_start  = lean_ctor_get_uint64(raw, base + 40u);
    uint64_t t_end    = lean_ctor_get_uint64(raw, base + 48u);

    lean_object* cigar_obj = lean_ctor_get(raw, 0);
    size_t str_bytes = lean_string_size(cigar_obj); /* includes trailing '\0' */
    size_t str_len   = (str_bytes > 0) ? (str_bytes - 1u) : 0u;

    char* cigar_copy = NULL;
    if (str_len > 0 || alloc_empty_cigar) {
        cigar_copy = (char*)malloc(str_len + 1u);
        if (cigar_copy == NULL) {
            lean_dec(raw);
            return LEANALIGN_ERR_OUT_OF_MEMORY;
        }
        if (str_len > 0) {
            memcpy(cigar_copy, lean_string_cstr(cigar_obj), str_len);
        }
        cigar_copy[str_len] = '\0';
    }

    lean_object* locs_obj = lean_ctor_get(raw, 1);
    size_t locs_bytes = lean_sarray_size(locs_obj);
    size_t num_locs   = locs_bytes / 16u;
    size_t* start_locs = NULL;
    size_t* end_locs   = NULL;
    if (num_locs > 0) {
        start_locs = (size_t*)malloc(num_locs * sizeof(size_t));
        end_locs   = (size_t*)malloc(num_locs * sizeof(size_t));
        if (start_locs == NULL || end_locs == NULL) {
            free(cigar_copy);
            free(start_locs);
            free(end_locs);
            lean_dec(raw);
            return LEANALIGN_ERR_OUT_OF_MEMORY;
        }
        const uint8_t* lp = lean_sarray_cptr(locs_obj);
        for (size_t i = 0; i < num_locs; ++i) {
            start_locs[i] = (size_t)decode_u64_le(lp + 16u * i);
            end_locs[i]   = (size_t)decode_u64_le(lp + 16u * i + 8u);
        }
    }

    lean_dec(raw);

    out_result->score           = score;
    out_result->distance        = distance;
    out_result->query_start     = (size_t)q_start;
    out_result->query_end       = (size_t)q_end;
    out_result->target_start    = (size_t)t_start;
    out_result->target_end      = (size_t)t_end;
    out_result->cigar           = cigar_copy;
    out_result->cigar_len       = str_len;
    out_result->start_locations    = start_locs;
    out_result->end_locations      = end_locs;
    out_result->num_locations      = num_locs;
    out_result->exceeded_threshold = 0;
    return LEANALIGN_OK;
}

LEANALIGN_API leanalign_status_t leanalign_init(void) {
    return leanalign_ensure_ready();
}

LEANALIGN_API const char* leanalign_version(void) {
    if (leanalign_ensure_ready() != LEANALIGN_OK) {
        return "0.0.0-init-error";
    }
    return g_version_buf;
}

LEANALIGN_API const char* leanalign_status_str(leanalign_status_t status) {
    switch (status) {
        case LEANALIGN_OK:                    return "Success";
        case LEANALIGN_ERR_LENGTH_MISMATCH:   return "Sequence lengths do not match";
        case LEANALIGN_ERR_INVALID_ARGUMENT:  return "Invalid argument";
        case LEANALIGN_ERR_OUT_OF_MEMORY:     return "Out of memory";
        case LEANALIGN_ERR_RUNTIME_INIT:      return "Failed to initialize LeanAlign runtime";
        case LEANALIGN_ERR_UNSUPPORTED_MODE:  return "Unsupported alignment mode or k-band threshold";
        case LEANALIGN_ERR_SEQUENCE_TOO_LONG: return "Sequence length or score bound exceeds safe Int32/UInt32 limit";
        case LEANALIGN_ERR_ABI_MISMATCH:      return "leanalign_options_t ABI version or struct_size mismatch";
        case LEANALIGN_ERR_WORKSPACE_IN_USE:  return "leanalign_workspace_t is concurrently borrowed by another call";
        default:                              return "Unknown LeanAlign status code";
    }
}

LEANALIGN_API leanalign_affine_scoring_t leanalign_default_dna_scoring(void) {
    leanalign_affine_scoring_t cfg;
    cfg.match_score      = 2;
    cfg.mismatch_penalty = 4;
    cfg.gap_open         = 4;
    cfg.gap_extend       = 2;
    return cfg;
}

LEANALIGN_API leanalign_affine_scoring_t leanalign_default_protein_scoring(void) {
    leanalign_affine_scoring_t cfg;
    cfg.match_score      = 0;
    cfg.mismatch_penalty = 0;
    cfg.gap_open         = 10;
    cfg.gap_extend       = 1;
    return cfg;
}

LEANALIGN_API leanalign_options_t leanalign_default_options(void) {
    leanalign_options_t opts;
    opts.struct_size   = sizeof(leanalign_options_t);
    opts.abi_version   = LEANALIGN_OPTIONS_ABI_VERSION;
    opts.mode          = LEANALIGN_MODE_NW;
    opts.task          = LEANALIGN_TASK_DISTANCE;
    opts.cigar_format  = LEANALIGN_CIGAR_EXTENDED;
    opts.k             = -1;
    opts.scoring       = leanalign_default_dna_scoring();
    opts.score_model   = LEANALIGN_SCORE_DEFAULT;
    opts.soft_clip     = 1;
    opts.custom_matrix = NULL;
    opts.backend       = LEANALIGN_BACKEND_AUTO;
    return opts;
}

LEANALIGN_API leanalign_status_t leanalign_options_init(leanalign_options_t* opts) {
    if (opts == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    *opts = leanalign_default_options();
    return LEANALIGN_OK;
}

LEANALIGN_API leanalign_status_t leanalign_build_custom_matrix(
    const uint8_t* alphabet, size_t alphabet_len,
    const int32_t* sub_matrix,
    int32_t default_score,
    int case_insensitive,
    int32_t out_matrix_256x256[LEANALIGN_CUSTOM_MATRIX_SIZE]) {
    if (out_matrix_256x256 == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (alphabet_len > 256u) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (alphabet_len > 0 && (alphabet == NULL || sub_matrix == NULL)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }

    for (size_t idx = 0; idx < (size_t)LEANALIGN_CUSTOM_MATRIX_SIZE; ++idx) {
        out_matrix_256x256[idx] = default_score;
    }

    int map_idx[256];
    for (size_t b = 0; b < 256u; ++b) {
        map_idx[b] = -1;
    }
    for (size_t i = 0; i < alphabet_len; ++i) {
        uint8_t c = alphabet[i];
        map_idx[c] = (int)i;
        if (case_insensitive) {
            if (c >= (uint8_t)'A' && c <= (uint8_t)'Z') {
                uint8_t lower = (uint8_t)(c + 32u);
                if (map_idx[lower] < 0) {
                    map_idx[lower] = (int)i;
                }
            } else if (c >= (uint8_t)'a' && c <= (uint8_t)'z') {
                uint8_t upper = (uint8_t)(c - 32u);
                if (map_idx[upper] < 0) {
                    map_idx[upper] = (int)i;
                }
            }
        }
    }

    for (size_t a = 0; a < 256u; ++a) {
        int ia = map_idx[a];
        if (ia < 0) {
            continue;
        }
        for (size_t b = 0; b < 256u; ++b) {
            int ib = map_idx[b];
            if (ib >= 0) {
                out_matrix_256x256[a * 256u + b] =
                    sub_matrix[(size_t)ia * alphabet_len + (size_t)ib];
            }
        }
    }

    return LEANALIGN_OK;
}

LEANALIGN_API void leanalign_result_free(leanalign_result_t* res) {
    if (res != NULL) {
        free(res->cigar);
        free(res->start_locations);
        free(res->end_locations);
        memset(res, 0, sizeof(*res));
    }
}

LEANALIGN_API void leanalign_string_free(char* str) {
    free(str);
}

static leanalign_status_t validate_and_resolve_options(
    const leanalign_options_t* options, leanalign_options_t* out_effective) {
    if (options == NULL) {
        *out_effective = leanalign_default_options();
    } else {
        if (options->abi_version != LEANALIGN_OPTIONS_ABI_VERSION ||
            options->struct_size != sizeof(leanalign_options_t)) {
            return LEANALIGN_ERR_ABI_MISMATCH;
        }
        *out_effective = *options;
    }

    if (out_effective->mode != LEANALIGN_MODE_NW &&
        out_effective->mode != LEANALIGN_MODE_SHW &&
        out_effective->mode != LEANALIGN_MODE_HW &&
        out_effective->mode != LEANALIGN_MODE_SW) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (out_effective->task != LEANALIGN_TASK_DISTANCE &&
        out_effective->task != LEANALIGN_TASK_LOC &&
        out_effective->task != LEANALIGN_TASK_PATH) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (out_effective->cigar_format != LEANALIGN_CIGAR_EXTENDED &&
        out_effective->cigar_format != LEANALIGN_CIGAR_CLASSIC) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (out_effective->score_model != LEANALIGN_SCORE_DEFAULT &&
        out_effective->score_model != LEANALIGN_SCORE_AFFINE &&
        out_effective->score_model != LEANALIGN_SCORE_BLOSUM62 &&
        out_effective->score_model != LEANALIGN_SCORE_CUSTOM_MATRIX) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (out_effective->backend != LEANALIGN_BACKEND_AUTO &&
        out_effective->backend != LEANALIGN_BACKEND_MYERS &&
        out_effective->backend != LEANALIGN_BACKEND_GOTOH &&
        out_effective->backend != LEANALIGN_BACKEND_WFA) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    /* When explicit GOTOH or WFA backend is requested with SCORE_DEFAULT on NW/SW,
     * promote score_model to SCORE_AFFINE using opts->scoring. */
    if (out_effective->score_model == LEANALIGN_SCORE_DEFAULT &&
        (out_effective->backend == LEANALIGN_BACKEND_GOTOH ||
         out_effective->backend == LEANALIGN_BACKEND_WFA) &&
        (out_effective->mode == LEANALIGN_MODE_NW ||
         out_effective->mode == LEANALIGN_MODE_SW)) {
        out_effective->score_model = LEANALIGN_SCORE_AFFINE;
    }
    /* Semi-global SHW/HW modes require unit-cost Myers (`SCORE_DEFAULT`). */
    if ((out_effective->mode == LEANALIGN_MODE_SHW ||
         out_effective->mode == LEANALIGN_MODE_HW) &&
        out_effective->score_model != LEANALIGN_SCORE_DEFAULT) {
        return LEANALIGN_ERR_UNSUPPORTED_MODE;
    }
    /* Validate explicit MYERS backend compatibility. */
    if (out_effective->backend == LEANALIGN_BACKEND_MYERS &&
        (out_effective->mode == LEANALIGN_MODE_SW ||
         out_effective->score_model != LEANALIGN_SCORE_DEFAULT)) {
        return LEANALIGN_ERR_UNSUPPORTED_MODE;
    }
    /* Validate explicit WFA backend compatibility (`NW` + `AFFINE`, `match_score > 0`, `gap_extend > 0`). */
    if (out_effective->backend == LEANALIGN_BACKEND_WFA) {
        if (out_effective->mode != LEANALIGN_MODE_NW ||
            out_effective->score_model != LEANALIGN_SCORE_AFFINE ||
            out_effective->scoring.match_score <= 0 ||
            out_effective->scoring.gap_extend == 0u) {
            return LEANALIGN_ERR_UNSUPPORTED_MODE;
        }
    }
    /* k-threshold (`k >= 0`) applies to unit-cost edit distance modes (`NW`, `SHW`, `HW`). */
    if (out_effective->k >= 0 &&
        (out_effective->mode == LEANALIGN_MODE_SW ||
         out_effective->score_model != LEANALIGN_SCORE_DEFAULT ||
         out_effective->backend == LEANALIGN_BACKEND_GOTOH ||
         out_effective->backend == LEANALIGN_BACKEND_WFA)) {
        return LEANALIGN_ERR_UNSUPPORTED_MODE;
    }
    if (out_effective->score_model == LEANALIGN_SCORE_CUSTOM_MATRIX &&
        out_effective->custom_matrix == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    return LEANALIGN_OK;
}

/* Internal single-pair execution assuming Lean thread & TLS/scoped workspace are active. */
static leanalign_status_t execute_validated_align(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    const leanalign_options_t* effective_opts,
    lean_object* prebuilt_mat_obj, /* NULL or borrowed Lean ByteArray */
    leanalign_result_t* out_result) {
    if ((query_len > 0 && query == NULL) || (target_len > 0 && target == NULL)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (!combined_len_within_u32(query_len, target_len)) {
        return LEANALIGN_ERR_SEQUENCE_TOO_LONG;
    }

    lean_object* q_obj = mk_lean_byte_array(query, query_len);
    lean_object* t_obj = mk_lean_byte_array(target, target_len);
    int alloc_empty_cigar = (effective_opts->task == LEANALIGN_TASK_PATH);

    /* Edlib unit-cost Myers + Ukkonen banded + Hirschberg engine (`NW`, `SHW`, `HW`). */
    if ((effective_opts->mode == LEANALIGN_MODE_NW ||
         effective_opts->mode == LEANALIGN_MODE_SHW ||
         effective_opts->mode == LEANALIGN_MODE_HW) &&
        effective_opts->score_model == LEANALIGN_SCORE_DEFAULT) {
        lean_object* raw = leanalign_core_align_ex(
            q_obj, t_obj,
            (uint8_t)effective_opts->mode,
            (uint8_t)effective_opts->task,
            (uint8_t)effective_opts->cigar_format,
            (uint64_t)effective_opts->k,
            (uint8_t)effective_opts->backend);
        return unpack_raw_align_result(raw, alloc_empty_cigar, out_result);
    }

    /* Adaptive WFA / BiWFA / Gotoh affine-gap engine (`NW` or `SW`). */
    uint8_t core_score_model =
        (effective_opts->score_model == LEANALIGN_SCORE_DEFAULT)
            ? (uint8_t)LEANALIGN_SCORE_AFFINE
            : (uint8_t)effective_opts->score_model;

    lean_object* mat_obj = NULL;
    if (core_score_model == (uint8_t)LEANALIGN_SCORE_CUSTOM_MATRIX) {
        if (prebuilt_mat_obj != NULL) {
            lean_inc(prebuilt_mat_obj);
            mat_obj = prebuilt_mat_obj;
        } else {
            mat_obj = mk_custom_matrix_byte_array(effective_opts->custom_matrix);
        }
    } else {
        mat_obj = mk_lean_byte_array(NULL, 0);
    }

    lean_object* raw = leanalign_core_gotoh_align_ex(
        q_obj,
        t_obj,
        (uint8_t)effective_opts->mode,
        (uint8_t)effective_opts->task,
        (uint8_t)effective_opts->cigar_format,
        core_score_model,
        effective_opts->soft_clip ? 1u : 0u,
        (uint64_t)(int64_t)effective_opts->scoring.match_score,
        (uint64_t)effective_opts->scoring.mismatch_penalty,
        (uint64_t)effective_opts->scoring.gap_open,
        (uint64_t)effective_opts->scoring.gap_extend,
        mat_obj,
        (uint8_t)effective_opts->backend);

    return unpack_raw_align_result(raw, alloc_empty_cigar, out_result);
}

LEANALIGN_API leanalign_status_t leanalign_edit_distance(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    uint64_t* out_distance) {
    if (out_distance == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if ((query_len > 0 && query == NULL) || (target_len > 0 && target == NULL)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (!combined_len_within_u32(query_len, target_len)) {
        return LEANALIGN_ERR_SEQUENCE_TOO_LONG;
    }

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (LEAN_UNLIKELY(init_st != LEANALIGN_OK)) {
        return init_st;
    }

    lean_object* q_obj = mk_lean_byte_array(query, query_len);
    lean_object* t_obj = mk_lean_byte_array(target, target_len);

    int64_t raw_dist = (int64_t)leanalign_core_levenshtein_distance(q_obj, t_obj);
    if (raw_dist == -2) {
        return LEANALIGN_ERR_SEQUENCE_TOO_LONG;
    }
    if (raw_dist < 0) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }

    *out_distance = (uint64_t)raw_dist;
    return LEANALIGN_OK;
}

LEANALIGN_API leanalign_status_t leanalign_align_ws(
    leanalign_workspace_t* ws,
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    const leanalign_options_t* options,
    leanalign_result_t* out_result) {
    if (out_result == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    memset(out_result, 0, sizeof(*out_result));

    leanalign_options_t effective_opts;
    leanalign_status_t opt_st = validate_and_resolve_options(options, &effective_opts);
    if (opt_st != LEANALIGN_OK) {
        return opt_st;
    }
    if ((query_len > 0 && query == NULL) || (target_len > 0 && target == NULL)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (!combined_len_within_u32(query_len, target_len)) {
        return LEANALIGN_ERR_SEQUENCE_TOO_LONG;
    }

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (LEAN_UNLIKELY(init_st != LEANALIGN_OK)) {
        return init_st;
    }

    leanalign_workspace_t* target_ws = (ws != NULL) ? ws : leanalign_tls_workspace_get();
    if (target_ws == NULL) {
        return LEANALIGN_ERR_OUT_OF_MEMORY;
    }
    if (!leanalign_ws_try_borrow(target_ws)) {
        return LEANALIGN_ERR_WORKSPACE_IN_USE;
    }
    leanalign_ws_reset(target_ws);
    leanalign_tls_set_borrowed_ws(target_ws);

    leanalign_status_t st = execute_validated_align(
        query, query_len, target, target_len, &effective_opts, NULL, out_result);

    leanalign_tls_set_borrowed_ws(NULL);
    leanalign_ws_release(target_ws);
    return st;
}

LEANALIGN_API leanalign_status_t leanalign_align(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    const leanalign_options_t* options,
    leanalign_result_t* out_result) {
    return leanalign_align_ws(NULL, query, query_len, target, target_len, options, out_result);
}

/* =========================================================================
 * Multi-Threaded Zero-Contention Batch Engine (`leanalign_align_batch`)
 * ========================================================================= */

typedef struct {
    size_t                   count;
    size_t                   chunk_size;
    const uint8_t* const*    queries;
    const size_t*            query_lens;
    const uint8_t* const*    targets;
    const size_t*            target_lens;
    leanalign_options_t      opts;
    leanalign_result_t*      results;
    atomic_size_t            next_idx;
    atomic_int               first_error;
} batch_context_t;

static void* batch_worker_entry(void* arg) {
    batch_context_t* ctx = (batch_context_t*)arg;

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (init_st != LEANALIGN_OK) {
        int expected = (int)LEANALIGN_OK;
        atomic_compare_exchange_strong(&ctx->first_error, &expected, (int)init_st);
        return NULL;
    }

    leanalign_workspace_t* ws = leanalign_workspace_create(0);
    if (ws == NULL) {
        int expected = (int)LEANALIGN_OK;
        atomic_compare_exchange_strong(&ctx->first_error, &expected, (int)LEANALIGN_ERR_OUT_OF_MEMORY);
        return NULL;
    }
    (void)leanalign_ws_try_borrow(ws);
    leanalign_tls_set_borrowed_ws(ws);

    lean_object* worker_mat_obj = NULL;
    if (ctx->opts.score_model == LEANALIGN_SCORE_CUSTOM_MATRIX && ctx->opts.custom_matrix != NULL) {
        worker_mat_obj = mk_custom_matrix_byte_array(ctx->opts.custom_matrix);
    }

    const size_t n = ctx->count;
    const size_t chunk = ctx->chunk_size;
    for (;;) {
        if (atomic_load_explicit(&ctx->first_error, memory_order_relaxed) != (int)LEANALIGN_OK) {
            break;
        }
        size_t start = atomic_fetch_add_explicit(&ctx->next_idx, chunk, memory_order_relaxed);
        if (start >= n) {
            break;
        }
        size_t end = start + chunk;
        if (end > n) {
            end = n;
        }
        for (size_t i = start; i < end; ++i) {
            leanalign_ws_reset(ws);
            leanalign_status_t st = execute_validated_align(
                ctx->queries[i], ctx->query_lens[i],
                ctx->targets[i], ctx->target_lens[i],
                &ctx->opts, worker_mat_obj, &ctx->results[i]);
            if (st != LEANALIGN_OK) {
                int expected = (int)LEANALIGN_OK;
                atomic_compare_exchange_strong(&ctx->first_error, &expected, (int)st);
                break;
            }
        }
    }

    if (worker_mat_obj != NULL) {
        lean_dec(worker_mat_obj);
    }
    leanalign_tls_set_borrowed_ws(NULL);
    leanalign_ws_release(ws);
    leanalign_workspace_free(ws);
    return NULL;
}

static size_t resolve_worker_count(size_t requested, size_t item_count) {
    if (item_count == 0) {
        return 0;
    }
    size_t threads = requested;
    if (threads == 0) {
        long nprocs = sysconf(_SC_NPROCESSORS_ONLN);
        threads = (nprocs > 1) ? (size_t)nprocs : 1u;
    }
    if (threads > item_count) {
        threads = item_count;
    }
    return threads;
}

LEANALIGN_API leanalign_status_t leanalign_align_batch(
    size_t count,
    const uint8_t* const* queries, const size_t* query_lens,
    const uint8_t* const* targets, const size_t* target_lens,
    const leanalign_options_t* options,
    size_t num_threads,
    leanalign_result_t* out_results) {
    if (count == 0) {
        return LEANALIGN_OK;
    }
    if (queries == NULL || query_lens == NULL ||
        targets == NULL || target_lens == NULL || out_results == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    memset(out_results, 0, count * sizeof(leanalign_result_t));

    leanalign_options_t effective_opts;
    leanalign_status_t opt_st = validate_and_resolve_options(options, &effective_opts);
    if (opt_st != LEANALIGN_OK) {
        return opt_st;
    }

    /* Validate slice pointers and length bounds upfront before launching workers. */
    for (size_t i = 0; i < count; ++i) {
        if ((query_lens[i] > 0 && queries[i] == NULL) ||
            (target_lens[i] > 0 && targets[i] == NULL)) {
            return LEANALIGN_ERR_INVALID_ARGUMENT;
        }
        if (!combined_len_within_u32(query_lens[i], target_lens[i])) {
            return LEANALIGN_ERR_SEQUENCE_TOO_LONG;
        }
    }

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (LEAN_UNLIKELY(init_st != LEANALIGN_OK)) {
        return init_st;
    }

    size_t workers = resolve_worker_count(num_threads, count);
    if (workers <= 1u) {
        leanalign_workspace_t* ws = leanalign_tls_workspace_get();
        if (ws == NULL) {
            return LEANALIGN_ERR_OUT_OF_MEMORY;
        }
        if (!leanalign_ws_try_borrow(ws)) {
            return LEANALIGN_ERR_WORKSPACE_IN_USE;
        }
        leanalign_tls_set_borrowed_ws(ws);

        lean_object* shared_mat = NULL;
        if (effective_opts.score_model == LEANALIGN_SCORE_CUSTOM_MATRIX &&
            effective_opts.custom_matrix != NULL) {
            shared_mat = mk_custom_matrix_byte_array(effective_opts.custom_matrix);
        }

        leanalign_status_t st = LEANALIGN_OK;
        for (size_t i = 0; i < count; ++i) {
            leanalign_ws_reset(ws);
            st = execute_validated_align(
                queries[i], query_lens[i],
                targets[i], target_lens[i],
                &effective_opts, shared_mat, &out_results[i]);
            if (st != LEANALIGN_OK) {
                for (size_t k = 0; k <= i; ++k) {
                    leanalign_result_free(&out_results[k]);
                }
                break;
            }
        }

        if (shared_mat != NULL) {
            lean_dec(shared_mat);
        }
        leanalign_tls_set_borrowed_ws(NULL);
        leanalign_ws_release(ws);
        return st;
    }

    batch_context_t ctx;
    ctx.count       = count;
    ctx.chunk_size  = (count >= workers * 64u) ? 16u : 1u;
    ctx.queries     = queries;
    ctx.query_lens  = query_lens;
    ctx.targets     = targets;
    ctx.target_lens = target_lens;
    ctx.opts        = effective_opts;
    ctx.results     = out_results;
    atomic_init(&ctx.next_idx, 0u);
    atomic_init(&ctx.first_error, (int)LEANALIGN_OK);

    pthread_t* tids = (pthread_t*)calloc(workers - 1u, sizeof(pthread_t));
    if (tids == NULL) {
        return LEANALIGN_ERR_OUT_OF_MEMORY;
    }

    size_t spawned = 0;
    for (size_t w = 0; w < workers - 1u; ++w) {
        if (pthread_create(&tids[w], NULL, batch_worker_entry, &ctx) == 0) {
            ++spawned;
        } else {
            break;
        }
    }

    /* Participate on the calling thread as well so 100% of `workers` cores are utilized. */
    (void)batch_worker_entry(&ctx);

    for (size_t w = 0; w < spawned; ++w) {
        (void)pthread_join(tids[w], NULL);
    }
    free(tids);

    leanalign_status_t final_st =
        (leanalign_status_t)atomic_load_explicit(&ctx.first_error, memory_order_acquire);
    if (final_st != LEANALIGN_OK) {
        for (size_t i = 0; i < count; ++i) {
            leanalign_result_free(&out_results[i]);
        }
    }
    return final_st;
}

LEANALIGN_API leanalign_status_t leanalign_hamming_distance(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    uint64_t* out_distance) {
    if (out_distance == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if ((query_len > 0 && query == NULL) || (target_len > 0 && target == NULL)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (query_len != target_len) {
        return LEANALIGN_ERR_LENGTH_MISMATCH;
    }

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (LEAN_UNLIKELY(init_st != LEANALIGN_OK)) {
        return init_st;
    }

    lean_object* q_obj = mk_lean_byte_array(query, query_len);
    lean_object* t_obj = mk_lean_byte_array(target, target_len);

    int64_t raw_dist = (int64_t)leanalign_core_hamming_distance(q_obj, t_obj);
    if (raw_dist < 0) {
        return LEANALIGN_ERR_LENGTH_MISMATCH;
    }

    *out_distance = (uint64_t)raw_dist;
    return LEANALIGN_OK;
}

LEANALIGN_API leanalign_status_t leanalign_hamming_align(
    const uint8_t* query, size_t query_len,
    const uint8_t* target, size_t target_len,
    leanalign_cigar_mode_t cigar_mode,
    int compute_cigar,
    leanalign_result_t* out_result) {
    if (out_result == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    memset(out_result, 0, sizeof(*out_result));

    if ((query_len > 0 && query == NULL) || (target_len > 0 && target == NULL)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (cigar_mode != LEANALIGN_CIGAR_EXTENDED && cigar_mode != LEANALIGN_CIGAR_CLASSIC) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if (query_len != target_len) {
        return LEANALIGN_ERR_LENGTH_MISMATCH;
    }

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (LEAN_UNLIKELY(init_st != LEANALIGN_OK)) {
        return init_st;
    }

    lean_object* q_obj = mk_lean_byte_array(query, query_len);
    lean_object* t_obj = mk_lean_byte_array(target, target_len);

    lean_object* raw = leanalign_core_hamming_align(
        q_obj, t_obj, (uint8_t)cigar_mode, compute_cigar ? 1u : 0u);

    return unpack_raw_align_result(raw, compute_cigar ? 1 : 0, out_result);
}

LEANALIGN_API leanalign_status_t leanalign_cigar_to_classic(
    const char* ext_cigar, size_t ext_cigar_len,
    char** out_classic_cigar, size_t* out_classic_len) {
    if (out_classic_cigar == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    *out_classic_cigar = NULL;
    if (out_classic_len != NULL) {
        *out_classic_len = 0;
    }
    if (ext_cigar_len > 0 && ext_cigar == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (LEAN_UNLIKELY(init_st != LEANALIGN_OK)) {
        return init_st;
    }

    lean_object* in_bytes = mk_lean_byte_array((const uint8_t*)ext_cigar, ext_cigar_len);
    lean_object* opt_out = leanalign_core_cigar_to_classic(in_bytes);

    if (lean_is_scalar(opt_out)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }

    lean_object* out_str = lean_ctor_get(opt_out, 0);
    size_t out_bytes = lean_string_size(out_str);
    size_t out_len   = (out_bytes > 0) ? (out_bytes - 1u) : 0u;

    char* copy = (char*)malloc(out_len + 1u);
    if (copy == NULL) {
        lean_dec(opt_out);
        return LEANALIGN_ERR_OUT_OF_MEMORY;
    }
    if (out_len > 0) {
        memcpy(copy, lean_string_cstr(out_str), out_len);
    }
    copy[out_len] = '\0';

    lean_dec(opt_out);
    *out_classic_cigar = copy;
    if (out_classic_len != NULL) {
        *out_classic_len = out_len;
    }
    return LEANALIGN_OK;
}

LEANALIGN_API leanalign_status_t leanalign_debug_simd_equiv_check(
    const uint8_t* q, size_t q_len,
    const uint8_t* t, size_t t_len,
    const uint8_t* sub_spec, size_t sub_spec_len,
    uint64_t q_off, uint64_t t_off, uint64_t t_slice_len,
    uint32_t gap_open, uint32_t gap_extend,
    uint8_t mode,
    uint64_t* out_mismatch_mask) {
    if (out_mismatch_mask == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if ((q_len > 0 && q == NULL) || (t_len > 0 && t == NULL) ||
        (sub_spec_len > 0 && sub_spec == NULL)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (LEAN_UNLIKELY(init_st != LEANALIGN_OK)) {
        return init_st;
    }

    lean_object* q_obj = mk_lean_byte_array(q, q_len);
    lean_object* t_obj = mk_lean_byte_array(t, t_len);
    lean_object* s_obj = mk_lean_byte_array(sub_spec, sub_spec_len);

    *out_mismatch_mask = leanalign_core_simd_equiv_check(
        q_obj, t_obj, s_obj, q_off, t_off, t_slice_len, gap_open, gap_extend, mode);
    return LEANALIGN_OK;
}

LEANALIGN_API leanalign_status_t leanalign_debug_simd_equiv_check_m4(
    const uint8_t* q, size_t q_len, uint64_t q_off, uint64_t q_slice_len,
    const uint8_t* t, size_t t_len, uint64_t t_off, uint64_t t_slice_len,
    uint64_t max_dist,
    uint32_t tx, uint32_t to, uint32_t te, uint32_t max_steps,
    uint8_t st_in, uint8_t tc,
    uint64_t* out_mismatch_mask) {
    if (out_mismatch_mask == NULL) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }
    if ((q_len > 0 && q == NULL) || (t_len > 0 && t == NULL)) {
        return LEANALIGN_ERR_INVALID_ARGUMENT;
    }

    leanalign_status_t init_st = leanalign_ensure_ready();
    if (LEAN_UNLIKELY(init_st != LEANALIGN_OK)) {
        return init_st;
    }

    lean_object* q_obj = mk_lean_byte_array(q, q_len);
    lean_object* t_obj = mk_lean_byte_array(t, t_len);

    *out_mismatch_mask = leanalign_core_simd_equiv_check_m4(
        q_obj, q_off, q_slice_len, t_obj, t_off, t_slice_len,
        max_dist, tx, to, te, max_steps, st_in, tc);
    return LEANALIGN_OK;
}
