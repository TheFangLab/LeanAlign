#ifndef LEANALIGN_WORKSPACE_INTERNAL_H
#define LEANALIGN_WORKSPACE_INTERNAL_H

#include "leanalign.h"

#include <stdatomic.h>
#include <stddef.h>
#include <stdint.h>

/*
 * Internal 64-byte aligned bump-pointer arena structure backing `leanalign_workspace_t`.
 * Supports AVX-512 (64B), AVX2 (32B), ARM NEON (16B), and cache-line alignment.
 *
 * Sub-slabs:
 *   1. `base` (`capacity` bytes, 64B-aligned): O(1) bump-pointer arena for padded sequences
 *      (with 64-byte distinct `0x00` vs `0xFF` tail sentinels), striped SIMD query profiles,
 *      64B-guarded DP rows/wavefronts, and bit-packed traceback buffers.
 *   2. `peq_table` (`peq_cap_words` uint64_t words, 64B-aligned): persistent zero-invariant
 *      `Peq[256 * nBlk]` lookup slab so Myers setup/teardown touches only `O(query_len)` words
 *      without zeroing `256 * nBlk * 8` bytes per call.
 */
struct leanalign_workspace {
    uint8_t*    base;
    size_t      capacity;
    size_t      cursor;
    size_t      peak_bytes;
    uint64_t    realloc_count;
    uint64_t*   peq_table;
    size_t      peq_cap_words;
    atomic_int  active_borrow;
};

/* Default initial arena capacity (256 KiB, 64-byte aligned). */
#define LEANALIGN_WS_DEFAULT_CAPACITY (256u * 1024u)

/* Default initial Peq capacity (256 * 4 = 1024 uint64_t words = 8 KiB, covers up to 256bp). */
#define LEANALIGN_WS_DEFAULT_PEQ_WORDS (256u * 4u)

/* Distinct 64-byte tail sentinels eliminating bounds branches in SIMD LCP scans. */
#define LEANALIGN_SENTINEL_QUERY  ((uint8_t)0x00u)
#define LEANALIGN_SENTINEL_TARGET ((uint8_t)0xFFu)

static inline size_t leanalign_align64(size_t n) {
    return (n + 63u) & ~(size_t)63u;
}

/* Reset bump cursor in O(1) without freeing backing slab. */
static inline void leanalign_ws_reset(leanalign_workspace_t* ws) {
    if (ws != NULL) {
        ws->cursor = 0;
    }
}

/* Atomically acquire exclusive borrow of `ws` (returns 1 on success, 0 if already in use). */
static inline int leanalign_ws_try_borrow(leanalign_workspace_t* ws) {
    int expected = 0;
    return atomic_compare_exchange_strong_explicit(
        &ws->active_borrow, &expected, 1, memory_order_acquire, memory_order_relaxed);
}

/* Reset cursor and release exclusive borrow of `ws`. */
static inline void leanalign_ws_release(leanalign_workspace_t* ws) {
    ws->cursor = 0;
    atomic_store_explicit(&ws->active_borrow, 0, memory_order_release);
}

/* Reserve `total_needed` bytes upfront (when cursor == 0) so bump allocations never invalidate pointers. */
int leanalign_ws_ensure_capacity(leanalign_workspace_t* ws, size_t total_needed);

/* Return a 64-byte aligned zero-invariant `Peq` slab of at least `needed_words` uint64_t entries. */
uint64_t* leanalign_ws_get_peq_zeroed(leanalign_workspace_t* ws, size_t needed_words);

/* Bump-allocate `nbytes` aligned to a 64-byte boundary within a pre-reserved arena. */
void* leanalign_ws_alloc64(leanalign_workspace_t* ws, size_t nbytes);

/* Bump-allocate a DP buffer flanked by 64-byte leading and 64-byte trailing guard cells. */
void* leanalign_ws_alloc_guarded(leanalign_workspace_t* ws, size_t payload_bytes, uint8_t guard_fill);

/* Stage `query` and `target` with 64-byte mutually distinct tail sentinels (`0x00` vs `0xFF`). */
int leanalign_ws_stage_padded_seqs(
    leanalign_workspace_t* ws,
    const uint8_t* q, size_t q_len,
    const uint8_t* t, size_t t_len,
    uint8_t** out_q_pad,
    uint8_t** out_t_pad);

/* Obtain or lazily initialize the calling thread's TLS default workspace. */
leanalign_workspace_t* leanalign_tls_workspace_get(void);

/* Destroy the calling thread's TLS default workspace (called by pthread_key destructor / atexit). */
void leanalign_tls_workspace_cleanup(void);

/* Scope-bind an explicit `leanalign_workspace_t*` on the current thread during `leanalign_align_ws`. */
void leanalign_tls_set_borrowed_ws(leanalign_workspace_t* ws);
leanalign_workspace_t* leanalign_tls_active_ws(void);

#endif /* LEANALIGN_WORKSPACE_INTERNAL_H */
