#define _POSIX_C_SOURCE 200809L
#include "leanalign_workspace.h"

#include <stdlib.h>
#include <string.h>

static _Thread_local leanalign_workspace_t* t_tls_default_ws = NULL;
static _Thread_local leanalign_workspace_t* t_tls_scoped_ws  = NULL;

static uint8_t* alloc_aligned64_slab(size_t cap) {
    size_t aligned_cap = leanalign_align64(cap > 0 ? cap : 64u);
    void* mem = NULL;
    if (posix_memalign(&mem, 64u, aligned_cap) != 0) {
        return NULL;
    }
    return (uint8_t*)mem;
}

static uint64_t* alloc_zeroed_peq_slab(size_t num_words) {
    size_t bytes = leanalign_align64(num_words * sizeof(uint64_t));
    uint8_t* raw = alloc_aligned64_slab(bytes);
    if (raw == NULL) {
        return NULL;
    }
    memset(raw, 0, bytes);
    return (uint64_t*)raw;
}

LEANALIGN_API leanalign_workspace_t* leanalign_workspace_create(size_t initial_capacity) {
    leanalign_workspace_t* ws = (leanalign_workspace_t*)calloc(1, sizeof(leanalign_workspace_t));
    if (ws == NULL) {
        return NULL;
    }
    size_t cap = (initial_capacity == 0)
        ? LEANALIGN_WS_DEFAULT_CAPACITY
        : leanalign_align64(initial_capacity);
    ws->base = alloc_aligned64_slab(cap);
    if (ws->base == NULL) {
        free(ws);
        return NULL;
    }
    ws->peq_table = alloc_zeroed_peq_slab(LEANALIGN_WS_DEFAULT_PEQ_WORDS);
    if (ws->peq_table == NULL) {
        free(ws->base);
        free(ws);
        return NULL;
    }
    ws->capacity = cap;
    ws->cursor = 0;
    ws->peak_bytes = 0;
    ws->realloc_count = 0;
    ws->peq_cap_words = LEANALIGN_WS_DEFAULT_PEQ_WORDS;
    atomic_init(&ws->active_borrow, 0);
    return ws;
}

LEANALIGN_API void leanalign_workspace_free(leanalign_workspace_t* ws) {
    if (ws != NULL) {
        free(ws->peq_table);
        ws->peq_table = NULL;
        ws->peq_cap_words = 0;
        free(ws->base);
        ws->base = NULL;
        ws->capacity = 0;
        ws->cursor = 0;
        free(ws);
    }
}

LEANALIGN_API void leanalign_workspace_destroy(leanalign_workspace_t* ws) {
    leanalign_workspace_free(ws);
}

LEANALIGN_API void leanalign_workspace_reset(leanalign_workspace_t* ws) {
    leanalign_ws_reset(ws);
}

LEANALIGN_API size_t leanalign_workspace_peak_bytes(const leanalign_workspace_t* ws) {
    return (ws != NULL) ? ws->peak_bytes : 0u;
}

LEANALIGN_API uint64_t leanalign_workspace_realloc_count(const leanalign_workspace_t* ws) {
    return (ws != NULL) ? ws->realloc_count : 0ULL;
}

uint64_t* leanalign_ws_get_peq_zeroed(leanalign_workspace_t* ws, size_t needed_words) {
    if (ws == NULL) {
        return NULL;
    }
    if (needed_words <= ws->peq_cap_words) {
        return ws->peq_table;
    }
    size_t new_words = ws->peq_cap_words ? ws->peq_cap_words : LEANALIGN_WS_DEFAULT_PEQ_WORDS;
    while (new_words < needed_words) {
        if (new_words > ((size_t)-1) / (2u * sizeof(uint64_t))) {
            new_words = needed_words;
            break;
        }
        new_words *= 2u;
    }
    uint64_t* new_peq = alloc_zeroed_peq_slab(new_words);
    if (new_peq == NULL) {
        return NULL;
    }
    free(ws->peq_table);
    ws->peq_table = new_peq;
    ws->peq_cap_words = new_words;
    ws->realloc_count += 1u;
    return ws->peq_table;
}

int leanalign_ws_ensure_capacity(leanalign_workspace_t* ws, size_t total_needed) {
    if (ws == NULL) {
        return 0;
    }
    size_t aligned_need = leanalign_align64(total_needed > 0 ? total_needed : 64u);
    if (aligned_need <= ws->capacity) {
        return 1;
    }
    /* Grow geometrically only when cursor == 0 (before sub-slab pointers are handed out). */
    if (ws->cursor != 0) {
        return 0;
    }
    size_t new_cap = ws->capacity ? ws->capacity : LEANALIGN_WS_DEFAULT_CAPACITY;
    while (new_cap < aligned_need) {
        if (new_cap > ((size_t)-1) / 2u) {
            new_cap = aligned_need;
            break;
        }
        new_cap *= 2u;
    }
    new_cap = leanalign_align64(new_cap);
    uint8_t* new_base = alloc_aligned64_slab(new_cap);
    if (new_base == NULL) {
        return 0;
    }
    free(ws->base);
    ws->base = new_base;
    ws->capacity = new_cap;
    ws->realloc_count += 1u;
    return 1;
}

void* leanalign_ws_alloc64(leanalign_workspace_t* ws, size_t nbytes) {
    if (ws == NULL) {
        return NULL;
    }
    size_t sz = leanalign_align64(nbytes > 0 ? nbytes : 64u);
    if (ws->cursor > ws->capacity || sz > ws->capacity - ws->cursor) {
        if (ws->cursor == 0) {
            if (!leanalign_ws_ensure_capacity(ws, sz)) {
                return NULL;
            }
        } else {
            return NULL;
        }
    }
    void* ptr = ws->base + ws->cursor;
    ws->cursor += sz;
    if (ws->cursor > ws->peak_bytes) {
        ws->peak_bytes = ws->cursor;
    }
    return ptr;
}

void* leanalign_ws_alloc_guarded(leanalign_workspace_t* ws, size_t payload_bytes, uint8_t guard_fill) {
    size_t aligned_payload = leanalign_align64(payload_bytes > 0 ? payload_bytes : 64u);
    size_t total = 64u + aligned_payload + 64u;
    uint8_t* raw = (uint8_t*)leanalign_ws_alloc64(ws, total);
    if (raw == NULL) {
        return NULL;
    }
    memset(raw, guard_fill, 64u);
    memset(raw + 64u + aligned_payload, guard_fill, 64u);
    return raw + 64u;
}

int leanalign_ws_stage_padded_seqs(
    leanalign_workspace_t* ws,
    const uint8_t* q, size_t q_len,
    const uint8_t* t, size_t t_len,
    uint8_t** out_q_pad,
    uint8_t** out_t_pad) {
    size_t q_alloc = leanalign_align64(q_len + 64u);
    size_t t_alloc = leanalign_align64(t_len + 64u);
    uint8_t* q_buf = (uint8_t*)leanalign_ws_alloc64(ws, q_alloc);
    uint8_t* t_buf = (uint8_t*)leanalign_ws_alloc64(ws, t_alloc);
    if (q_buf == NULL || t_buf == NULL) {
        return 0;
    }
    if (q_len > 0) {
        memcpy(q_buf, q, q_len);
    }
    memset(q_buf + q_len, LEANALIGN_SENTINEL_QUERY, 64u);

    if (t_len > 0) {
        memcpy(t_buf, t, t_len);
    }
    memset(t_buf + t_len, LEANALIGN_SENTINEL_TARGET, 64u);

    *out_q_pad = q_buf;
    *out_t_pad = t_buf;
    return 1;
}

leanalign_workspace_t* leanalign_tls_workspace_get(void) {
    if (t_tls_default_ws == NULL) {
        t_tls_default_ws = leanalign_workspace_create(LEANALIGN_WS_DEFAULT_CAPACITY);
    }
    return t_tls_default_ws;
}

void leanalign_tls_workspace_cleanup(void) {
    if (t_tls_default_ws != NULL) {
        leanalign_workspace_free(t_tls_default_ws);
        t_tls_default_ws = NULL;
    }
    t_tls_scoped_ws = NULL;
}

void leanalign_tls_set_borrowed_ws(leanalign_workspace_t* ws) {
    t_tls_scoped_ws = ws;
}

leanalign_workspace_t* leanalign_tls_active_ws(void) {
    if (t_tls_scoped_ws != NULL) {
        return t_tls_scoped_ws;
    }
    return leanalign_tls_workspace_get();
}
