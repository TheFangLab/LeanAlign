#define PY_SSIZE_T_CLEAN
#include <Python.h>

#include "leanalign.h"

#include <stdlib.h>

typedef struct {
    const uint8_t* data;
    size_t len;
    Py_buffer view;
    int has_buffer;
} SeqInput;

static int acquire_seq_input(PyObject* obj, SeqInput* out) {
    out->data = NULL;
    out->len = 0;
    out->has_buffer = 0;

    if (PyUnicode_Check(obj)) {
        Py_ssize_t sz = 0;
        const char* utf8 = PyUnicode_AsUTF8AndSize(obj, &sz);
        if (utf8 == NULL || sz < 0) {
            return -1;
        }
        out->data = (const uint8_t*)utf8;
        out->len = (size_t)sz;
        return 0;
    }

    if (PyObject_CheckBuffer(obj)) {
        if (PyObject_GetBuffer(obj, &out->view, PyBUF_SIMPLE) != 0) {
            return -1;
        }
        if (out->view.len < 0 || (out->view.len > 0 && out->view.buf == NULL)) {
            PyBuffer_Release(&out->view);
            PyErr_SetString(PyExc_BufferError, "Invalid buffer view bounds");
            return -1;
        }
        out->data = (const uint8_t*)out->view.buf;
        out->len = (size_t)out->view.len;
        out->has_buffer = 1;
        return 0;
    }

    PyErr_SetString(
        PyExc_TypeError,
        "Sequence must be a str, bytes, bytearray, memoryview, or 1D C-contiguous buffer");
    return -1;
}

static void release_seq_input(SeqInput* in) {
    if (in->has_buffer) {
        PyBuffer_Release(&in->view);
        in->has_buffer = 0;
    }
}

static PyObject* status_ErrorBase = NULL;
static PyObject* status_LengthMismatchError = NULL;

static void raise_for_status(leanalign_status_t st) {
    const char* msg = leanalign_status_str(st);
    switch (st) {
        case LEANALIGN_ERR_LENGTH_MISMATCH:
            PyErr_SetString(status_LengthMismatchError, msg);
            break;
        case LEANALIGN_ERR_INVALID_ARGUMENT:
        case LEANALIGN_ERR_UNSUPPORTED_MODE:
        case LEANALIGN_ERR_SEQUENCE_TOO_LONG:
            PyErr_SetString(PyExc_ValueError, msg);
            break;
        case LEANALIGN_ERR_OUT_OF_MEMORY:
            PyErr_NoMemory();
            break;
        default:
            PyErr_SetString(status_ErrorBase, msg);
            break;
    }
}

static PyObject* build_locations_tuple(const leanalign_result_t* res) {
    Py_ssize_t n = (Py_ssize_t)res->num_locations;
    PyObject* tup = PyTuple_New(n);
    if (tup == NULL) {
        return NULL;
    }
    for (Py_ssize_t i = 0; i < n; ++i) {
        PyObject* pair = Py_BuildValue(
            "(nn)",
            (Py_ssize_t)res->start_locations[i],
            (Py_ssize_t)res->end_locations[i]);
        if (pair == NULL) {
            Py_DECREF(tup);
            return NULL;
        }
        PyTuple_SET_ITEM(tup, i, pair);
    }
    return tup;
}

static PyObject* build_result_py_tuple(const leanalign_result_t* res, int include_cigar) {
    PyObject* cigar_py = NULL;
    if (include_cigar && res->exceeded_threshold == 0) {
        cigar_py = PyUnicode_FromStringAndSize(
            res->cigar ? res->cigar : "", (Py_ssize_t)res->cigar_len);
    } else {
        Py_INCREF(Py_None);
        cigar_py = Py_None;
    }
    if (cigar_py == NULL) {
        return NULL;
    }

    PyObject* locs_py = build_locations_tuple(res);
    if (locs_py == NULL) {
        Py_DECREF(cigar_py);
        return NULL;
    }

    long long py_dist = res->exceeded_threshold ? -1LL : (long long)res->distance;
    return Py_BuildValue(
        "(LLnnnnNNi)",
        (long long)res->score,
        py_dist,
        (Py_ssize_t)res->query_start,
        (Py_ssize_t)res->query_end,
        (Py_ssize_t)res->target_start,
        (Py_ssize_t)res->target_end,
        cigar_py,
        locs_py,
        res->exceeded_threshold ? 1 : 0);
}

static PyObject* py_version(PyObject* Py_UNUSED(self), PyObject* Py_UNUSED(args)) {
    const char* ver = leanalign_version();
    return PyUnicode_FromString(ver);
}

static PyObject* py_simd_isa(PyObject* Py_UNUSED(self), PyObject* Py_UNUSED(args)) {
    const char* isa = leanalign_simd_isa();
    return PyUnicode_FromString(isa);
}

static PyObject* py_set_simd_isa(PyObject* Py_UNUSED(self), PyObject* args) {
    int isa_mode = 0;
    if (!PyArg_ParseTuple(args, "i:set_simd_isa", &isa_mode)) {
        return NULL;
    }
    leanalign_status_t st = leanalign_debug_set_simd_isa(isa_mode);
    if (st != LEANALIGN_OK) {
        raise_for_status(st);
        return NULL;
    }
    Py_RETURN_NONE;
}

static PyObject* py_edit_distance(PyObject* Py_UNUSED(self), PyObject* args) {
    PyObject* q_obj = NULL;
    PyObject* t_obj = NULL;
    if (!PyArg_ParseTuple(args, "OO:edit_distance", &q_obj, &t_obj)) {
        return NULL;
    }

    SeqInput q_in, t_in;
    if (acquire_seq_input(q_obj, &q_in) != 0) {
        return NULL;
    }
    if (acquire_seq_input(t_obj, &t_in) != 0) {
        release_seq_input(&q_in);
        return NULL;
    }

    uint64_t dist = 0;
    leanalign_status_t st;
    Py_BEGIN_ALLOW_THREADS
    st = leanalign_edit_distance(q_in.data, q_in.len, t_in.data, t_in.len, &dist);
    Py_END_ALLOW_THREADS

    release_seq_input(&t_in);
    release_seq_input(&q_in);

    if (st != LEANALIGN_OK) {
        raise_for_status(st);
        return NULL;
    }

    return PyLong_FromUnsignedLongLong((unsigned long long)dist);
}

static PyObject* py_align(PyObject* Py_UNUSED(self), PyObject* args) {
    PyObject* q_obj = NULL;
    PyObject* t_obj = NULL;
    int mode = 0;
    int task = 0;
    int cigar_format = 0;
    long long k = -1;
    int score_model = 0;
    int soft_clip = 1;
    int match_score = 2;
    unsigned int mismatch_penalty = 4;
    unsigned int gap_open = 4;
    unsigned int gap_extend = 2;
    PyObject* custom_mat_obj = Py_None;
    int backend = 0;

    if (!PyArg_ParseTuple(
            args,
            "OOiiiLiiiIIIOi:align",
            &q_obj,
            &t_obj,
            &mode,
            &task,
            &cigar_format,
            &k,
            &score_model,
            &soft_clip,
            &match_score,
            &mismatch_penalty,
            &gap_open,
            &gap_extend,
            &custom_mat_obj,
            &backend)) {
        return NULL;
    }

    SeqInput q_in, t_in;
    if (acquire_seq_input(q_obj, &q_in) != 0) {
        return NULL;
    }
    if (acquire_seq_input(t_obj, &t_in) != 0) {
        release_seq_input(&q_in);
        return NULL;
    }

    Py_buffer mat_view;
    int has_mat_view = 0;
    const int32_t* custom_mat_ptr = NULL;
    if (score_model == LEANALIGN_SCORE_CUSTOM_MATRIX) {
        if (PyObject_GetBuffer(custom_mat_obj, &mat_view, PyBUF_SIMPLE) != 0) {
            release_seq_input(&t_in);
            release_seq_input(&q_in);
            return NULL;
        }
        has_mat_view = 1;
        const Py_ssize_t expected_bytes =
            (Py_ssize_t)(LEANALIGN_CUSTOM_MATRIX_SIZE * sizeof(int32_t));
        if (mat_view.len != expected_bytes || mat_view.buf == NULL) {
            PyBuffer_Release(&mat_view);
            release_seq_input(&t_in);
            release_seq_input(&q_in);
            PyErr_SetString(
                PyExc_ValueError,
                "Custom substitution matrix buffer must contain exactly 65536 int32 entries (262144 bytes)");
            return NULL;
        }
        custom_mat_ptr = (const int32_t*)mat_view.buf;
    }

    leanalign_options_t opts = leanalign_default_options();
    opts.mode                     = (leanalign_mode_t)mode;
    opts.task                     = (leanalign_task_t)task;
    opts.cigar_format             = (leanalign_cigar_mode_t)cigar_format;
    opts.k                        = (int64_t)k;
    opts.score_model              = (leanalign_score_model_t)score_model;
    opts.soft_clip                = soft_clip ? 1 : 0;
    opts.scoring.match_score      = (int32_t)match_score;
    opts.scoring.mismatch_penalty = (uint32_t)mismatch_penalty;
    opts.scoring.gap_open         = (uint32_t)gap_open;
    opts.scoring.gap_extend       = (uint32_t)gap_extend;
    opts.custom_matrix            = custom_mat_ptr;
    opts.backend                  = (leanalign_backend_t)backend;

    leanalign_result_t res;
    leanalign_status_t st;
    Py_BEGIN_ALLOW_THREADS
    st = leanalign_align(q_in.data, q_in.len, t_in.data, t_in.len, &opts, &res);
    Py_END_ALLOW_THREADS

    if (has_mat_view) {
        PyBuffer_Release(&mat_view);
    }
    release_seq_input(&t_in);
    release_seq_input(&q_in);

    if (st != LEANALIGN_OK) {
        leanalign_result_free(&res);
        raise_for_status(st);
        return NULL;
    }

    PyObject* py_tuple = build_result_py_tuple(&res, task == LEANALIGN_TASK_PATH);
    leanalign_result_free(&res);
    return py_tuple;
}

static PyObject* py_align_batch(PyObject* Py_UNUSED(self), PyObject* args) {
    PyObject* queries_obj = NULL;
    PyObject* targets_obj = NULL;
    int mode = 0;
    int task = 0;
    int cigar_format = 0;
    long long k = -1;
    int score_model = 0;
    int soft_clip = 1;
    int match_score = 2;
    unsigned int mismatch_penalty = 4;
    unsigned int gap_open = 4;
    unsigned int gap_extend = 2;
    PyObject* custom_mat_obj = Py_None;
    Py_ssize_t threads = 0;
    int backend = 0;

    if (!PyArg_ParseTuple(
            args,
            "OOiiiLiiiIIIOni:align_batch",
            &queries_obj,
            &targets_obj,
            &mode,
            &task,
            &cigar_format,
            &k,
            &score_model,
            &soft_clip,
            &match_score,
            &mismatch_penalty,
            &gap_open,
            &gap_extend,
            &custom_mat_obj,
            &threads,
            &backend)) {
        return NULL;
    }

    if (threads < 0) {
        PyErr_SetString(PyExc_ValueError, "threads must be >= 0");
        return NULL;
    }

    PyObject* q_seq = PySequence_Fast(queries_obj, "queries must be a sequence");
    if (q_seq == NULL) {
        return NULL;
    }
    PyObject* t_seq = PySequence_Fast(targets_obj, "targets must be a sequence");
    if (t_seq == NULL) {
        Py_DECREF(q_seq);
        return NULL;
    }

    Py_ssize_t n_signed = PySequence_Fast_GET_SIZE(q_seq);
    if (n_signed != PySequence_Fast_GET_SIZE(t_seq)) {
        Py_DECREF(t_seq);
        Py_DECREF(q_seq);
        PyErr_SetString(status_LengthMismatchError, "queries and targets must have equal length");
        return NULL;
    }

    if (n_signed == 0) {
        Py_DECREF(t_seq);
        Py_DECREF(q_seq);
        return PyList_New(0);
    }

    size_t count = (size_t)n_signed;

    Py_buffer mat_view;
    int has_mat_view = 0;
    const int32_t* custom_mat_ptr = NULL;
    if (score_model == LEANALIGN_SCORE_CUSTOM_MATRIX) {
        if (PyObject_GetBuffer(custom_mat_obj, &mat_view, PyBUF_SIMPLE) != 0) {
            Py_DECREF(t_seq);
            Py_DECREF(q_seq);
            return NULL;
        }
        has_mat_view = 1;
        const Py_ssize_t expected_bytes =
            (Py_ssize_t)(LEANALIGN_CUSTOM_MATRIX_SIZE * sizeof(int32_t));
        if (mat_view.len != expected_bytes || mat_view.buf == NULL) {
            PyBuffer_Release(&mat_view);
            Py_DECREF(t_seq);
            Py_DECREF(q_seq);
            PyErr_SetString(
                PyExc_ValueError,
                "Custom substitution matrix buffer must contain exactly 65536 int32 entries (262144 bytes)");
            return NULL;
        }
        custom_mat_ptr = (const int32_t*)mat_view.buf;
    }

    SeqInput* q_inputs     = (SeqInput*)calloc(count, sizeof(SeqInput));
    SeqInput* t_inputs     = (SeqInput*)calloc(count, sizeof(SeqInput));
    const uint8_t** q_ptrs = (const uint8_t**)calloc(count, sizeof(const uint8_t*));
    size_t* q_lens         = (size_t*)calloc(count, sizeof(size_t));
    const uint8_t** t_ptrs = (const uint8_t**)calloc(count, sizeof(const uint8_t*));
    size_t* t_lens         = (size_t*)calloc(count, sizeof(size_t));
    leanalign_result_t* raw_results = (leanalign_result_t*)calloc(count, sizeof(leanalign_result_t));

    if (!q_inputs || !t_inputs || !q_ptrs || !q_lens || !t_ptrs || !t_lens || !raw_results) {
        free(q_inputs); free(t_inputs); free(q_ptrs); free(q_lens);
        free(t_ptrs); free(t_lens); free(raw_results);
        if (has_mat_view) PyBuffer_Release(&mat_view);
        Py_DECREF(t_seq);
        Py_DECREF(q_seq);
        return PyErr_NoMemory();
    }

    PyObject** q_items = PySequence_Fast_ITEMS(q_seq);
    PyObject** t_items = PySequence_Fast_ITEMS(t_seq);
    size_t acquired_q = 0;
    size_t acquired_t = 0;
    for (size_t i = 0; i < count; ++i) {
        if (acquire_seq_input(q_items[i], &q_inputs[i]) != 0) {
            goto fail_cleanup;
        }
        ++acquired_q;
        q_ptrs[i] = q_inputs[i].data;
        q_lens[i] = q_inputs[i].len;

        if (acquire_seq_input(t_items[i], &t_inputs[i]) != 0) {
            goto fail_cleanup;
        }
        ++acquired_t;
        t_ptrs[i] = t_inputs[i].data;
        t_lens[i] = t_inputs[i].len;
    }

    leanalign_options_t opts = leanalign_default_options();
    opts.mode                     = (leanalign_mode_t)mode;
    opts.task                     = (leanalign_task_t)task;
    opts.cigar_format             = (leanalign_cigar_mode_t)cigar_format;
    opts.k                        = (int64_t)k;
    opts.score_model              = (leanalign_score_model_t)score_model;
    opts.soft_clip                = soft_clip ? 1 : 0;
    opts.scoring.match_score      = (int32_t)match_score;
    opts.scoring.mismatch_penalty = (uint32_t)mismatch_penalty;
    opts.scoring.gap_open         = (uint32_t)gap_open;
    opts.scoring.gap_extend       = (uint32_t)gap_extend;
    opts.custom_matrix            = custom_mat_ptr;
    opts.backend                  = (leanalign_backend_t)backend;

    leanalign_status_t st;
    /* Release GIL once across the entire C multi-threaded worker pool execution. */
    Py_BEGIN_ALLOW_THREADS
    st = leanalign_align_batch(
        count, q_ptrs, q_lens, t_ptrs, t_lens, &opts, (size_t)threads, raw_results);
    Py_END_ALLOW_THREADS

    for (size_t i = 0; i < acquired_t; ++i) release_seq_input(&t_inputs[i]);
    for (size_t i = 0; i < acquired_q; ++i) release_seq_input(&q_inputs[i]);
    if (has_mat_view) PyBuffer_Release(&mat_view);
    Py_DECREF(t_seq);
    Py_DECREF(q_seq);
    free(q_inputs); free(t_inputs); free(q_ptrs); free(q_lens); free(t_ptrs); free(t_lens);

    if (st != LEANALIGN_OK) {
        free(raw_results);
        raise_for_status(st);
        return NULL;
    }

    PyObject* out_list = PyList_New((Py_ssize_t)count);
    if (out_list == NULL) {
        for (size_t i = 0; i < count; ++i) leanalign_result_free(&raw_results[i]);
        free(raw_results);
        return NULL;
    }

    int include_cigar = (task == LEANALIGN_TASK_PATH);
    for (size_t i = 0; i < count; ++i) {
        PyObject* item = build_result_py_tuple(&raw_results[i], include_cigar);
        leanalign_result_free(&raw_results[i]);
        if (item == NULL) {
            for (size_t k = i + 1u; k < count; ++k) leanalign_result_free(&raw_results[k]);
            free(raw_results);
            Py_DECREF(out_list);
            return NULL;
        }
        PyList_SET_ITEM(out_list, (Py_ssize_t)i, item);
    }
    free(raw_results);
    return out_list;

fail_cleanup:
    for (size_t i = 0; i < acquired_t; ++i) release_seq_input(&t_inputs[i]);
    for (size_t i = 0; i < acquired_q; ++i) release_seq_input(&q_inputs[i]);
    if (has_mat_view) PyBuffer_Release(&mat_view);
    Py_DECREF(t_seq);
    Py_DECREF(q_seq);
    free(q_inputs); free(t_inputs); free(q_ptrs); free(q_lens);
    free(t_ptrs); free(t_lens); free(raw_results);
    return NULL;
}

static PyObject* py_build_custom_matrix(PyObject* Py_UNUSED(self), PyObject* args) {
    PyObject* alpha_obj = NULL;
    PyObject* sub_obj = NULL;
    int default_score = -4;
    int case_insensitive = 1;

    if (!PyArg_ParseTuple(
            args,
            "OOii:build_custom_matrix",
            &alpha_obj,
            &sub_obj,
            &default_score,
            &case_insensitive)) {
        return NULL;
    }

    SeqInput alpha_in;
    if (acquire_seq_input(alpha_obj, &alpha_in) != 0) {
        return NULL;
    }

    Py_buffer sub_view;
    if (PyObject_GetBuffer(sub_obj, &sub_view, PyBUF_SIMPLE) != 0) {
        release_seq_input(&alpha_in);
        return NULL;
    }

    size_t expected_sub_bytes = alpha_in.len * alpha_in.len * sizeof(int32_t);
    if ((size_t)sub_view.len != expected_sub_bytes) {
        PyBuffer_Release(&sub_view);
        release_seq_input(&alpha_in);
        PyErr_SetString(
            PyExc_ValueError,
            "sub_matrix byte length must equal len(alphabet)^2 * 4 (int32 row-major)");
        return NULL;
    }

    PyObject* out_bytes = PyBytes_FromStringAndSize(
        NULL, (Py_ssize_t)(LEANALIGN_CUSTOM_MATRIX_SIZE * sizeof(int32_t)));
    if (out_bytes == NULL) {
        PyBuffer_Release(&sub_view);
        release_seq_input(&alpha_in);
        return NULL;
    }

    int32_t* out_ptr = (int32_t*)PyBytes_AS_STRING(out_bytes);
    leanalign_status_t st = leanalign_build_custom_matrix(
        alpha_in.data,
        alpha_in.len,
        (const int32_t*)sub_view.buf,
        (int32_t)default_score,
        case_insensitive ? 1 : 0,
        out_ptr);

    PyBuffer_Release(&sub_view);
    release_seq_input(&alpha_in);

    if (st != LEANALIGN_OK) {
        Py_DECREF(out_bytes);
        raise_for_status(st);
        return NULL;
    }

    return out_bytes;
}

static PyObject* py_hamming_distance(PyObject* Py_UNUSED(self), PyObject* args) {
    PyObject* q_obj = NULL;
    PyObject* t_obj = NULL;
    if (!PyArg_ParseTuple(args, "OO:hamming_distance", &q_obj, &t_obj)) {
        return NULL;
    }

    SeqInput q_in, t_in;
    if (acquire_seq_input(q_obj, &q_in) != 0) {
        return NULL;
    }
    if (acquire_seq_input(t_obj, &t_in) != 0) {
        release_seq_input(&q_in);
        return NULL;
    }

    uint64_t dist = 0;
    leanalign_status_t st;
    Py_BEGIN_ALLOW_THREADS
    st = leanalign_hamming_distance(q_in.data, q_in.len, t_in.data, t_in.len, &dist);
    Py_END_ALLOW_THREADS

    release_seq_input(&t_in);
    release_seq_input(&q_in);

    if (st != LEANALIGN_OK) {
        raise_for_status(st);
        return NULL;
    }

    return PyLong_FromUnsignedLongLong((unsigned long long)dist);
}

static PyObject* py_hamming_align(PyObject* Py_UNUSED(self), PyObject* args) {
    PyObject* q_obj = NULL;
    PyObject* t_obj = NULL;
    int cigar_mode = 0;
    int compute_cigar = 1;
    if (!PyArg_ParseTuple(
            args, "OOii:hamming_align", &q_obj, &t_obj, &cigar_mode, &compute_cigar)) {
        return NULL;
    }

    SeqInput q_in, t_in;
    if (acquire_seq_input(q_obj, &q_in) != 0) {
        return NULL;
    }
    if (acquire_seq_input(t_obj, &t_in) != 0) {
        release_seq_input(&q_in);
        return NULL;
    }

    leanalign_result_t res;
    leanalign_status_t st;
    Py_BEGIN_ALLOW_THREADS
    st = leanalign_hamming_align(
        q_in.data, q_in.len,
        t_in.data, t_in.len,
        (leanalign_cigar_mode_t)cigar_mode,
        compute_cigar,
        &res);
    Py_END_ALLOW_THREADS

    release_seq_input(&t_in);
    release_seq_input(&q_in);

    if (st != LEANALIGN_OK) {
        leanalign_result_free(&res);
        raise_for_status(st);
        return NULL;
    }

    PyObject* py_tuple = build_result_py_tuple(&res, compute_cigar ? 1 : 0);
    leanalign_result_free(&res);
    return py_tuple;
}

static PyObject* py_cigar_to_classic(PyObject* Py_UNUSED(self), PyObject* args) {
    const char* ext_cigar = NULL;
    Py_ssize_t ext_len = 0;
    if (!PyArg_ParseTuple(args, "s#:cigar_to_classic", &ext_cigar, &ext_len)) {
        return NULL;
    }

    char* classic = NULL;
    size_t classic_len = 0;
    leanalign_status_t st;
    Py_BEGIN_ALLOW_THREADS
    st = leanalign_cigar_to_classic(ext_cigar, (size_t)ext_len, &classic, &classic_len);
    Py_END_ALLOW_THREADS

    if (st != LEANALIGN_OK) {
        leanalign_string_free(classic);
        raise_for_status(st);
        return NULL;
    }

    PyObject* out = PyUnicode_FromStringAndSize(
        classic ? classic : "", (Py_ssize_t)classic_len);
    leanalign_string_free(classic);
    return out;
}

static PyObject* py_simd_equiv_check(PyObject* Py_UNUSED(self), PyObject* args) {
    PyObject* q_obj = NULL;
    PyObject* t_obj = NULL;
    PyObject* sub_obj = NULL;
    unsigned long long q_off = 0;
    unsigned long long t_off = 0;
    unsigned long long t_slice_len = 0;
    unsigned int gap_open = 4;
    unsigned int gap_extend = 2;
    unsigned int mode = 0;

    if (!PyArg_ParseTuple(
            args,
            "OOOKKKIII:simd_equiv_check",
            &q_obj,
            &t_obj,
            &sub_obj,
            &q_off,
            &t_off,
            &t_slice_len,
            &gap_open,
            &gap_extend,
            &mode)) {
        return NULL;
    }

    SeqInput q_in, t_in, sub_in;
    if (acquire_seq_input(q_obj, &q_in) != 0) {
        return NULL;
    }
    if (acquire_seq_input(t_obj, &t_in) != 0) {
        release_seq_input(&q_in);
        return NULL;
    }
    if (acquire_seq_input(sub_obj, &sub_in) != 0) {
        release_seq_input(&t_in);
        release_seq_input(&q_in);
        return NULL;
    }

    uint64_t mask = 0;
    leanalign_status_t st;
    Py_BEGIN_ALLOW_THREADS
    st = leanalign_debug_simd_equiv_check(
        q_in.data, q_in.len,
        t_in.data, t_in.len,
        sub_in.data, sub_in.len,
        (uint64_t)q_off, (uint64_t)t_off, (uint64_t)t_slice_len,
        (uint32_t)gap_open, (uint32_t)gap_extend, (uint8_t)mode, &mask);
    Py_END_ALLOW_THREADS

    release_seq_input(&sub_in);
    release_seq_input(&t_in);
    release_seq_input(&q_in);

    if (st != LEANALIGN_OK) {
        raise_for_status(st);
        return NULL;
    }
    return PyLong_FromUnsignedLongLong((unsigned long long)mask);
}

static PyMethodDef module_methods[] = {
    {"version", py_version, METH_NOARGS, "Return native LeanAlign version string."},
    {"simd_isa", py_simd_isa, METH_NOARGS, "Return active SIMD instruction set name."},
    {"set_simd_isa", py_set_simd_isa, METH_VARARGS, "Override SIMD dispatch mode for testing."},
    {"edit_distance", py_edit_distance, METH_VARARGS,
     "Compute formally verified Myers Levenshtein edit distance."},
    {"align", py_align, METH_VARARGS,
     "Compute Edlib/Gotoh alignment returning (score, distance, qs, qe, ts, te, cigar, locations)."},
    {"align_batch", py_align_batch, METH_VARARGS,
     "Compute multi-threaded batch alignments releasing the GIL across C worker threads."},
    {"build_custom_matrix", py_build_custom_matrix, METH_VARARGS,
     "Expand an alphabet substitution table into a 256x256 int32 byte buffer."},
    {"hamming_distance", py_hamming_distance, METH_VARARGS,
     "Compute verified SIMD Hamming mismatch distance over equal-length sequences."},
    {"hamming_align", py_hamming_align, METH_VARARGS,
     "Compute verified Hamming alignment."},
    {"cigar_to_classic", py_cigar_to_classic, METH_VARARGS,
     "Convert Extended SAM CIGAR ('=', 'X', 'I', 'D', 'S') into Classic 'M'-merged CIGAR."},
    {"simd_equiv_check", py_simd_equiv_check, METH_VARARGS,
     "Compare all 7 C SIMD micro-kernels bit-for-bit against Lean *_pureSpec shadows."},
    {NULL, NULL, 0, NULL}
};

static struct PyModuleDef module_def = {
    PyModuleDef_HEAD_INIT,
    "_binding",
    "Low-level CPython extension binding to LeanAlign.",
    -1,
    module_methods,
    NULL,
    NULL,
    NULL,
    NULL
};

PyMODINIT_FUNC PyInit__binding(void) {
    PyObject* m = PyModule_Create(&module_def);
    if (m == NULL) {
        return NULL;
    }

    status_ErrorBase = PyErr_NewException("leanalign.LeanAlignError", PyExc_ValueError, NULL);
    if (status_ErrorBase == NULL) {
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(status_ErrorBase);
    if (PyModule_AddObject(m, "LeanAlignError", status_ErrorBase) < 0) {
        Py_DECREF(status_ErrorBase);
        Py_DECREF(m);
        return NULL;
    }

    status_LengthMismatchError = PyErr_NewException(
        "leanalign.LengthMismatchError", status_ErrorBase, NULL);
    if (status_LengthMismatchError == NULL) {
        Py_DECREF(m);
        return NULL;
    }
    Py_INCREF(status_LengthMismatchError);
    if (PyModule_AddObject(m, "LengthMismatchError", status_LengthMismatchError) < 0) {
        Py_DECREF(status_LengthMismatchError);
        Py_DECREF(m);
        return NULL;
    }

    return m;
}
