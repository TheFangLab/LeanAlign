#ifndef LEANALIGN_HPP
#define LEANALIGN_HPP

#include "leanalign.h"

#include <array>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <vector>

namespace leanalign {

enum class Mode : int {
    NW  = LEANALIGN_MODE_NW,
    SHW = LEANALIGN_MODE_SHW,
    HW  = LEANALIGN_MODE_HW,
    SW  = LEANALIGN_MODE_SW
};

enum class Task : int {
    Distance  = LEANALIGN_TASK_DISTANCE,
    Locations = LEANALIGN_TASK_LOC,
    Path      = LEANALIGN_TASK_PATH
};

enum class CigarMode : int {
    Extended = LEANALIGN_CIGAR_EXTENDED,
    Classic  = LEANALIGN_CIGAR_CLASSIC
};

enum class ScoreModel : int {
    Default      = LEANALIGN_SCORE_DEFAULT,
    Affine       = LEANALIGN_SCORE_AFFINE,
    Blosum62     = LEANALIGN_SCORE_BLOSUM62,
    CustomMatrix = LEANALIGN_SCORE_CUSTOM_MATRIX
};

enum class Backend : int {
    Auto  = LEANALIGN_BACKEND_AUTO,
    Myers = LEANALIGN_BACKEND_MYERS,
    Gotoh = LEANALIGN_BACKEND_GOTOH,
    WFA   = LEANALIGN_BACKEND_WFA
};

class Error : public std::runtime_error {
public:
    explicit Error(leanalign_status_t st)
        : std::runtime_error(leanalign_status_str(st)), status_(st) {}

    leanalign_status_t status() const noexcept { return status_; }

private:
    leanalign_status_t status_;
};

struct AlignmentResult {
    int64_t     score        = 0;
    uint64_t    distance     = 0;
    std::size_t query_start  = 0;
    std::size_t query_end    = 0;
    std::size_t target_start = 0;
    std::size_t target_end   = 0;
    std::string cigar;
    std::vector<std::pair<std::size_t, std::size_t>> locations;
    bool        exceeded_threshold = false;
};

class CustomMatrix {
public:
    explicit CustomMatrix(int32_t default_score = -4) {
        table_.fill(default_score);
    }

    static CustomMatrix from_alphabet(
        std::string_view alphabet,
        const int32_t* sub_matrix,
        int32_t default_score = -4,
        bool case_insensitive = true) {
        CustomMatrix cm(default_score);
        leanalign_status_t st = leanalign_build_custom_matrix(
            reinterpret_cast<const uint8_t*>(alphabet.data()),
            alphabet.size(),
            sub_matrix,
            default_score,
            case_insensitive ? 1 : 0,
            cm.table_.data());
        if (st != LEANALIGN_OK) {
            throw Error(st);
        }
        return cm;
    }

    const int32_t* data() const noexcept { return table_.data(); }
    int32_t& at(uint8_t a, uint8_t b) noexcept { return table_[static_cast<std::size_t>(a) * 256u + b]; }
    int32_t at(uint8_t a, uint8_t b) const noexcept { return table_[static_cast<std::size_t>(a) * 256u + b]; }

private:
    std::array<int32_t, LEANALIGN_CUSTOM_MATRIX_SIZE> table_{};
};

class Workspace {
public:
    explicit Workspace(std::size_t initial_capacity = 0)
        : ptr_(leanalign_workspace_create(initial_capacity)) {
        if (!ptr_) {
            throw Error(LEANALIGN_ERR_OUT_OF_MEMORY);
        }
    }

    ~Workspace() {
        leanalign_workspace_free(ptr_);
    }

    Workspace(const Workspace&) = delete;
    Workspace& operator=(const Workspace&) = delete;

    Workspace(Workspace&& other) noexcept : ptr_(other.ptr_) {
        other.ptr_ = nullptr;
    }

    Workspace& operator=(Workspace&& other) noexcept {
        if (this != &other) {
            leanalign_workspace_free(ptr_);
            ptr_ = other.ptr_;
            other.ptr_ = nullptr;
        }
        return *this;
    }

    void reset() noexcept { leanalign_workspace_reset(ptr_); }
    std::size_t peak_bytes() const noexcept { return leanalign_workspace_peak_bytes(ptr_); }
    uint64_t realloc_count() const noexcept { return leanalign_workspace_realloc_count(ptr_); }
    leanalign_workspace_t* get() const noexcept { return ptr_; }

private:
    leanalign_workspace_t* ptr_ = nullptr;
};

namespace detail {
inline AlignmentResult convert_and_free_raw(leanalign_result_t& raw) {
    AlignmentResult out;
    out.score              = raw.score;
    out.distance           = raw.distance;
    out.query_start        = raw.query_start;
    out.query_end          = raw.query_end;
    out.target_start       = raw.target_start;
    out.target_end         = raw.target_end;
    out.exceeded_threshold = (raw.exceeded_threshold != 0);
    if (raw.cigar && raw.cigar_len > 0) {
        out.cigar.assign(raw.cigar, raw.cigar_len);
    }
    if (raw.num_locations > 0 && raw.start_locations && raw.end_locations) {
        out.locations.reserve(raw.num_locations);
        for (std::size_t i = 0; i < raw.num_locations; ++i) {
            out.locations.emplace_back(raw.start_locations[i], raw.end_locations[i]);
        }
    }
    leanalign_result_free(&raw);
    return out;
}
} // namespace detail

inline std::string_view version() {
    return std::string_view(leanalign_version());
}

inline std::string_view simd_isa() {
    return std::string_view(leanalign_simd_isa());
}

inline uint64_t edit_distance(std::string_view query, std::string_view target) {
    uint64_t dist = 0;
    const auto* q_ptr = reinterpret_cast<const uint8_t*>(query.data());
    const auto* t_ptr = reinterpret_cast<const uint8_t*>(target.data());
    leanalign_status_t st = leanalign_edit_distance(
        q_ptr, query.size(), t_ptr, target.size(), &dist);
    if (st != LEANALIGN_OK) {
        throw Error(st);
    }
    return dist;
}

inline AlignmentResult align_with_options(
    std::string_view query,
    std::string_view target,
    const leanalign_options_t& opts,
    Workspace* ws = nullptr) {
    leanalign_result_t raw{};
    const auto* q_ptr = reinterpret_cast<const uint8_t*>(query.data());
    const auto* t_ptr = reinterpret_cast<const uint8_t*>(target.data());
    leanalign_status_t st = ws
        ? leanalign_align_ws(ws->get(), q_ptr, query.size(), t_ptr, target.size(), &opts, &raw)
        : leanalign_align(q_ptr, query.size(), t_ptr, target.size(), &opts, &raw);
    if (st != LEANALIGN_OK) {
        leanalign_result_free(&raw);
        throw Error(st);
    }
    return detail::convert_and_free_raw(raw);
}

inline AlignmentResult align(
    std::string_view query,
    std::string_view target,
    Mode mode = Mode::NW,
    Task task = Task::Path,
    CigarMode cigar_format = CigarMode::Extended,
    int64_t k = -1,
    Workspace* ws = nullptr) {
    leanalign_options_t opts = leanalign_default_options();
    opts.mode         = static_cast<leanalign_mode_t>(mode);
    opts.task         = static_cast<leanalign_task_t>(task);
    opts.cigar_format = static_cast<leanalign_cigar_mode_t>(cigar_format);
    opts.k            = k;
    return align_with_options(query, target, opts, ws);
}

inline AlignmentResult align_affine(
    std::string_view query,
    std::string_view target,
    leanalign_affine_scoring_t scoring,
    Mode mode = Mode::NW,
    Task task = Task::Path,
    CigarMode cigar_format = CigarMode::Extended,
    bool soft_clip = true,
    Workspace* ws = nullptr,
    Backend backend = Backend::Auto) {
    leanalign_options_t opts = leanalign_default_options();
    opts.mode         = static_cast<leanalign_mode_t>(mode);
    opts.task         = static_cast<leanalign_task_t>(task);
    opts.cigar_format = static_cast<leanalign_cigar_mode_t>(cigar_format);
    opts.scoring      = scoring;
    opts.score_model  = LEANALIGN_SCORE_AFFINE;
    opts.soft_clip    = soft_clip ? 1 : 0;
    opts.backend      = static_cast<leanalign_backend_t>(backend);
    return align_with_options(query, target, opts, ws);
}

inline AlignmentResult align_blosum62(
    std::string_view query,
    std::string_view target,
    uint32_t gap_open = 10,
    uint32_t gap_extend = 1,
    Mode mode = Mode::NW,
    Task task = Task::Path,
    CigarMode cigar_format = CigarMode::Extended,
    bool soft_clip = true,
    Workspace* ws = nullptr) {
    leanalign_options_t opts = leanalign_default_options();
    opts.mode               = static_cast<leanalign_mode_t>(mode);
    opts.task               = static_cast<leanalign_task_t>(task);
    opts.cigar_format       = static_cast<leanalign_cigar_mode_t>(cigar_format);
    opts.scoring.gap_open   = gap_open;
    opts.scoring.gap_extend = gap_extend;
    opts.score_model        = LEANALIGN_SCORE_BLOSUM62;
    opts.soft_clip          = soft_clip ? 1 : 0;
    return align_with_options(query, target, opts, ws);
}

inline std::vector<AlignmentResult> align_batch(
    const std::vector<std::string_view>& queries,
    const std::vector<std::string_view>& targets,
    const leanalign_options_t& opts,
    std::size_t num_threads = 0) {
    if (queries.size() != targets.size()) {
        throw Error(LEANALIGN_ERR_LENGTH_MISMATCH);
    }
    const std::size_t n = queries.size();
    if (n == 0) {
        return {};
    }
    std::vector<const uint8_t*> q_ptrs(n);
    std::vector<std::size_t> q_lens(n);
    std::vector<const uint8_t*> t_ptrs(n);
    std::vector<std::size_t> t_lens(n);
    for (std::size_t i = 0; i < n; ++i) {
        q_ptrs[i] = reinterpret_cast<const uint8_t*>(queries[i].data());
        q_lens[i] = queries[i].size();
        t_ptrs[i] = reinterpret_cast<const uint8_t*>(targets[i].data());
        t_lens[i] = targets[i].size();
    }
    std::vector<leanalign_result_t> raw_results(n);
    leanalign_status_t st = leanalign_align_batch(
        n, q_ptrs.data(), q_lens.data(), t_ptrs.data(), t_lens.data(),
        &opts, num_threads, raw_results.data());
    if (st != LEANALIGN_OK) {
        throw Error(st);
    }
    std::vector<AlignmentResult> out;
    out.reserve(n);
    for (std::size_t i = 0; i < n; ++i) {
        out.push_back(detail::convert_and_free_raw(raw_results[i]));
    }
    return out;
}

inline uint64_t hamming_distance(std::string_view query, std::string_view target) {
    uint64_t dist = 0;
    const auto* q_ptr = reinterpret_cast<const uint8_t*>(query.data());
    const auto* t_ptr = reinterpret_cast<const uint8_t*>(target.data());
    leanalign_status_t st = leanalign_hamming_distance(
        q_ptr, query.size(), t_ptr, target.size(), &dist);
    if (st != LEANALIGN_OK) {
        throw Error(st);
    }
    return dist;
}

inline AlignmentResult hamming_align(
    std::string_view query,
    std::string_view target,
    CigarMode mode = CigarMode::Extended,
    bool compute_cigar = true) {
    leanalign_result_t raw{};
    const auto* q_ptr = reinterpret_cast<const uint8_t*>(query.data());
    const auto* t_ptr = reinterpret_cast<const uint8_t*>(target.data());
    leanalign_status_t st = leanalign_hamming_align(
        q_ptr, query.size(),
        t_ptr, target.size(),
        static_cast<leanalign_cigar_mode_t>(mode),
        compute_cigar ? 1 : 0,
        &raw);
    if (st != LEANALIGN_OK) {
        leanalign_result_free(&raw);
        throw Error(st);
    }
    return detail::convert_and_free_raw(raw);
}

inline std::string cigar_to_classic(std::string_view ext_cigar) {
    char* classic_cstr = nullptr;
    std::size_t classic_len = 0;
    leanalign_status_t st = leanalign_cigar_to_classic(
        ext_cigar.data(), ext_cigar.size(), &classic_cstr, &classic_len);
    if (st != LEANALIGN_OK) {
        leanalign_string_free(classic_cstr);
        throw Error(st);
    }
    std::string result(classic_cstr ? classic_cstr : "", classic_len);
    leanalign_string_free(classic_cstr);
    return result;
}

} // namespace leanalign

#endif /* LEANALIGN_HPP */
