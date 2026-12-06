#include "leanalign.hpp"

#include <atomic>
#include <cstdio>
#include <cstdlib>
#include <string>
#include <string_view>
#include <thread>
#include <vector>

#define CHECK(cond)                                                            \
    do {                                                                       \
        if (!(cond)) {                                                         \
            std::fprintf(stderr, "CHECK FAILED at %s:%d: %s\n",                \
                         __FILE__, __LINE__, #cond);                           \
            std::abort();                                                      \
        }                                                                      \
    } while (0)

int main() {
    /* 1. Verify concurrent first-call runtime initialization, Myers NW/SHW/HW & Gotoh SIMD across 8 threads. */
    constexpr int kNumThreads = 8;
    std::atomic<bool> start_flag{false};
    std::vector<std::thread> workers;
    workers.reserve(kNumThreads);

    const int32_t dna_mat[16] = {
         2, -4, -4, -4,
        -4,  2, -4, -4,
        -4, -4,  2, -4,
        -4, -4, -4,  2
    };
    const auto custom_dna = leanalign::CustomMatrix::from_alphabet("ACGT", dna_mat, -4, true);

    for (int tid = 0; tid < kNumThreads; ++tid) {
        workers.emplace_back([tid, &start_flag, &custom_dna]() {
            while (!start_flag.load(std::memory_order_acquire)) {
                std::this_thread::yield();
            }
            leanalign::Workspace ws;
            leanalign_affine_scoring_t dna_cfg = leanalign_default_dna_scoring();
            for (int iter = 0; iter < 300; ++iter) {
                uint64_t d = leanalign::edit_distance("ACGTACGTACGT", "ACGTTCGTGA");
                auto res_lev = leanalign::align(
                    "ACGTACGTACGT", "ACGTTCGTGA",
                    leanalign::Mode::NW, leanalign::Task::Path, leanalign::CigarMode::Extended, -1, &ws);
                CHECK(res_lev.distance == d);

                auto res_hw = leanalign::align(
                    "ACGT", "TTTTACGTGGGG",
                    leanalign::Mode::HW, leanalign::Task::Locations, leanalign::CigarMode::Extended, -1, &ws);
                CHECK(res_hw.distance == 0);
                CHECK(!res_hw.locations.empty());
                CHECK(res_hw.locations[0].first == 4 && res_hw.locations[0].second == 8);

                auto res_nw = leanalign::align_affine(
                    "ACGTGGGGACGT", "ACGTACGT", dna_cfg,
                    leanalign::Mode::NW, leanalign::Task::Distance, leanalign::CigarMode::Extended, true, &ws);
                CHECK(res_nw.score == 4);

                auto res_sw = leanalign::align_affine(
                    "TTTTACGTACGTAAAA", "GGGGACGTACGTCCCC", dna_cfg,
                    leanalign::Mode::SW, leanalign::Task::Distance, leanalign::CigarMode::Extended, true, &ws);
                CHECK(res_sw.score == 16);

                if ((tid + iter) % 4 == 0) {
                    auto prot = leanalign::align_blosum62(
                        "HEAGAWGHEE", "PAWHEAE", 10, 1,
                        leanalign::Mode::SW, leanalign::Task::Distance, leanalign::CigarMode::Classic, true, &ws);
                    CHECK(prot.score == 17);

                    leanalign_options_t copts = leanalign_default_options();
                    copts.mode = LEANALIGN_MODE_NW;
                    copts.task = LEANALIGN_TASK_DISTANCE;
                    copts.score_model = LEANALIGN_SCORE_CUSTOM_MATRIX;
                    copts.custom_matrix = custom_dna.data();
                    copts.scoring = dna_cfg;
                    auto cres = leanalign::align_with_options("ACGTGGGGACGT", "ACGTACGT", copts, &ws);
                    CHECK(cres.score == 4);
                }
            }
        });
    }

    start_flag.store(true, std::memory_order_release);
    for (auto& th : workers) {
        th.join();
    }

    /* 2. Verify Workspace concurrent borrow contention defense (`LEANALIGN_ERR_WORKSPACE_IN_USE`). */
    {
        leanalign::Workspace shared_ws;
        std::atomic<bool> go{false};
        std::atomic<int> in_use_count{0};
        std::atomic<int> ok_count{0};
        std::string long_q(1200, 'A');
        std::string long_t(1200, 'A');
        long_t[600] = 'C';

        std::vector<std::thread> racers;
        for (int r = 0; r < 4; ++r) {
            racers.emplace_back([&]() {
                while (!go.load(std::memory_order_acquire)) {
                    std::this_thread::yield();
                }
                leanalign_options_t opts = leanalign_default_options();
                opts.mode = LEANALIGN_MODE_NW;
                opts.task = LEANALIGN_TASK_PATH;
                for (int k = 0; k < 200; ++k) {
                    leanalign_result_t raw{};
                    leanalign_status_t st = leanalign_align_ws(
                        shared_ws.get(),
                        reinterpret_cast<const uint8_t*>(long_q.data()), long_q.size(),
                        reinterpret_cast<const uint8_t*>(long_t.data()), long_t.size(),
                        &opts, &raw);
                    if (st == LEANALIGN_OK) {
                        CHECK(raw.distance == 1);
                        leanalign_result_free(&raw);
                        ok_count.fetch_add(1, std::memory_order_relaxed);
                    } else {
                        CHECK(st == LEANALIGN_ERR_WORKSPACE_IN_USE);
                        in_use_count.fetch_add(1, std::memory_order_relaxed);
                    }
                }
            });
        }
        go.store(true, std::memory_order_release);
        for (auto& th : racers) {
            th.join();
        }
        CHECK(ok_count.load() > 0);
        std::printf("[C++17 M3 test] Shared Workspace race guard: ok=%d, rejected_in_use=%d\n",
                    ok_count.load(), in_use_count.load());
    }

    /* 3. Verify C++17 `leanalign::align_batch` across 512 pairs. */
    {
        std::vector<std::string_view> qs(512, "ACGTGGGGACGT");
        std::vector<std::string_view> ts(512, "ACGTACGT");
        leanalign_options_t bopts = leanalign_default_options();
        bopts.mode = LEANALIGN_MODE_NW;
        bopts.task = LEANALIGN_TASK_PATH;
        auto batch_out = leanalign::align_batch(qs, ts, bopts, 4);
        CHECK(batch_out.size() == 512);
        for (const auto& r : batch_out) {
            CHECK(r.distance == 4);
            CHECK(!r.exceeded_threshold);
            CHECK(r.cigar == "4=4I4=");
        }

        /* Multi-threaded BiWFA batch test across 256 pairs */
        leanalign_options_t wfa_bopts = leanalign_default_options();
        wfa_bopts.mode = LEANALIGN_MODE_NW;
        wfa_bopts.task = LEANALIGN_TASK_PATH;
        wfa_bopts.score_model = LEANALIGN_SCORE_AFFINE;
        wfa_bopts.backend = LEANALIGN_BACKEND_WFA;
        std::vector<std::string_view> qs_wfa(256, "ACGTGGGGACGTACGTACGT");
        std::vector<std::string_view> ts_wfa(256, "ACGTACGTACGTTTTTACGT");
        auto wfa_batch_out = leanalign::align_batch(qs_wfa, ts_wfa, wfa_bopts, 4);
        CHECK(wfa_batch_out.size() == 256);
        auto got_ref = leanalign::align_affine(
            "ACGTGGGGACGTACGTACGT", "ACGTACGTACGTTTTTACGT",
            leanalign_default_dna_scoring(), leanalign::Mode::NW, leanalign::Task::Path,
            leanalign::CigarMode::Extended, true, nullptr, leanalign::Backend::Gotoh);
        for (const auto& r : wfa_batch_out) {
            CHECK(r.score == got_ref.score);
            CHECK(!r.cigar.empty());
        }
    }

    /* 4. Verify 64-wave short-lived worker thread churn (exercises TLS workspace & lean_finalize_thread). */
    for (int wave = 0; wave < 64; ++wave) {
        std::thread ephemeral([]() {
            CHECK(leanalign::edit_distance("kitten", "sitting") == 3);
            auto sw = leanalign::align_blosum62(
                "HEAGAWGHEE", "PAWHEAE", 10, 1, leanalign::Mode::SW, leanalign::Task::Distance);
            CHECK(sw.score == 17);
            CHECK(leanalign::cigar_to_classic("2S4=1X2I3=1S") == "2S5M2I3M1S");
        });
        ephemeral.join();
    }

    CHECK(leanalign::version() == "0.5.0-m4");
    std::printf("All C++17 M4 Banded Myers/Hirschberg, BiWFA, Gotoh SIMD, Batch API, and 64-wave TLS churn tests passed.\n");
    return 0;
}
