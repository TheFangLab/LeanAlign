"""Standardized M3 throughput and latency benchmark comparing LeanAlign against
native Edlib and Parasail across 150 bp, 1,000 bp, and 10,000 bp sequence pairs.
"""

from __future__ import annotations

import json
import os
import random
import time
from pathlib import Path
from typing import Callable

import edlib
import parasail

import leanalign
from leanalign import BLOSUM62, align, align_batch, simd_isa, version


def _mutate_dna(rng: random.Random, seq: bytes, rate: float) -> bytes:
    alpha = b"ACGT"
    out = bytearray()
    for b in seq:
        r = rng.random()
        if r < rate * 0.50:
            out.append(alpha[rng.randrange(4)])
        elif r < rate * 0.75:
            out.append(alpha[rng.randrange(4)])
            out.append(b)
        elif r < rate:
            continue
        else:
            out.append(b)
    if not out:
        out.append(ord("A"))
    return bytes(out)


def _generate_dna_dataset(length: int, count: int, seed: int) -> tuple[list[bytes], list[bytes], int]:
    rng = random.Random(seed)
    alpha = b"ACGT"
    queries: list[bytes] = []
    targets: list[bytes] = []
    total_cells = 0
    for _ in range(count):
        q = bytes(rng.choices(alpha, k=length))
        t = _mutate_dna(rng, q, 0.08)
        queries.append(q)
        targets.append(t)
        total_cells += len(q) * len(t)
    return queries, targets, total_cells


def _generate_protein_dataset(length: int, count: int, seed: int) -> tuple[list[bytes], list[bytes], int]:
    rng = random.Random(seed)
    aa = b"ARNDCQEGHILKMFPSTWYV"
    queries: list[bytes] = []
    targets: list[bytes] = []
    total_cells = 0
    for _ in range(count):
        q = bytes(rng.choices(aa, k=length))
        t_arr = bytearray(q)
        for i in range(len(t_arr)):
            if rng.random() < 0.15:
                t_arr[i] = aa[rng.randrange(len(aa))]
        t = bytes(t_arr)
        queries.append(q)
        targets.append(t)
        total_cells += len(q) * len(t)
    return queries, targets, total_cells


def _time_fn(fn: Callable[[], None], repeats: int) -> float:
    fn()  # warmup
    best = float("inf")
    for _ in range(repeats):
        t0 = time.perf_counter()
        fn()
        dt = time.perf_counter() - t0
        if dt < best:
            best = dt
    return best


def main() -> None:
    hw_threads = os.cpu_count() or 8
    mt_threads = min(hw_threads, 16)
    print(f"LeanAlign Benchmark Suite | version={version()} | simd_isa={simd_isa()} | mt_threads={mt_threads}")
    print("=" * 108)

    configs = [
        (150, 2000, 3),
        (1000, 400, 3),
        (10000, 16, 2),
    ]

    p_dna_mat = parasail.matrix_create("ACGT", 2, -4)
    records: list[dict[str, object]] = []

    print(
        f"{'Task / Mode':<30} | {'Len':>6} | {'Engine':<24} | "
        f"{'Latency (us)':>12} | {'Pairs/s':>11} | {'GCUPS':>8}"
    )
    print("-" * 108)

    def report(task_label: str, seq_len: int, engine: str, count: int, cells: int, elapsed_s: float) -> None:
        lat_us = (elapsed_s * 1e6) / count
        pairs_s = count / elapsed_s
        gcups = (cells / elapsed_s) / 1e9
        print(
            f"{task_label:<30} | {seq_len:>6} | {engine:<24} | "
            f"{lat_us:>12.2f} | {pairs_s:>11.1f} | {gcups:>8.3f}"
        )
        records.append(
            {
                "task": task_label,
                "length": seq_len,
                "engine": engine,
                "count": count,
                "latency_us": round(lat_us, 3),
                "pairs_per_sec": round(pairs_s, 2),
                "gcups": round(gcups, 4),
            }
        )

    for length, count, reps in configs:
        queries, targets, cells = _generate_dna_dataset(length, count, seed=20261205 + length)
        q_strs = [q.decode("ascii") for q in queries]
        t_strs = [t.decode("ascii") for t in targets]

        # 1. Myers NW Distance vs Edlib NW Distance
        dt_ed_nw = _time_fn(
            lambda: [edlib.align(queries[i], targets[i], mode="NW", task="distance") for i in range(count)],
            reps,
        )
        dt_la_nw_1 = _time_fn(
            lambda: align_batch(queries, targets, mode="NW", task="distance", threads=1),
            reps,
        )
        dt_la_nw_mt = _time_fn(
            lambda: align_batch(queries, targets, mode="NW", task="distance", threads=mt_threads),
            reps,
        )
        report("Myers NW (distance)", length, "Edlib (1T)", count, cells, dt_ed_nw)
        report("Myers NW (distance)", length, "LeanAlign batch (1T)", count, cells, dt_la_nw_1)
        report("Myers NW (distance)", length, f"LeanAlign batch ({mt_threads}T)", count, cells, dt_la_nw_mt)

        # 2. Myers HW Infix Semi-Global Distance vs Edlib HW Distance
        dt_ed_hw = _time_fn(
            lambda: [edlib.align(queries[i], targets[i], mode="HW", task="distance") for i in range(count)],
            reps,
        )
        dt_la_hw_1 = _time_fn(
            lambda: align_batch(queries, targets, mode="HW", task="distance", threads=1),
            reps,
        )
        dt_la_hw_mt = _time_fn(
            lambda: align_batch(queries, targets, mode="HW", task="distance", threads=mt_threads),
            reps,
        )
        report("Myers HW (distance)", length, "Edlib (1T)", count, cells, dt_ed_hw)
        report("Myers HW (distance)", length, "LeanAlign batch (1T)", count, cells, dt_la_hw_1)
        report("Myers HW (distance)", length, f"LeanAlign batch ({mt_threads}T)", count, cells, dt_la_hw_mt)

        # 3. Myers NW Verified CIGAR Path vs Edlib NW Path
        path_count = min(count, 400 if length <= 1000 else 8)
        path_q = queries[:path_count]
        path_t = targets[:path_count]
        path_cells = sum(len(path_q[i]) * len(path_t[i]) for i in range(path_count))
        dt_ed_path = _time_fn(
            lambda: [edlib.align(path_q[i], path_t[i], mode="NW", task="path") for i in range(path_count)],
            reps,
        )
        dt_la_path_1 = _time_fn(
            lambda: align_batch(path_q, path_t, mode="NW", task="path", threads=1),
            reps,
        )
        dt_la_path_mt = _time_fn(
            lambda: align_batch(path_q, path_t, mode="NW", task="path", threads=mt_threads),
            reps,
        )
        report("Myers NW (verified CIGAR)", length, "Edlib (1T)", path_count, path_cells, dt_ed_path)
        report("Myers NW (verified CIGAR)", length, "LeanAlign batch (1T)", path_count, path_cells, dt_la_path_1)
        report(
            "Myers NW (verified CIGAR)",
            length,
            f"LeanAlign batch ({mt_threads}T)",
            path_count,
            path_cells,
            dt_la_path_mt,
        )

        # 4. Gotoh SW Local Score (Narrow-Lane 8/16-bit Striped SIMD) vs Parasail sw_striped_sat
        sw_count = count if length < 10000 else 16
        sw_q = queries[:sw_count]
        sw_t = targets[:sw_count]
        sw_qs = q_strs[:sw_count]
        sw_ts = t_strs[:sw_count]
        sw_cells = sum(len(sw_q[i]) * len(sw_t[i]) for i in range(sw_count))

        dt_pa_sw = _time_fn(
            lambda: [parasail.sw_striped_sat(sw_qs[i], sw_ts[i], 6, 2, p_dna_mat) for i in range(sw_count)],
            reps,
        )
        dt_la_sw_1 = _time_fn(
            lambda: align_batch(
                sw_q,
                sw_t,
                mode="SW",
                task="distance",
                match_score=2,
                mismatch_penalty=4,
                gap_open=4,
                gap_extend=2,
                threads=1,
            ),
            reps,
        )
        dt_la_sw_mt = _time_fn(
            lambda: align_batch(
                sw_q,
                sw_t,
                mode="SW",
                task="distance",
                match_score=2,
                mismatch_penalty=4,
                gap_open=4,
                gap_extend=2,
                threads=mt_threads,
            ),
            reps,
        )
        report("Gotoh SW DNA (score)", length, "Parasail striped_sat(1T)", sw_count, sw_cells, dt_pa_sw)
        report("Gotoh SW DNA (score)", length, "LeanAlign batch (1T)", sw_count, sw_cells, dt_la_sw_1)
        report("Gotoh SW DNA (score)", length, f"LeanAlign batch ({mt_threads}T)", sw_count, sw_cells, dt_la_sw_mt)

        # 5. Gotoh NW Global Score (Anti-Diagonal Wavefront SIMD) vs Parasail nw_striped_32
        dt_pa_nw = _time_fn(
            lambda: [parasail.nw_striped_32(sw_qs[i], sw_ts[i], 6, 2, p_dna_mat) for i in range(sw_count)],
            reps,
        )
        dt_la_gnw_1 = _time_fn(
            lambda: align_batch(
                sw_q,
                sw_t,
                mode="NW",
                task="distance",
                match_score=2,
                mismatch_penalty=4,
                gap_open=4,
                gap_extend=2,
                threads=1,
            ),
            reps,
        )
        dt_la_gnw_mt = _time_fn(
            lambda: align_batch(
                sw_q,
                sw_t,
                mode="NW",
                task="distance",
                match_score=2,
                mismatch_penalty=4,
                gap_open=4,
                gap_extend=2,
                threads=mt_threads,
            ),
            reps,
        )
        report("Gotoh NW DNA (score)", length, "Parasail striped_32 (1T)", sw_count, sw_cells, dt_pa_nw)
        report("Gotoh NW DNA (score)", length, "LeanAlign batch (1T)", sw_count, sw_cells, dt_la_gnw_1)
        report("Gotoh NW DNA (score)", length, f"LeanAlign batch ({mt_threads}T)", sw_count, sw_cells, dt_la_gnw_mt)

        # 6. Protein BLOSUM62 SW Local Score (150 aa & 1,000 aa)
        if length <= 1000:
            pq, pt, pcells = _generate_protein_dataset(length, sw_count, seed=20261299 + length)
            pqs = [x.decode("ascii") for x in pq]
            pts = [x.decode("ascii") for x in pt]
            dt_pa_prot = _time_fn(
                lambda: [
                    parasail.sw_striped_sat(pqs[i], pts[i], 11, 1, parasail.blosum62)
                    for i in range(sw_count)
                ],
                reps,
            )
            dt_la_prot_1 = _time_fn(
                lambda: align_batch(
                    pq, pt, mode="SW", task="distance", matrix=BLOSUM62, gap_open=10, gap_extend=1, threads=1
                ),
                reps,
            )
            dt_la_prot_mt = _time_fn(
                lambda: align_batch(
                    pq,
                    pt,
                    mode="SW",
                    task="distance",
                    matrix=BLOSUM62,
                    gap_open=10,
                    gap_extend=1,
                    threads=mt_threads,
                ),
                reps,
            )
            report("Gotoh SW BLOSUM62 (score)", length, "Parasail striped_sat(1T)", sw_count, pcells, dt_pa_prot)
            report("Gotoh SW BLOSUM62 (score)", length, "LeanAlign batch (1T)", sw_count, pcells, dt_la_prot_1)
            report(
                "Gotoh SW BLOSUM62 (score)",
                length,
                f"LeanAlign batch ({mt_threads}T)",
                sw_count,
                pcells,
                dt_la_prot_mt,
            )

        print("-" * 108)

    out_path = Path(__file__).resolve().parent / "latest_results.json"
    out_path.write_text(
        json.dumps(
            {
                "version": version(),
                "simd_isa": simd_isa(),
                "mt_threads": mt_threads,
                "results": records,
            },
            indent=2,
        )
        + "\n",
        encoding="utf-8",
    )
    print(f"Saved JSON benchmark summary to {out_path}")


if __name__ == "__main__":
    main()
