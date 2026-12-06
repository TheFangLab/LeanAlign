"""Gate 4 Long-Read Throughput & Memory Benchmark (`1,000 bp`, `10,000 bp`, `100,000 bp`
across `1%` PacBio HiFi, `5%` ONT, and `15%` divergence) comparing:
  Track 1 (Edit Distance & CIGAR):
    - LeanAlign M4 Ukkonen Banded Myers (`k=-1` & `k=2d`) + Hirschberg Linear-Space Traceback
    - Native `Edlib` (`edlib.align`, `k=-1` & `k=2d`, `distance` & `path`)
  Track 2 (Gap-Affine Global Alignment & CIGAR, `M=2, X=4, O=4, E=2`):
    - LeanAlign M4 Exact WFA (`SCORE`) & Linear-Space BiWFA (`PATH`)
    - LeanAlign M3 Gotoh AVX2 (`SCORE` & `PATH`)
    - Native `WFA2-lib` (`pywfa.WavefrontAligner`, `scope='score'` & `memory_mode='biwfa'`)
    - Native `Parasail` (`parasail.nw_scan_32` & `nw_trace_scan_32`)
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
import pywfa

from leanalign import AffineScoring, align, simd_isa, version


def _mutate_dna(rng: random.Random, seq: bytes, rate: float) -> bytes:
    alpha = b"ACGT"
    out = bytearray()
    for b in seq:
        r = rng.random()
        if r < rate * 0.50:
            rep = alpha[rng.randrange(4)]
            if rep == b:
                rep = ord("T") if b != ord("T") else ord("G")
            out.append(rep)
        elif r < rate * 0.80:
            ins_len = 1 if rng.random() < 0.7 else 2
            for _ in range(ins_len):
                out.append(alpha[rng.randrange(4)])
            out.append(b)
        elif r < rate:
            continue
        else:
            out.append(b)
    if not out:
        out.append(ord("A"))
    return bytes(out)


def _make_pairs(length: int, rate: float, count: int, seed: int) -> tuple[list[bytes], list[bytes]]:
    rng = random.Random(seed)
    alpha = b"ACGT"
    qs: list[bytes] = []
    ts: list[bytes] = []
    for _ in range(count):
        q = bytes(rng.choices(alpha, k=length))
        t = _mutate_dna(rng, q, rate)
        qs.append(q)
        ts.append(t)
    return qs, ts


def _best_time(fn: Callable[[], None], repeats: int) -> float:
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
    print(f"LeanAlign M4 Cross-Library Long-Read Benchmark | version={version()} | simd_isa={simd_isa()}")
    print("=" * 106)
    print(f"{'Track':<10} | {'Len':>7} | {'Div':>4} | {'Task':<5} | {'Engine':<28} | {'Latency (ms)':>13} | {'Pairs/s':>10}")
    print("-" * 106)

    scoring = AffineScoring(match_score=2, mismatch_penalty=4, gap_open=4, gap_extend=2)
    p_mat = parasail.matrix_create("ACGT", 2, -4)
    p_open = scoring.gap_open + scoring.gap_extend
    p_ext = scoring.gap_extend

    wfa2_score = pywfa.WavefrontAligner(
        scope="score",
        memory_mode="low",
        distance="affine",
        match=-scoring.match_score,
        mismatch=scoring.mismatch_penalty,
        gap_opening=scoring.gap_open,
        gap_extension=scoring.gap_extend,
    )
    wfa2_biwfa = pywfa.WavefrontAligner(
        scope="full",
        memory_mode="biwfa",
        distance="affine",
        match=-scoring.match_score,
        mismatch=scoring.mismatch_penalty,
        gap_opening=scoring.gap_open,
        gap_extension=scoring.gap_extend,
    )

    configs = [
        (1000, 40, 2),
        (10000, 8, 2),
        (100000, 1, 1),
    ]
    divs = [
        (1, 0.01),
        (5, 0.05),
        (15, 0.15),
    ]

    records: list[dict[str, object]] = []

    def rec(track: str, length: int, div_pct: int, task_lbl: str, engine: str, count: int, dt: float) -> None:
        lat_ms = (dt * 1000.0) / count
        pps = count / dt if dt > 0 else 0.0
        print(
            f"{track:<10} | {length:>7} | {div_pct:>3}% | {task_lbl:<5} | "
            f"{engine:<28} | {lat_ms:>13.3f} | {pps:>10.2f}"
        )
        records.append(
            {
                "track": track,
                "length": length,
                "div_pct": div_pct,
                "task": task_lbl,
                "engine": engine,
                "latency_ms": round(lat_ms, 4),
                "pairs_per_sec": round(pps, 2),
            }
        )

    for length, count, repeats in configs:
        for div_pct, rate in divs:
            qs, ts = _make_pairs(length, rate, count, seed=20261206 ^ (length * 31 + div_pct))
            qs_str = [q.decode("ascii") for q in qs]
            ts_str = [t.decode("ascii") for t in ts]
            k_bound = int(length * rate * 2.0) + 32

            # ---- Track 1: Edit Distance & CIGAR ----
            dt = _best_time(
                lambda: [align(q, t, mode="NW", task="distance") for q, t in zip(qs, ts)],
                repeats,
            )
            rec("EditDist", length, div_pct, "SCORE", "LeanAlign M4 Myers (k=-1)", count, dt)

            dt = _best_time(
                lambda: [align(q, t, mode="NW", task="distance", k=k_bound) for q, t in zip(qs, ts)],
                repeats,
            )
            rec("EditDist", length, div_pct, "SCORE", "LeanAlign M4 Myers (k=2d)", count, dt)

            dt = _best_time(
                lambda: [edlib.align(q, t, mode="NW", task="distance") for q, t in zip(qs, ts)],
                repeats,
            )
            rec("EditDist", length, div_pct, "SCORE", "Edlib (k=-1)", count, dt)

            dt = _best_time(
                lambda: [edlib.align(q, t, mode="NW", task="distance", k=k_bound) for q, t in zip(qs, ts)],
                repeats,
            )
            rec("EditDist", length, div_pct, "SCORE", "Edlib (k=2d)", count, dt)

            dt = _best_time(
                lambda: [align(q, t, mode="NW", task="path") for q, t in zip(qs, ts)],
                repeats,
            )
            rec("EditDist", length, div_pct, "PATH", "LeanAlign M4 Hirschberg", count, dt)

            dt = _best_time(
                lambda: [edlib.align(q, t, mode="NW", task="path") for q, t in zip(qs, ts)],
                repeats,
            )
            rec("EditDist", length, div_pct, "PATH", "Edlib Hirschberg", count, dt)

            # ---- Track 2: Gap-Affine WFA / BiWFA vs WFA2-lib / Gotoh / Parasail ----
            dt = _best_time(
                lambda: [align(q, t, mode="NW", task="distance", scoring=scoring, backend="wfa") for q, t in zip(qs, ts)],
                repeats,
            )
            rec("GapAffine", length, div_pct, "SCORE", "LeanAlign M4 Exact WFA", count, dt)

            dt = _best_time(
                lambda: [wfa2_score.wavefront_align(qs_str[i], ts_str[i]) for i in range(count)],
                repeats,
            )
            rec("GapAffine", length, div_pct, "SCORE", "WFA2-lib (pywfa score)", count, dt)

            if length <= 10000 or div_pct == 1:
                dt = _best_time(
                    lambda: [align(q, t, mode="NW", task="distance", scoring=scoring, backend="gotoh") for q, t in zip(qs, ts)],
                    1 if length == 100000 else repeats,
                )
                rec("GapAffine", length, div_pct, "SCORE", "LeanAlign M3 Gotoh AVX2", count, dt)

            if length <= 10000:
                dt = _best_time(
                    lambda: [parasail.nw_scan_32(qs_str[i], ts_str[i], p_open, p_ext, p_mat) for i in range(count)],
                    repeats,
                )
                rec("GapAffine", length, div_pct, "SCORE", "Parasail nw_scan_32", count, dt)

            dt = _best_time(
                lambda: [align(q, t, mode="NW", task="path", scoring=scoring, backend="wfa") for q, t in zip(qs, ts)],
                repeats,
            )
            rec("GapAffine", length, div_pct, "PATH", "LeanAlign M4 BiWFA", count, dt)

            dt = _best_time(
                lambda: [wfa2_biwfa.wavefront_align(qs_str[i], ts_str[i]) for i in range(count)],
                repeats,
            )
            rec("GapAffine", length, div_pct, "PATH", "WFA2-lib (pywfa BiWFA)", count, dt)

            if length <= 10000:
                dt = _best_time(
                    lambda: [parasail.nw_trace_scan_32(qs_str[i], ts_str[i], p_open, p_ext, p_mat) for i in range(count)],
                    1 if length == 10000 else repeats,
                )
                rec("GapAffine", length, div_pct, "PATH", "Parasail nw_trace_scan_32", count, dt)

    out_dir = Path(__file__).resolve().parent.parent / ".cache"
    out_dir.mkdir(parents=True, exist_ok=True)
    out_json = out_dir / "bench_m4_results.json"
    out_json.write_text(json.dumps(records, indent=2), encoding="utf-8")
    print("=" * 106)
    print(f"Saved JSON benchmark results to {out_json}")


if __name__ == "__main__":
    main()
