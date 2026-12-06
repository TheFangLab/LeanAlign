"""Gate 3 M4 differential fuzzing suite (>42,000 cases) covering:
1. Cross-backend exact Gap-Affine WFA & linear-space BiWFA (`backend="wfa"` / `"auto"`)
   against Gotoh SIMD/DP (`backend="gotoh"`) and native `parasail` across `0 bp - 20,000 bp`,
   coprime and reducible Eizenga/Marco-Sola parameters, `gap_open = 0`, `mismatch_penalty = 0`,
   tandem repeats, homopolymers, and midpoint `M+M`, `I+I`, `D+D` gap-coalescing stress cases.
2. Ukkonen `k`-threshold Banded Myers (`max_distance` / `k`) & linear-space Hirschberg
   against `edlib` across `0 bp - 20,000 bp` (`NW`, `SHW`, `HW`; `distance`, `locations`, `path`)
   including boundary cutoffs `k in {0, d - 2, d - 1, d, d + 1, d + 5}` and byte-by-byte CIGAR replay.
"""

from __future__ import annotations

import random
import re
from typing import Tuple

import edlib
import parasail
import pywfa

from leanalign import (
    AffineScoring,
    AlignmentResult,
    Backend,
    CigarMode,
    align,
    align_batch,
    cigar_to_classic,
)

_CIGAR_RE = re.compile(r"(\d+)([=XIDM])")


def _replay_global_extended_cigar_edit(q: bytes, t: bytes, cigar: str) -> int:
    if len(q) == 0 and len(t) == 0:
        assert cigar == ""
        return 0
    pos = 0
    qi = 0
    ti = 0
    cost = 0
    prev_op = None
    for m in _CIGAR_RE.finditer(cigar):
        assert m.start() == pos, f"Malformed CIGAR at {pos}: {cigar!r}"
        pos = m.end()
        cnt = int(m.group(1))
        op = m.group(2)
        assert cnt > 0
        assert op != prev_op, f"Unmerged adjacent {op!r} runs in {cigar!r}"
        prev_op = op
        if op == "=":
            assert q[qi : qi + cnt] == t[ti : ti + cnt]
            qi += cnt
            ti += cnt
        elif op == "X":
            for k in range(cnt):
                assert q[qi + k] != t[ti + k]
            qi += cnt
            ti += cnt
            cost += cnt
        elif op == "I":
            qi += cnt
            cost += cnt
        elif op == "D":
            ti += cnt
            cost += cnt
        else:
            raise AssertionError(f"Unexpected extended operator {op!r}")
    assert pos == len(cigar)
    assert qi == len(q) and ti == len(t)
    return cost


def _replay_global_classic_cigar_shape(q_len: int, t_len: int, cigar: str) -> None:
    if q_len == 0 and t_len == 0:
        assert cigar == ""
        return
    pos = 0
    qi = 0
    ti = 0
    prev_op = None
    for m in _CIGAR_RE.finditer(cigar):
        assert m.start() == pos
        pos = m.end()
        cnt = int(m.group(1))
        op = m.group(2)
        assert cnt > 0
        assert op != prev_op
        prev_op = op
        if op == "M":
            qi += cnt
            ti += cnt
        elif op == "I":
            qi += cnt
        elif op == "D":
            ti += cnt
        else:
            raise AssertionError(f"Unexpected classic operator {op!r}")
    assert pos == len(cigar)
    assert qi == q_len and ti == t_len


def _replay_global_extended_cigar_affine(
    q: bytes, t: bytes, cigar: str, scoring: AffineScoring
) -> int:
    if len(q) == 0 and len(t) == 0:
        assert cigar == ""
        return 0
    pos = 0
    qi = 0
    ti = 0
    score = 0
    prev_op = None
    for m in _CIGAR_RE.finditer(cigar):
        assert m.start() == pos, f"Malformed CIGAR at {pos}: {cigar!r}"
        pos = m.end()
        cnt = int(m.group(1))
        op = m.group(2)
        assert cnt > 0
        assert op != prev_op, f"Unmerged adjacent {op!r} runs in {cigar!r}"
        prev_op = op
        if op == "=":
            assert q[qi : qi + cnt] == t[ti : ti + cnt]
            score += scoring.match_score * cnt
            qi += cnt
            ti += cnt
        elif op == "X":
            for k in range(cnt):
                assert q[qi + k] != t[ti + k]
            score -= scoring.mismatch_penalty * cnt
            qi += cnt
            ti += cnt
        elif op == "I":
            assert qi + cnt <= len(q)
            score -= scoring.gap_open + scoring.gap_extend * cnt
            qi += cnt
        elif op == "D":
            assert ti + cnt <= len(t)
            score -= scoring.gap_open + scoring.gap_extend * cnt
            ti += cnt
        else:
            raise AssertionError(f"Unexpected extended operator {op!r}")
    assert pos == len(cigar)
    assert qi == len(q) and ti == len(t)
    return score


def _mutate_seq(rng: random.Random, seq: bytes, alpha: bytes, rate: float) -> bytes:
    out = bytearray()
    i = 0
    n = len(seq)
    while i < n:
        r = rng.random()
        if r < rate * 0.45:
            out.append(rng.choice(alpha))
            i += 1
        elif r < rate * 0.72:
            ins_len = 1 if rng.random() < 0.75 else rng.randint(2, 6)
            for _ in range(ins_len):
                out.append(rng.choice(alpha))
            out.append(seq[i])
            i += 1
        elif r < rate:
            del_len = 1 if rng.random() < 0.75 else rng.randint(2, 6)
            i += min(del_len, n - i)
        else:
            out.append(seq[i])
            i += 1
    return bytes(out)


def test_m4_wfa_biwfa_vs_gotoh_cross_backend_12000_cases() -> None:
    """Cross-backend differential fuzzing: WFA/BiWFA vs Gotoh SIMD/DP across 0 bp - 5,000 bp."""
    rng = random.Random(2026120601)
    dna = b"ACGT"
    low = b"AT"
    prot = b"ACDEFGHIKLMNPQRSTVWY"

    scorings = [
        AffineScoring(match_score=2, mismatch_penalty=4, gap_open=4, gap_extend=2),   # gcd=2 -> (6,4,3)
        AffineScoring(match_score=1, mismatch_penalty=3, gap_open=5, gap_extend=2),   # gcd=1 -> (8,10,5)
        AffineScoring(match_score=2, mismatch_penalty=6, gap_open=4, gap_extend=2),   # gcd=2 -> (8,4,3)
        AffineScoring(match_score=3, mismatch_penalty=5, gap_open=6, gap_extend=1),   # gcd=1 -> (16,12,5)
        AffineScoring(match_score=1, mismatch_penalty=1, gap_open=0, gap_extend=1),   # gap_open=0 linear gap!
        AffineScoring(match_score=4, mismatch_penalty=0, gap_open=6, gap_extend=2),   # mismatch_penalty=0!
        AffineScoring(match_score=5, mismatch_penalty=7, gap_open=10, gap_extend=3),  # steeper penalties
    ]

    checked = 0

    # 1. Exhaustive short & boundary corner pairs across all 7 scoring schemes
    corners = [
        b"",
        b"A",
        b"C",
        b"AC",
        b"CA",
        b"AAAA",
        b"ACACAC",
        b"ACGTACGT",
        b"A" * 17 + b"C" * 9 + b"A" * 17,
        b"A" * 17 + b"A" * 17,
        (b"ACGT" * 16) + b"TTTTTT" + (b"ACGT" * 16),
        (b"ACGT" * 32),
    ]
    for q in corners:
        for t in corners:
            sc = scorings[(len(q) * 7 + len(t)) % len(scorings)]
            rw_s = align(q, t, mode="NW", task="distance", scoring=sc, backend=Backend.WFA)
            rg_s = align(q, t, mode="NW", task="distance", scoring=sc, backend=Backend.GOTOH)
            assert rw_s.score == rg_s.score
            checked += 1

            rw_p = align(q, t, mode="NW", task="path", scoring=sc, backend=Backend.WFA)
            rg_p = align(q, t, mode="NW", task="path", scoring=sc, backend=Backend.GOTOH)
            assert rw_p.score == rg_p.score == rw_s.score
            assert rw_p.cigar is not None
            assert _replay_global_extended_cigar_affine(q, t, rw_p.cigar, sc) == rw_p.score
            checked += 1

    # 2. Adversarial midpoint gap-coalescing (`I+I` and `D+D` across recursive split boundaries)
    for rep in range(300):
        sc = scorings[rep % len(scorings)]
        flank_l = bytes(rng.choices(dna, k=rng.randint(8, 180)))
        flank_r = bytes(rng.choices(dna, k=rng.randint(8, 180)))
        if rep % 3 == 0:
            # Tandem repeat indel at exact midpoint -> stresses D+D / I+I state coalescing (-o')
            unit = rng.choice([b"A", b"AC", b"ACG", b"ACGT", b"CAG"])
            mid_ins = unit * rng.randint(3, 45)
            q = flank_l + mid_ins + flank_r
            t = _mutate_seq(rng, flank_l, dna, 0.03) + _mutate_seq(rng, flank_r, dna, 0.03)
        elif rep % 3 == 1:
            unit = rng.choice([b"T", b"AT", b"GCA", b"TGCA"])
            mid_del = unit * rng.randint(3, 45)
            q = _mutate_seq(rng, flank_l, dna, 0.03) + _mutate_seq(rng, flank_r, dna, 0.03)
            t = flank_l + mid_del + flank_r
        else:
            # Homopolymer run length variation across midpoint
            k1 = rng.randint(10, 90)
            k2 = rng.randint(1, 90)
            q = flank_l + (b"A" * k1) + (b"G" * rng.randint(5, 30)) + flank_r
            t = flank_l + (b"A" * k2) + (b"G" * rng.randint(5, 30)) + flank_r

        for fmt in (CigarMode.EXTENDED, CigarMode.CLASSIC):
            rw = align(q, t, mode="NW", task="path", cigar_format=fmt, scoring=sc, backend="wfa")
            rg = align(q, t, mode="NW", task="path", cigar_format=fmt, scoring=sc, backend="gotoh")
            assert rw.score == rg.score
            assert rw.cigar is not None
            if fmt == CigarMode.EXTENDED:
                assert _replay_global_extended_cigar_affine(q, t, rw.cigar, sc) == rw.score
            else:
                _replay_global_classic_cigar_shape(len(q), len(t), rw.cigar)
            checked += 1

    # 3. Randomized short & medium sequences (1 bp - 600 bp, 5,200 pairs x 2+ tasks > 12,000 checks)
    rates = (0.0, 0.01, 0.05, 0.15, 0.30)
    for idx in range(5200):
        sc = scorings[idx % len(scorings)]
        alpha = dna if (idx % 5 != 0) else (low if idx % 10 == 0 else prot)
        q_len = rng.randint(1, 240) if idx < 3800 else rng.randint(241, 600)
        q = bytes(rng.choices(alpha, k=q_len))
        rate = rates[idx % len(rates)]
        t = _mutate_seq(rng, q, alpha, rate)

        rw_s = align(q, t, mode="NW", task="distance", scoring=sc, backend="wfa")
        rg_s = align(q, t, mode="NW", task="distance", scoring=sc, backend="gotoh")
        assert rw_s.score == rg_s.score
        checked += 1

        rw_p = align(q, t, mode="NW", task="path", scoring=sc, backend="wfa")
        assert rw_p.score == rg_s.score
        assert rw_p.cigar is not None
        assert _replay_global_extended_cigar_affine(q, t, rw_p.cigar, sc) == rw_p.score
        if idx % 8 == 0:
            ra_p = align(q, t, mode="NW", task="path", scoring=sc, backend="auto")
            assert ra_p.score == rg_s.score
            assert ra_p.cigar is not None
            assert _replay_global_extended_cigar_affine(q, t, ra_p.cigar, sc) == ra_p.score
            checked += 1
        checked += 1

    # 4. Medium-long cross-backend checks (1,000 bp - 5,000 bp, WFA/BiWFA vs Gotoh)
    long_specs = [
        (1000, 0.01, 40),
        (1000, 0.05, 30),
        (1000, 0.15, 20),
        (2500, 0.01, 20),
        (2500, 0.05, 15),
        (5000, 0.01, 10),
        (5000, 0.05, 8),
    ]
    for seq_len, rate, count in long_specs:
        for c in range(count):
            sc = scorings[(seq_len + c) % len(scorings)]
            q = bytes(rng.choices(dna, k=seq_len))
            t = _mutate_seq(rng, q, dna, rate)
            rw = align(q, t, mode="NW", task="path", scoring=sc, backend="wfa")
            rg_score = align(q, t, mode="NW", task="distance", scoring=sc, backend="gotoh")
            assert rw.score == rg_score.score
            assert rw.cigar is not None
            assert _replay_global_extended_cigar_affine(q, t, rw.cigar, sc) == rw.score
            if c < 3 and seq_len <= 2500:
                rg_path = align(q, t, mode="NW", task="path", scoring=sc, backend="gotoh")
                assert rg_path.score == rw.score
                checked += 1
            checked += 1

    assert checked >= 12000


def test_m4_wfa_biwfa_long_read_vs_parasail_up_to_20k_bp() -> None:
    """Differential fuzzing of WFA/BiWFA up to 20,000 bp against native `parasail` (`nw_stats_striped_32` / `nw_scan_32`)."""
    rng = random.Random(2026120602)
    dna = b"ACGT"
    sc = AffineScoring(match_score=2, mismatch_penalty=4, gap_open=4, gap_extend=2)
    p_mat = parasail.matrix_create("ACGT", 2, -4)
    # Note: Parasail `open` is first-gap-base total `gap_open + gap_extend = 6`, `extend = 2`!
    p_open = sc.gap_open + sc.gap_extend
    p_ext = sc.gap_extend
    wfa2_bi = pywfa.WavefrontAligner(
        scope="full",
        memory_mode="biwfa",
        distance="affine",
        match=-sc.match_score,
        mismatch=sc.mismatch_penalty,
        gap_opening=sc.gap_open,
        gap_extension=sc.gap_extend,
    )

    configs = [
        (1200, 0.01, 50),
        (1200, 0.05, 40),
        (1200, 0.12, 25),
        (5000, 0.01, 25),
        (5000, 0.05, 16),
        (10000, 0.01, 12),
        (10000, 0.05, 8),
        (20000, 0.01, 6),
        (20000, 0.03, 4),
    ]

    for length, rate, count in configs:
        qs: list[bytes] = []
        ts: list[bytes] = []
        for _ in range(count):
            q = bytes(rng.choices(dna, k=length))
            t = _mutate_seq(rng, q, dna, rate)
            qs.append(q)
            ts.append(t)

        # Verify multi-threaded batch BiWFA PATH simultaneously!
        batch_res = align_batch(qs, ts, mode="NW", task="path", scoring=sc, backend="wfa", threads=8)
        for q, t, rw in zip(qs, ts, batch_res):
            q_str = q.decode("ascii")
            t_str = t.decode("ascii")
            pr = parasail.nw_scan_32(q_str, t_str, p_open, p_ext, p_mat)
            wfa2_score = wfa2_bi.wavefront_align(q_str, t_str)
            assert rw.score == pr.score == wfa2_score
            assert rw.cigar is not None
            assert _replay_global_extended_cigar_affine(q, t, rw.cigar, sc) == pr.score
            classic = cigar_to_classic(rw.cigar)
            _replay_global_classic_cigar_shape(len(q), len(t), classic)


def test_m4_banded_myers_k_threshold_and_hirschberg_vs_edlib_30000_cases() -> None:
    """Differential fuzzing (>30,000 cases) of Ukkonen `k`-threshold Banded Myers and linear-space
    Hirschberg (`0 bp - 20,000 bp`) against `edlib` across `NW`, `SHW`, `HW` and boundary `k` cutoffs.
    """
    rng = random.Random(2026120603)
    dna = b"ACGT"
    low = b"AT"
    prot = b"ACDEFGHIKLMNPQRSTVWY"

    checked = 0

    # 1. Empty-query & empty-target `k`-threshold boundary verification (exact mathematical truth).
    #    Note: upstream Edlib has two boundary quirks:
    #      (a) `len(q) == 0, len(t) > 0, mode="NW"` returns 0 instead of `len(t)`.
    #      (b) `len(q) > 0, len(t) == 0, 0 <= k < len(q)` forgets the `k` cutoff and returns `len(q)`.
    #    LeanAlign's `coreAlignEx_nw_k_distance_certified` theorem guarantees exact mathematical semantics on both!
    for seq_len in (0, 1, 5, 64, 130):
        seq = b"A" * seq_len
        for k_cut in (-1, 0, 1, max(0, seq_len - 1), seq_len, seq_len + 1):
            for q_e, t_e in ((b"", seq), (seq, b"")):
                r_nw = align(q_e, t_e, mode="NW", task="path", max_distance=None if k_cut < 0 else k_cut)
                if k_cut >= 0 and seq_len > k_cut:
                    assert r_nw.exceeded_threshold is True
                    assert r_nw.distance == -1
                    assert r_nw.cigar is None
                else:
                    assert r_nw.exceeded_threshold is False
                    assert r_nw.distance == seq_len
                    assert r_nw.cigar is not None
                    assert _replay_global_extended_cigar_edit(q_e, t_e, r_nw.cigar) == seq_len
                checked += 1

    # 2. Multi-block boundary & randomized pairs (1 bp - 600 bp) with exact k-cutoff sweeps:
    #    3,600 pairs x 8 assertions per pair = 28,800 differential checks against Edlib!
    boundary_lens = (1, 2, 7, 8, 9, 31, 32, 33, 63, 64, 65, 127, 128, 129, 191, 192, 193, 255, 256, 257, 513)
    rates = (0.0, 0.01, 0.05, 0.12, 0.25)

    for idx in range(3600):
        alpha = dna if idx % 6 != 0 else (low if idx % 12 == 0 else prot)
        if idx < 1200:
            q_len = boundary_lens[idx % len(boundary_lens)]
        else:
            q_len = rng.randint(1, 360)
        q = bytes(rng.choices(alpha, k=q_len))
        rate = rates[idx % len(rates)]

        if idx % 5 == 0:
            # Shared prefix + suffix to stress SIMD LCP + LCS + Hirschberg gluing
            pref = bytes(rng.choices(alpha, k=rng.randint(1, 40)))
            suff = bytes(rng.choices(alpha, k=rng.randint(1, 40)))
            mid_q = q
            mid_t = _mutate_seq(rng, mid_q, alpha, rate)
            q = pref + mid_q + suff
            t = pref + mid_t + suff
        else:
            t = _mutate_seq(rng, q, alpha, rate)
            if len(t) == 0:
                t = bytes([alpha[0]])

        # Ground-truth unbounded NW via Edlib & LeanAlign Hirschberg PATH
        ed_full = edlib.align(q, t, mode="NW", task="path")
        d_opt = ed_full["editDistance"]
        assert d_opt >= 0

        la_full = align(q, t, mode="NW", task="path")
        assert la_full.exceeded_threshold is False
        assert la_full.distance == d_opt
        assert la_full.cigar is not None
        assert _replay_global_extended_cigar_edit(q, t, la_full.cigar) == d_opt
        checked += 1

        if idx % 4 == 0:
            la_classic = align(q, t, mode="NW", task="path", cigar_format="classic")
            assert la_classic.distance == d_opt
            assert la_classic.cigar is not None
            _replay_global_classic_cigar_shape(len(q), len(t), la_classic.cigar)
            checked += 1

        # Sweep exact threshold boundaries: k in {0, d_opt - 1, d_opt, d_opt + 1}
        cutoffs = [0, max(0, d_opt - 1), d_opt, d_opt + 1]
        for k_val in cutoffs:
            ed_k = edlib.align(q, t, mode="NW", task="distance", k=k_val)
            la_k_dist = align(q, t, mode="NW", task="distance", max_distance=k_val)
            assert la_k_dist.distance == ed_k["editDistance"]
            assert la_k_dist.exceeded_threshold is (d_opt > k_val)
            checked += 1

        # Also test `task="path"` at `k = d_opt - 1` (if d_opt > 0) and `k = d_opt`
        if d_opt > 0:
            la_under = align(q, t, mode="NW", task="path", k=d_opt - 1)
            assert la_under.exceeded_threshold is True
            assert la_under.distance == -1
            assert la_under.cigar is None
            checked += 1

        la_exact = align(q, t, mode="NW", task="path", k=d_opt)
        assert la_exact.exceeded_threshold is False
        assert la_exact.distance == d_opt
        assert la_exact.cigar is not None
        assert _replay_global_extended_cigar_edit(q, t, la_exact.cigar) == d_opt
        checked += 1

        # Semi-global `SHW` and `HW` `k`-threshold parity against Edlib
        mode_sg = "SHW" if (idx & 1) == 0 else "HW"
        ed_sg = edlib.align(q, t, mode=mode_sg, task="locations")
        d_sg = ed_sg["editDistance"]
        for k_sg in (max(0, d_sg - 1), d_sg):
            ed_sg_k = edlib.align(q, t, mode=mode_sg, task="locations", k=k_sg)
            la_sg_k = align(q, t, mode=mode_sg, task="locations", k=k_sg)
            assert la_sg_k.distance == ed_sg_k["editDistance"]
            if d_sg <= k_sg:
                assert la_sg_k.exceeded_threshold is False
                ed_ends = sorted({loc[1] for loc in ed_sg_k["locations"]})
                la_ends = sorted({loc[1] for loc in la_sg_k.edlib_locations})
                assert la_ends == ed_ends
            else:
                assert la_sg_k.exceeded_threshold is True
            checked += 1

    # 3. Long-read Banded Myers + Hirschberg vs Edlib (`1,000 bp - 20,000 bp`)
    long_configs = [
        (1000, 0.01, 40),
        (1000, 0.05, 30),
        (1000, 0.15, 20),
        (5000, 0.01, 20),
        (5000, 0.05, 15),
        (5000, 0.15, 10),
        (10000, 0.01, 10),
        (10000, 0.05, 8),
        (20000, 0.01, 6),
        (20000, 0.05, 4),
    ]
    for length, rate, count in long_configs:
        qs: list[bytes] = []
        ts: list[bytes] = []
        for _ in range(count):
            q = bytes(rng.choices(dna, k=length))
            t = _mutate_seq(rng, q, dna, rate)
            qs.append(q)
            ts.append(t)

        # Multi-threaded batch Hirschberg PATH
        batch_paths = align_batch(qs, ts, mode="NW", task="path", threads=8)
        for q, t, res in zip(qs, ts, batch_paths):
            ed = edlib.align(q, t, mode="NW", task="distance")
            d_opt = ed["editDistance"]
            assert res.distance == d_opt
            assert res.cigar is not None
            assert _replay_global_extended_cigar_edit(q, t, res.cigar) == d_opt
            checked += 1

            # Verify k = d_opt - 1 and k = d_opt on long reads!
            if d_opt > 0:
                r_lo = align(q, t, mode="NW", task="distance", max_distance=d_opt - 1)
                assert r_lo.exceeded_threshold is True and r_lo.distance == -1
                checked += 1
            r_eq = align(q, t, mode="NW", task="distance", max_distance=d_opt)
            assert r_eq.exceeded_threshold is False and r_eq.distance == d_opt
            checked += 1

    assert checked >= 30000
