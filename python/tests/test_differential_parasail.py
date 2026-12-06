"""Differential fuzzing suite (>16,000 cases) validating LeanAlign M2 Gotoh NW/SW/BLOSUM62
against `parasail` (`nw_trace_scan_32`, `sw_trace_scan_32`, `parasail.blosum62`) and an
independent byte-by-byte RLE CIGAR + coordinate + affine-score verifier.
"""

from __future__ import annotations

import random
import re
from typing import Callable

import parasail

from leanalign import (
    BLOSUM62,
    AffineScoring,
    AlignmentResult,
    SubstitutionMatrix,
    align,
    align_batch,
    cigar_to_classic,
)

_CIGAR_TOKEN_RE = re.compile(r"(\d+)([=XIDSM])")

_BLOSUM62_ALPHABET = b"ARNDCQEGHILKMFPSTWYVBZX*"
_BLOSUM62_ROWS: list[list[int]] = [
    [ 4, -1, -2, -2,  0, -1, -1,  0, -2, -1, -1, -1, -1, -2, -1,  1,  0, -3, -2,  0, -2, -1,  0, -4],
    [-1,  5,  0, -2, -3,  1,  0, -2,  0, -3, -2,  2, -1, -3, -2, -1, -1, -3, -2, -3, -1,  0, -1, -4],
    [-2,  0,  6,  1, -3,  0,  0,  0,  1, -3, -3,  0, -2, -3, -2,  1,  0, -4, -2, -3,  3,  0, -1, -4],
    [-2, -2,  1,  6, -3,  0,  2, -1, -1, -3, -4, -1, -3, -3, -1,  0, -1, -4, -3, -3,  4,  1, -1, -4],
    [ 0, -3, -3, -3,  9, -3, -4, -3, -3, -1, -1, -3, -1, -2, -3, -1, -1, -2, -2, -1, -3, -3, -2, -4],
    [-1,  1,  0,  0, -3,  5,  2, -2,  0, -3, -2,  1,  0, -3, -1,  0, -1, -2, -1, -2,  0,  3, -1, -4],
    [-1,  0,  0,  2, -4,  2,  5, -2,  0, -3, -3,  1, -2, -3, -1,  0, -1, -3, -2, -2,  1,  4, -1, -4],
    [ 0, -2,  0, -1, -3, -2, -2,  6, -2, -4, -4, -2, -3, -3, -2,  0, -2, -2, -3, -3, -1, -2, -1, -4],
    [-2,  0,  1, -1, -3,  0,  0, -2,  8, -3, -3, -1, -2, -1, -2, -1, -2, -2,  2, -3,  0,  0, -1, -4],
    [-1, -3, -3, -3, -1, -3, -3, -4, -3,  4,  2, -3,  1,  0, -3, -2, -1, -3, -1,  3, -3, -3, -1, -4],
    [-1, -2, -3, -4, -1, -2, -3, -4, -3,  2,  4, -2,  2,  0, -3, -2, -1, -2, -1,  1, -4, -3, -1, -4],
    [-1,  2,  0, -1, -3,  1,  1, -2, -1, -3, -2,  5, -1, -3, -1,  0, -1, -3, -2, -2,  0,  1, -1, -4],
    [-1, -1, -2, -3, -1,  0, -2, -3, -2,  1,  2, -1,  5,  0, -2, -1, -1, -1, -1,  1, -3, -1, -1, -4],
    [-2, -3, -3, -3, -2, -3, -3, -3, -1,  0,  0, -3,  0,  6, -4, -2, -2,  1,  3, -1, -3, -3, -1, -4],
    [-1, -2, -2, -1, -3, -1, -1, -2, -2, -3, -3, -1, -2, -4,  7, -1, -1, -4, -3, -2, -2, -1, -2, -4],
    [ 1, -1,  1,  0, -1,  0,  0,  0, -1, -2, -2,  0, -1, -2, -1,  4,  1, -3, -2, -2,  0,  0,  0, -4],
    [ 0, -1,  0, -1, -1, -1, -1, -2, -2, -1, -1, -1, -1, -2, -1,  1,  5, -2, -2,  0, -1, -1,  0, -4],
    [-3, -3, -4, -4, -2, -2, -3, -2, -2, -3, -2, -3, -1,  1, -4, -3, -2, 11,  2, -3, -4, -3, -2, -4],
    [-2, -2, -2, -3, -2, -1, -2, -3,  2, -1, -1, -2, -1,  3, -3, -2, -2,  2,  7, -1, -3, -2, -1, -4],
    [ 0, -3, -3, -3, -1, -2, -2, -3, -3,  3,  1, -2,  1, -1, -2, -2,  0, -3, -1,  4, -3, -2, -1, -4],
    [-2, -1,  3,  4, -3,  0,  1, -1,  0, -3, -4,  0, -3, -3, -2,  0, -1, -4, -3, -3,  4,  1, -1, -4],
    [-1,  0,  0,  1, -3,  3,  4, -2,  0, -3, -3,  1, -1, -3, -1,  0, -1, -3, -2, -2,  1,  4, -1, -4],
    [ 0, -1, -1, -1, -2, -1, -1, -1, -1, -1, -1, -1, -1, -1, -2,  0,  0, -2, -1, -1, -1, -1, -1, -4],
    [-4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4,  1],
]
_BLOSUM62_MAP: list[int] = [23] * 256
for _idx, _b in enumerate(_BLOSUM62_ALPHABET):
    _BLOSUM62_MAP[_b] = _idx
    if ord("A") <= _b <= ord("Z"):
        _BLOSUM62_MAP[_b + 32] = _idx


def _blosum62_sub(a: int, b: int) -> int:
    return _BLOSUM62_ROWS[_BLOSUM62_MAP[a]][_BLOSUM62_MAP[b]]


def _parse_rle_cigar(cigar: str) -> list[tuple[int, str]]:
    if cigar == "":
        return []
    runs: list[tuple[int, str]] = []
    pos = 0
    for m in _CIGAR_TOKEN_RE.finditer(cigar):
        assert m.start() == pos, f"Malformed CIGAR at offset {pos}: {cigar!r}"
        pos = m.end()
        cnt = int(m.group(1))
        op = m.group(2)
        assert cnt >= 1, f"Zero-length CIGAR run in {cigar!r}"
        if runs:
            assert runs[-1][1] != op, f"Unmerged adjacent {op!r} runs in {cigar!r}"
        runs.append((cnt, op))
    assert pos == len(cigar), f"Trailing unparsed characters in {cigar!r}"
    return runs


def verify_gotoh_alignment(
    q: bytes,
    t: bytes,
    res: AlignmentResult,
    *,
    is_local: bool,
    sub_fn: Callable[[int, int], int],
    gap_open: int,
    gap_extend: int,
    soft_clip: bool = True,
) -> None:
    """Independently replay Extended CIGAR byte-by-byte and assert coordinates and exact RLE affine score."""
    assert res.cigar is not None
    runs = _parse_rle_cigar(res.cigar)
    for _, op in runs:
        assert op in ("=", "X", "I", "D", "S")

    if not is_local:
        assert res.query_start == 0 and res.query_end == len(q)
        assert res.target_start == 0 and res.target_end == len(t)
        assert all(op != "S" for _, op in runs)
        core_runs = runs
    else:
        assert res.score >= 0
        assert 0 <= res.query_start <= res.query_end <= len(q)
        assert 0 <= res.target_start <= res.target_end <= len(t)
        if not soft_clip:
            assert all(op != "S" for _, op in runs)
            core_runs = runs
        elif len(runs) == 1 and runs[0][1] == "S":
            assert runs[0][0] == len(q)
            assert res.query_start == res.query_end
            assert res.target_start == res.target_end
            assert res.score == 0
            core_runs = []
        else:
            idx_lo = 0
            lead_s = 0
            if idx_lo < len(runs) and runs[idx_lo][1] == "S":
                lead_s = runs[idx_lo][0]
                idx_lo += 1
            idx_hi = len(runs)
            trail_s = 0
            if idx_hi > idx_lo and runs[idx_hi - 1][1] == "S":
                trail_s = runs[idx_hi - 1][0]
                idx_hi -= 1
            core_runs = runs[idx_lo:idx_hi]
            assert lead_s == res.query_start, (
                f"Leading S {lead_s} != query_start {res.query_start} ({res.cigar!r})"
            )
            assert trail_s == len(q) - res.query_end, (
                f"Trailing S {trail_s} != len(q)-query_end {len(q) - res.query_end} ({res.cigar!r})"
            )
            assert all(op != "S" for _, op in core_runs), f"Interior S in {res.cigar!r}"

    qi = res.query_start
    ti = res.target_start
    recomputed_score = 0
    for cnt, op in core_runs:
        if op == "=":
            for _ in range(cnt):
                assert qi < res.query_end and ti < res.target_end
                assert q[qi] == t[ti], f"'=' on mismatch {q[qi]} vs {t[ti]}"
                recomputed_score += sub_fn(q[qi], t[ti])
                qi += 1
                ti += 1
        elif op == "X":
            for _ in range(cnt):
                assert qi < res.query_end and ti < res.target_end
                assert q[qi] != t[ti], f"'X' on equal byte {q[qi]}"
                recomputed_score += sub_fn(q[qi], t[ti])
                qi += 1
                ti += 1
        elif op == "I":
            assert qi + cnt <= res.query_end
            recomputed_score -= gap_open + gap_extend * cnt
            qi += cnt
        elif op == "D":
            assert ti + cnt <= res.target_end
            recomputed_score -= gap_open + gap_extend * cnt
            ti += cnt

    assert qi == res.query_end, f"Core query replay ended at {qi}, expected {res.query_end}"
    assert ti == res.target_end, f"Core target replay ended at {ti}, expected {res.target_end}"
    assert recomputed_score == res.score, (
        f"Recomputed RLE score {recomputed_score} != res.score {res.score} (cigar={res.cigar!r})"
    )


def _mutate_dna(rng: random.Random, base: bytes, mut_rate: float) -> bytes:
    out = bytearray()
    alphabet = b"ACGT"
    i = 0
    while i < len(base):
        r = rng.random()
        if r < mut_rate * 0.45:
            out.append(alphabet[rng.randrange(4)])
            i += 1
        elif r < mut_rate * 0.72:
            indel_len = rng.randint(1, 6)
            for _ in range(indel_len):
                out.append(alphabet[rng.randrange(4)])
        elif r < mut_rate:
            i += rng.randint(1, 5)
        else:
            out.append(base[i])
            i += 1
    if not out:
        out.append(alphabet[rng.randrange(4)])
    return bytes(out)


def test_differential_parasail_dna_nw_6000() -> None:
    """6,000 random & adversarial DNA Global Gotoh (`NW`) cases against `parasail.nw_trace_scan_32`."""
    rng = random.Random(2026120501)
    alphabet = "ACGT"
    param_pool = [
        (2, 4, 4, 2),
        (1, 3, 5, 2),
        (2, 6, 0, 2),   # gap_open == 0 linear-gap / I<->D boundary stress
        (3, 2, 0, 1),   # gap_open == 0 with mismatch > 2*extend (forces direct I<->D!)
        (5, 4, 8, 1),
        (1, 1, 2, 1),
        (0, 3, 2, 1),   # match_score == 0
        (4, 7, 10, 3),
    ]
    p_matrices = {
        (m, x): parasail.matrix_create(alphabet, m, -x) for (m, x, _, _) in param_pool
    }

    for idx in range(6000):
        m_sc, x_pen, g_open, g_ext = param_pool[idx % len(param_pool)]
        open_p = g_open + g_ext
        ext_p = g_ext
        p_mat = p_matrices[(m_sc, x_pen)]

        if idx % 10 == 0:
            # Homopolymer & tandem repeat stress
            unit_q = "".join(rng.choice(alphabet) for _ in range(rng.randint(1, 4)))
            unit_t = "".join(rng.choice(alphabet) for _ in range(rng.randint(1, 4)))
            q_str = (unit_q * rng.randint(1, 20))[: rng.randint(1, 70)]
            t_str = (unit_t * rng.randint(1, 20))[: rng.randint(1, 70)]
        else:
            q_len = rng.randint(1, 110) if idx < 5500 else rng.randint(110, 180)
            q_bytes = bytes(rng.choice(b"ACGT") for _ in range(q_len))
            t_bytes = _mutate_dna(rng, q_bytes, rng.choice((0.05, 0.2, 0.45, 0.8)))
            q_str = q_bytes.decode("ascii")
            t_str = t_bytes.decode("ascii")

        p_res = parasail.nw_trace_scan_32(q_str, t_str, open_p, ext_p, p_mat)
        la_res = align(
            q_str,
            t_str,
            mode="NW",
            task="path",
            match_score=m_sc,
            mismatch_penalty=x_pen,
            gap_open=g_open,
            gap_extend=g_ext,
        )
        assert la_res.score == p_res.score, (
            f"NW mismatch at case {idx}: LeanAlign={la_res.score}, Parasail={p_res.score}"
        )
        verify_gotoh_alignment(
            q_str.encode("ascii"),
            t_str.encode("ascii"),
            la_res,
            is_local=False,
            sub_fn=lambda a, b, ms=m_sc, xp=x_pen: ms if a == b else -xp,
            gap_open=g_open,
            gap_extend=g_ext,
        )

        if idx % 20 == 0:
            dist_only = align(
                q_str,
                t_str,
                mode="NW",
                task="distance",
                match_score=m_sc,
                mismatch_penalty=x_pen,
                gap_open=g_open,
                gap_extend=g_ext,
            )
            assert dist_only.score == la_res.score
            classic_res = align(
                q_str,
                t_str,
                mode="NW",
                task="path",
                cigar_format="classic",
                match_score=m_sc,
                mismatch_penalty=x_pen,
                gap_open=g_open,
                gap_extend=g_ext,
            )
            assert la_res.cigar is not None
            assert classic_res.cigar == cigar_to_classic(la_res.cigar)


def test_differential_parasail_dna_sw_6000() -> None:
    """6,000 random & planted-island DNA Local Gotoh (`SW`) cases against `parasail.sw_trace_scan_32`."""
    rng = random.Random(2026120502)
    alphabet = "ACGT"
    param_pool = [
        (2, 4, 4, 2),
        (2, 5, 3, 1),
        (3, 6, 0, 2),   # gap_open == 0 in SW
        (4, 3, 0, 1),   # gap_open == 0 I<->D in SW
        (1, 4, 2, 1),
        (5, 8, 6, 2),
        (-1, 3, 2, 1),  # all-negative match_score -> forces score == 0!
        (3, 5, 8, 2),
    ]
    p_matrices = {
        (m, x): parasail.matrix_create(alphabet, m, -x) for (m, x, _, _) in param_pool
    }

    for idx in range(6000):
        m_sc, x_pen, g_open, g_ext = param_pool[idx % len(param_pool)]
        open_p = g_open + g_ext
        ext_p = g_ext
        p_mat = p_matrices[(m_sc, x_pen)]

        if idx % 3 == 0:
            # Planted homologous core flanked by divergent prefix/suffix (exercises 'S' soft-clips)
            core = bytes(rng.choice(b"ACGT") for _ in range(rng.randint(4, 40)))
            mut_core = _mutate_dna(rng, core, 0.15)
            q_bytes = (
                bytes(rng.choice(b"AC") for _ in range(rng.randint(0, 25)))
                + core
                + bytes(rng.choice(b"AC") for _ in range(rng.randint(0, 25)))
            )
            t_bytes = (
                bytes(rng.choice(b"GT") for _ in range(rng.randint(0, 25)))
                + mut_core
                + bytes(rng.choice(b"GT") for _ in range(rng.randint(0, 25)))
            )
        else:
            q_len = rng.randint(1, 110) if idx < 5500 else rng.randint(110, 170)
            t_len = rng.randint(1, 110) if idx < 5500 else rng.randint(110, 170)
            q_bytes = bytes(rng.choice(b"ACGT") for _ in range(q_len))
            t_bytes = bytes(rng.choice(b"ACGT") for _ in range(t_len))

        q_str = q_bytes.decode("ascii")
        t_str = t_bytes.decode("ascii")

        p_res = parasail.sw_trace_scan_32(q_str, t_str, open_p, ext_p, p_mat)
        la_res = align(
            q_bytes,
            t_bytes,
            mode="SW",
            task="path",
            match_score=m_sc,
            mismatch_penalty=x_pen,
            gap_open=g_open,
            gap_extend=g_ext,
        )
        assert la_res.score == p_res.score, (
            f"SW mismatch at case {idx}: LeanAlign={la_res.score}, Parasail={p_res.score}"
        )
        verify_gotoh_alignment(
            q_bytes,
            t_bytes,
            la_res,
            is_local=True,
            sub_fn=lambda a, b, ms=m_sc, xp=x_pen: ms if a == b else -xp,
            gap_open=g_open,
            gap_extend=g_ext,
            soft_clip=True,
        )

        if idx % 20 == 0:
            dist_res = align(
                q_bytes,
                t_bytes,
                mode="SW",
                task="distance",
                match_score=m_sc,
                mismatch_penalty=x_pen,
                gap_open=g_open,
                gap_extend=g_ext,
            )
            loc_res = align(
                q_bytes,
                t_bytes,
                mode="SW",
                task="locations",
                match_score=m_sc,
                mismatch_penalty=x_pen,
                gap_open=g_open,
                gap_extend=g_ext,
            )
            assert dist_res.score == la_res.score
            assert dist_res.cigar is None
            assert loc_res.score == la_res.score
            assert (loc_res.query_start, loc_res.query_end) == (la_res.query_start, la_res.query_end)
            assert (loc_res.target_start, loc_res.target_end) == (la_res.target_start, la_res.target_end)


def test_differential_parasail_blosum62_2200() -> None:
    """2,200 Protein `BLOSUM62` NW & SW cases (including mixed case, B/Z/X/*, and unmapped U/O/J)."""
    rng = random.Random(2026120503)
    aa_pool = "ARNDCQEGHILKMFPSTWYVBZX*arndcqeghilkmfpstwyvUOJ"
    gap_configs = [(10, 1), (11, 1), (7, 2), (0, 2), (4, 1)]

    for idx in range(1100):
        g_open, g_ext = gap_configs[idx % len(gap_configs)]
        open_p = g_open + g_ext
        ext_p = g_ext

        q_len = rng.randint(1, 95)
        t_len = rng.randint(1, 95)
        q_str = "".join(rng.choice(aa_pool) for _ in range(q_len))
        if idx % 2 == 0:
            # Related homolog with indels + substitutions
            chars = list(q_str)
            for k in range(len(chars)):
                if rng.random() < 0.25:
                    chars[k] = rng.choice(aa_pool)
            t_str = "".join(chars)
        else:
            t_str = "".join(rng.choice(aa_pool) for _ in range(t_len))

        q_b = q_str.encode("ascii")
        t_b = t_str.encode("ascii")

        # Global NW BLOSUM62
        p_nw = parasail.nw_trace_scan_32(q_str, t_str, open_p, ext_p, parasail.blosum62)
        la_nw = align(
            q_b, t_b, mode="NW", task="path", matrix=BLOSUM62, gap_open=g_open, gap_extend=g_ext
        )
        assert la_nw.score == p_nw.score
        verify_gotoh_alignment(
            q_b, t_b, la_nw, is_local=False, sub_fn=_blosum62_sub, gap_open=g_open, gap_extend=g_ext
        )

        # Local SW BLOSUM62
        p_sw = parasail.sw_trace_scan_32(q_str, t_str, open_p, ext_p, parasail.blosum62)
        la_sw = align(
            q_b, t_b, mode="SW", task="path", matrix="BLOSUM62", gap_open=g_open, gap_extend=g_ext
        )
        assert la_sw.score == p_sw.score
        verify_gotoh_alignment(
            q_b, t_b, la_sw, is_local=True, sub_fn=_blosum62_sub, gap_open=g_open, gap_extend=g_ext
        )


def test_differential_parasail_custom_matrix_1600() -> None:
    """1,600 Custom SubstitutionMatrix NW & SW cases (transition/transversion + asymmetric matrices)."""
    rng = random.Random(2026120504)
    # Transition-transversion + ambiguous 'N' matrix over "ACGTN"
    alpha = "ACGTN"
    rows = [
        [ 4, -5, -1, -5, -1],
        [-5,  4, -5, -1, -1],
        [-1, -5,  4, -5, -1],
        [-5, -1, -5,  4, -1],
        [-1, -1, -1, -1, -1],
    ]
    la_mat = SubstitutionMatrix.from_sequences(alpha, rows, default_score=-6, case_insensitive=False)
    p_mat = parasail.matrix_create(alpha, 4, -5)
    for r in range(5):
        for c in range(5):
            p_mat[r, c] = rows[r][c]

    alpha_map = {ord(ch): idx for idx, ch in enumerate(alpha)}

    def custom_sub(a: int, b: int) -> int:
        ia = alpha_map.get(a, -1)
        ib = alpha_map.get(b, -1)
        return -6 if (ia < 0 or ib < 0) else rows[ia][ib]

    for idx in range(800):
        g_open = rng.choice((0, 3, 5, 8))
        g_ext = rng.choice((1, 2, 3))
        q_str = "".join(rng.choice(alpha) for _ in range(rng.randint(1, 80)))
        t_str = "".join(rng.choice(alpha) for _ in range(rng.randint(1, 80)))
        q_b = q_str.encode("ascii")
        t_b = t_str.encode("ascii")

        p_nw = parasail.nw_trace_scan_32(q_str, t_str, g_open + g_ext, g_ext, p_mat)
        la_nw = align(
            q_b, t_b, mode="NW", task="path", matrix=la_mat, gap_open=g_open, gap_extend=g_ext
        )
        assert la_nw.score == p_nw.score
        verify_gotoh_alignment(
            q_b, t_b, la_nw, is_local=False, sub_fn=custom_sub, gap_open=g_open, gap_extend=g_ext
        )

        p_sw = parasail.sw_trace_scan_32(q_str, t_str, g_open + g_ext, g_ext, p_mat)
        la_sw = align(
            q_b, t_b, mode="SW", task="path", matrix=la_mat, gap_open=g_open, gap_extend=g_ext
        )
        assert la_sw.score == p_sw.score
        verify_gotoh_alignment(
            q_b, t_b, la_sw, is_local=True, sub_fn=custom_sub, gap_open=g_open, gap_extend=g_ext
        )


def test_gotoh_empty_and_boundary_invariants_400() -> None:
    """400 empty-string and boundary meta-theorem checks (where Parasail rejects empty inputs)."""
    for g_open in (0, 1, 4, 10):
        for g_ext in (0, 1, 2, 5):
            cfg = AffineScoring(match_score=2, mismatch_penalty=4, gap_open=g_open, gap_extend=g_ext)
            sub_fn = lambda a, b: 2 if a == b else -4

            # Both empty
            r00_nw = align("", "", mode="NW", task="path", scoring=cfg)
            assert r00_nw.score == 0 and r00_nw.cigar == ""
            r00_sw = align("", "", mode="SW", task="path", scoring=cfg)
            assert r00_sw.score == 0 and r00_sw.cigar == ""

            for length in (1, 2, 5, 17, 40):
                seq = b"A" * length
                expected_pen = -(g_open + g_ext * length)

                rnw_q = align(seq, b"", mode="NW", task="path", scoring=cfg)
                assert rnw_q.score == expected_pen
                assert rnw_q.cigar == f"{length}I"
                verify_gotoh_alignment(
                    seq, b"", rnw_q, is_local=False, sub_fn=sub_fn, gap_open=g_open, gap_extend=g_ext
                )

                rnw_t = align(b"", seq, mode="NW", task="path", scoring=cfg)
                assert rnw_t.score == expected_pen
                assert rnw_t.cigar == f"{length}D"
                verify_gotoh_alignment(
                    b"", seq, rnw_t, is_local=False, sub_fn=sub_fn, gap_open=g_open, gap_extend=g_ext
                )

                rsw_q = align(seq, b"", mode="SW", task="path", scoring=cfg)
                assert rsw_q.score == 0
                assert rsw_q.cigar == f"{length}S"
                verify_gotoh_alignment(
                    seq, b"", rsw_q, is_local=True, sub_fn=sub_fn, gap_open=g_open, gap_extend=g_ext
                )

                rsw_t = align(b"", seq, mode="SW", task="path", scoring=cfg)
                assert rsw_t.score == 0
                assert rsw_t.cigar == ""
                verify_gotoh_alignment(
                    b"", seq, rsw_t, is_local=True, sub_fn=sub_fn, gap_open=g_open, gap_extend=g_ext
                )


def test_differential_parasail_narrow_saturation_and_batch_1600() -> None:
    """1,600 SW & NW cases explicitly crossing 8-bit (254/255/256) and 16-bit (65534/65535/65536)
    SIMD saturation boundaries plus multi-threaded `align_batch` verification against Parasail.
    """
    rng = random.Random(2026120509)
    alphabet = "ACGT"

    # Part A: 1,200 SW & NW cases around 8-bit saturation threshold (scores ~ 220..310)
    p_mat_small = parasail.matrix_create(alphabet, 2, -4)
    sw_queries: list[bytes] = []
    sw_targets: list[bytes] = []
    nw_queries: list[bytes] = []
    nw_targets: list[bytes] = []

    for idx in range(600):
        # Match score 2 * length 125..135 = 250..270 -> straddles 8-bit ceiling (255 - bias)
        core_len = 120 + (idx % 25)
        core = bytes(rng.choice(b"ACGT") for _ in range(core_len))
        mut = _mutate_dna(rng, core, 0.03 if idx % 2 == 0 else 0.0)
        flank_q = bytes(rng.choice(b"AC") for _ in range(rng.randint(0, 15)))
        flank_t = bytes(rng.choice(b"GT") for _ in range(rng.randint(0, 15)))
        q_b = flank_q + core + flank_q
        t_b = flank_t + mut + flank_t
        sw_queries.append(q_b)
        sw_targets.append(t_b)
        nw_queries.append(core)
        nw_targets.append(mut)

    batch_sw_dist = align_batch(
        sw_queries,
        sw_targets,
        mode="SW",
        task="distance",
        match_score=2,
        mismatch_penalty=4,
        gap_open=4,
        gap_extend=2,
        threads=4,
    )
    batch_nw_dist = align_batch(
        nw_queries,
        nw_targets,
        mode="NW",
        task="distance",
        match_score=2,
        mismatch_penalty=4,
        gap_open=4,
        gap_extend=2,
        threads=4,
    )

    for idx in range(600):
        q_sw = sw_queries[idx].decode("ascii")
        t_sw = sw_targets[idx].decode("ascii")
        p_sw = parasail.sw_trace_scan_32(q_sw, t_sw, 6, 2, p_mat_small)
        assert batch_sw_dist[idx].score == p_sw.score

        if idx % 4 == 0:
            la_sw_path = align(
                sw_queries[idx],
                sw_targets[idx],
                mode="SW",
                task="path",
                match_score=2,
                mismatch_penalty=4,
                gap_open=4,
                gap_extend=2,
            )
            assert la_sw_path.score == p_sw.score
            verify_gotoh_alignment(
                sw_queries[idx],
                sw_targets[idx],
                la_sw_path,
                is_local=True,
                sub_fn=lambda a, b: 2 if a == b else -4,
                gap_open=4,
                gap_extend=2,
            )

        q_nw = nw_queries[idx].decode("ascii")
        t_nw = nw_targets[idx].decode("ascii")
        p_nw = parasail.nw_trace_scan_32(q_nw, t_nw, 6, 2, p_mat_small)
        assert batch_nw_dist[idx].score == p_nw.score

    # Part B: 400 SW & NW cases around 16-bit saturation threshold (scores ~ 65000..66500 -> Int32 fallback)
    # Using match_score = 600 on lengths 107..113 produces exact scores 64200..67800 straddling 65535!
    p_mat_huge = parasail.matrix_create(alphabet, 600, -700)
    for idx in range(200):
        core_len = 107 + (idx % 7)
        core = bytes(rng.choice(b"ACGT") for _ in range(core_len))
        mut = _mutate_dna(rng, core, 0.02 if idx % 2 == 0 else 0.0)
        q_str = core.decode("ascii")
        t_str = mut.decode("ascii")

        p_sw = parasail.sw_trace_scan_32(q_str, t_str, 900, 300, p_mat_huge)
        la_sw_dist = align(
            core,
            mut,
            mode="SW",
            task="distance",
            match_score=600,
            mismatch_penalty=700,
            gap_open=600,
            gap_extend=300,
        )
        la_sw_path = align(
            core,
            mut,
            mode="SW",
            task="path",
            match_score=600,
            mismatch_penalty=700,
            gap_open=600,
            gap_extend=300,
        )
        assert la_sw_dist.score == p_sw.score
        assert la_sw_path.score == p_sw.score
        verify_gotoh_alignment(
            core,
            mut,
            la_sw_path,
            is_local=True,
            sub_fn=lambda a, b: 600 if a == b else -700,
            gap_open=600,
            gap_extend=300,
        )

        p_nw = parasail.nw_trace_scan_32(q_str, t_str, 900, 300, p_mat_huge)
        la_nw_dist = align(
            core,
            mut,
            mode="NW",
            task="distance",
            match_score=600,
            mismatch_penalty=700,
            gap_open=600,
            gap_extend=300,
        )
        assert la_nw_dist.score == p_nw.score
