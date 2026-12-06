"""Differential fuzzing suite (>15,600 cases) comparing LeanAlign M3 multi-block Myers
(`NW`, `SHW`, `HW`, `distance`, `locations`, `path`, `align_batch`) against Edlib.
"""

from __future__ import annotations

import random
import re
from typing import Tuple

import edlib

import leanalign

_CIGAR_TOKEN_RE = re.compile(r"(\d+)([=XIDM])")


def _verify_extended_cigar(query: bytes, target: bytes, cigar: str) -> Tuple[int, int, int]:
    """Independently replay an Extended CIGAR string against raw `query` and `target` slice bytes."""
    if len(query) == 0 and len(target) == 0:
        assert cigar == ""
        return 0, 0, 0

    pos_str = 0
    q_idx = 0
    t_idx = 0
    cost = 0
    prev_op = None

    for m in _CIGAR_TOKEN_RE.finditer(cigar):
        assert m.start() == pos_str, f"Malformed CIGAR gap in {cigar!r}"
        pos_str = m.end()
        count = int(m.group(1))
        op = m.group(2)
        assert count > 0, f"Non-positive run count in {cigar!r}"
        assert op != prev_op, f"Unmerged adjacent identical ops in {cigar!r}"
        prev_op = op

        if op == "=":
            assert q_idx + count <= len(query)
            assert t_idx + count <= len(target)
            assert query[q_idx : q_idx + count] == target[t_idx : t_idx + count]
            q_idx += count
            t_idx += count
        elif op == "X":
            assert q_idx + count <= len(query)
            assert t_idx + count <= len(target)
            for k in range(count):
                assert query[q_idx + k] != target[t_idx + k]
            q_idx += count
            t_idx += count
            cost += count
        elif op == "I":
            assert q_idx + count <= len(query)
            q_idx += count
            cost += count
        elif op == "D":
            assert t_idx + count <= len(target)
            t_idx += count
            cost += count
        else:
            raise AssertionError(f"Unexpected operator {op!r} in extended CIGAR")

    assert pos_str == len(cigar), f"Unparsed trailing CIGAR characters in {cigar!r}"
    assert q_idx == len(query), f"Query length mismatch: {q_idx} != {len(query)}"
    assert t_idx == len(target), f"Target length mismatch: {t_idx} != {len(target)}"
    return q_idx, t_idx, cost


def _verify_classic_cigar(query_len: int, target_len: int, cigar: str) -> None:
    if query_len == 0 and target_len == 0:
        assert cigar == ""
        return
    pos_str = 0
    q_idx = 0
    t_idx = 0
    prev_op = None
    for m in _CIGAR_TOKEN_RE.finditer(cigar):
        assert m.start() == pos_str
        pos_str = m.end()
        count = int(m.group(1))
        op = m.group(2)
        assert count > 0
        assert op != prev_op
        prev_op = op
        if op == "M":
            q_idx += count
            t_idx += count
        elif op == "I":
            q_idx += count
        elif op == "D":
            t_idx += count
        else:
            raise AssertionError(f"Unexpected classic operator {op!r}")
    assert pos_str == len(cigar)
    assert q_idx == query_len
    assert t_idx == target_len


def _mutate_sequence(rng: random.Random, seq: bytes, alphabet: bytes, rate: float) -> bytes:
    out = bytearray()
    for b in seq:
        r = rng.random()
        if r < rate * 0.4:
            out.append(rng.choice(alphabet))
        elif r < rate * 0.7:
            out.append(rng.choice(alphabet))
            out.append(b)
        elif r < rate:
            continue
        else:
            out.append(b)
    return bytes(out)


def _build_5200_pairs(seed: int) -> list[tuple[bytes, bytes]]:
    rng = random.Random(seed)
    dna = b"ACGT"
    protein = b"ACDEFGHIKLMNPQRSTVWY"
    low_comp = b"AT"
    pairs: list[tuple[bytes, bytes]] = []

    # 1. Exhaustive / structured corner & 64-bit word-boundary cases (600 pairs)
    # Explicitly covers 0, 1, 63, 64, 65, 127, 128, 129, 191, 192, 193, 255, 256, 257 bp
    corner_seqs = [
        b"",
        b"A",
        b"AC",
        b"CA",
        b"ACGT",
        b"A" * 63,
        b"A" * 64,
        b"A" * 65,
        b"A" * 63 + b"C",
        b"C" + b"A" * 63,
        b"C" + b"A" * 64,
        b"AC" * 32,
        b"A" * 127,
        b"A" * 128,
        b"A" * 129,
        (b"ACGT" * 33)[:129],
        (b"TGCA" * 49)[:193],
        (b"ACGT" * 65)[:257],
    ]
    for q in corner_seqs:
        for t in corner_seqs:
            pairs.append((q, t))

    boundary_lens = (63, 64, 65, 127, 128, 129, 191, 192, 193, 255, 256, 257)
    while len(pairs) < 600:
        q_len = rng.choice(boundary_lens)
        t_len = rng.choice(boundary_lens) + rng.randint(-15, 45)
        t_len = max(0, t_len)
        q = bytes(rng.choices(dna, k=q_len))
        if len(pairs) % 2 == 0 and q_len > 0:
            core = _mutate_sequence(rng, q, dna, 0.12)
            flank_l = bytes(rng.choices(dna, k=rng.randint(0, 35)))
            flank_r = bytes(rng.choices(dna, k=rng.randint(0, 35)))
            t = flank_l + core + flank_r
        else:
            t = bytes(rng.choices(dna, k=t_len))
        pairs.append((q, t))

    # 2. Mutated biological DNA reads & planted substrings across 1..220 bp (2,400 pairs)
    for i in range(2400):
        alpha = low_comp if (i % 5 == 0) else dna
        q_len = rng.choice(boundary_lens) if (i % 4 == 0) else rng.randint(1, 165)
        qry = bytes(rng.choices(alpha, k=q_len))
        rate = (0.02, 0.12, 0.35)[i % 3]
        mut = _mutate_sequence(rng, qry, alpha, rate)
        if i % 3 == 1:
            # Prefix target (ideal for SHW)
            ref = mut + bytes(rng.choices(alpha, k=rng.randint(0, 80)))
        elif i % 3 == 2:
            # Infix target (ideal for HW)
            ref = (
                bytes(rng.choices(alpha, k=rng.randint(0, 50)))
                + mut
                + bytes(rng.choices(alpha, k=rng.randint(0, 50)))
            )
        else:
            ref = mut
        pairs.append((qry, ref))

    # 3. Uncorrelated random DNA & protein sequences with skewed length ratios (1,400 pairs)
    for i in range(1400):
        alpha = protein if (i % 4 == 0) else dna
        if i % 8 == 0:
            q_len = rng.randint(0, 5)
            t_len = rng.randint(60, 200)
            if i % 16 == 0:
                q_len, t_len = t_len, q_len
        else:
            q_len = rng.randint(0, 140)
            t_len = rng.randint(0, 180)
        q = bytes(rng.choices(alpha, k=q_len))
        t = bytes(rng.choices(alpha, k=t_len))
        pairs.append((q, t))

    # 4. Homopolymer indels & tandem repeat slippage stress cases (800 pairs)
    motifs = [b"A", b"T", b"AC", b"CAG", b"AATT"]
    for _ in range(800):
        q_chunks = [rng.choice(motifs) * rng.randint(1, 22) for _ in range(rng.randint(1, 5))]
        t_chunks = [rng.choice(motifs) * rng.randint(1, 22) for _ in range(rng.randint(1, 6))]
        pairs.append((b"".join(q_chunks), b"".join(t_chunks)))

    assert len(pairs) >= 5200
    return pairs[:5200]


def _run_mode_suite(mode: str, seed: int) -> None:
    pairs = _build_5200_pairs(seed)

    # First verify multi-threaded align_batch across all 5,200 pairs in both DISTANCE and PATH tasks
    queries = [q for q, _ in pairs]
    targets = [t for _, t in pairs]
    batch_dist = leanalign.align_batch(queries, targets, mode=mode, task="distance", threads=4)
    batch_loc = leanalign.align_batch(queries, targets, mode=mode, task="locations", threads=4)

    for idx, (q, t) in enumerate(pairs):
        ed_loc = edlib.align(q, t, mode=mode, task="locations")
        expected_dist = ed_loc["editDistance"]

        # 1. Distance task (single + batch + edit_distance helper on NW)
        res_dist = leanalign.align(q, t, mode=mode, task="distance")
        assert res_dist.distance == expected_dist, (
            f"{mode} distance mismatch at {idx}: leanalign={res_dist.distance}, edlib={expected_dist}"
        )
        assert batch_dist[idx].distance == expected_dist
        if mode == "NW":
            assert leanalign.edit_distance(q, t) == expected_dist

        # 2. Locations task (all optimal end positions match Edlib 100%, and every (s, e) is optimal)
        res_loc = batch_loc[idx]
        assert res_loc.distance == expected_dist
        ed_ends = [e for _, e in ed_loc["locations"]]
        la_ends = [e for _, e in res_loc.edlib_locations]
        assert la_ends == ed_ends, (
            f"{mode} location ends mismatch at {idx}: la={res_loc.edlib_locations}, ed={ed_loc['locations']}"
        )
        if len(q) > 0 and len(t) > 0 and mode in ("NW", "SHW"):
            assert res_loc.edlib_locations == ed_loc["locations"]

        # 3. Path task + independent byte-by-byte Extended CIGAR replay
        res_path = leanalign.align(q, t, mode=mode, task="path", cigar_format="extended")
        assert res_path.distance == expected_dist
        assert res_path.score == -expected_dist
        assert res_path.query_start == 0 and res_path.query_end == len(q)
        assert res_path.cigar is not None

        if mode == "NW":
            assert res_path.target_start == 0 and res_path.target_end == len(t)
            target_slice = t
        elif mode == "SHW":
            assert res_path.target_start == 0
            assert 0 <= res_path.target_end <= len(t)
            assert (0, res_path.target_end) in res_loc.locations
            target_slice = t[: res_path.target_end]
        else:
            assert mode == "HW"
            assert 0 <= res_path.target_start <= res_path.target_end <= len(t)
            assert any(e == res_path.target_end for _, e in res_loc.locations)
            target_slice = t[res_path.target_start : res_path.target_end]

        _, _, cigar_cost = _verify_extended_cigar(q, target_slice, res_path.cigar)
        assert cigar_cost == expected_dist, (
            f"{mode} CIGAR cost mismatch at {idx}: cost={cigar_cost}, expected={expected_dist}, cigar={res_path.cigar!r}"
        )

        if idx % 20 == 0:
            res_m = leanalign.align(q, t, mode=mode, task="path", cigar_format="classic")
            assert res_m.distance == expected_dist
            assert res_m.cigar is not None
            _verify_classic_cigar(len(q), len(target_slice), res_m.cigar)
            assert leanalign.cigar_to_classic(res_path.cigar) == res_m.cigar


def test_differential_edlib_nw_5200() -> None:
    """5,200 NW cases (including 63/64/65/127/128/129/192/256 bp boundaries) vs Edlib."""
    _run_mode_suite("NW", seed=2026120511)


def test_differential_edlib_shw_5200() -> None:
    """5,200 SHW prefix semi-global cases (distance, locations, path, batch) vs Edlib."""
    _run_mode_suite("SHW", seed=2026120512)


def test_differential_edlib_hw_5200() -> None:
    """5,200 HW infix semi-global cases (distance, locations, path, batch) vs Edlib."""
    _run_mode_suite("HW", seed=2026120513)
