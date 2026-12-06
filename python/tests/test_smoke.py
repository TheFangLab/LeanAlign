from __future__ import annotations

from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import pytest

import leanalign
from leanalign import (
    BLOSUM62,
    AffineScoring,
    AlignmentResult,
    CigarMode,
    LeanAlignError,
    LengthMismatchError,
    SubstitutionMatrix,
    align,
    align_batch,
    cigar_to_classic,
    edit_distance,
    hamming_align,
    hamming_distance,
    simd_isa,
    version,
)


def _read_rss_kb() -> int:
    statm = Path("/proc/self/statm").read_text(encoding="ascii").split()
    rss_pages = int(statm[1])
    return rss_pages * 4


def test_version_and_simd_isa() -> None:
    assert version() == "0.5.0-m4"
    assert leanalign.__version__ == "0.5.0-m4"
    assert simd_isa() in ("avx512bw", "avx2", "neon", "scalar")


def test_affine_scoring_convention() -> None:
    cfg = AffineScoring(match_score=2, mismatch_penalty=4, gap_open=4, gap_extend=2)
    assert cfg.gap_penalty(0) == 0
    assert cfg.gap_penalty(1) == 6
    assert cfg.gap_penalty(3) == 10
    with pytest.raises(ValueError):
        cfg.gap_penalty(-1)


def test_levenshtein_edit_distance_and_myers_modes() -> None:
    assert edit_distance("kitten", "sitting") == 3
    assert edit_distance(b"ACGT", b"AGT") == 1
    assert edit_distance("", "") == 0
    assert edit_distance("AAAA", "") == 4
    assert edit_distance("", "GGGGGG") == 6

    res_dist = align("ACGT", "AGT", mode="NW", task="distance")
    assert res_dist.distance == 1
    assert res_dist.edit_distance == 1
    assert res_dist.cigar is None

    res_path = align("ACGT", "AGT", mode="NW", task="path", cigar_format="extended")
    assert res_path == AlignmentResult(
        score=-1,
        distance=1,
        query_start=0,
        query_end=4,
        target_start=0,
        target_end=3,
        cigar="1=1I2=",
        locations=((0, 3),),
    )

    res_classic = align("ACGT", "ATGT", mode="NW", task="path", cigar_format="classic")
    assert res_classic.distance == 1
    assert res_classic.cigar == "4M"

    # Semi-global prefix (SHW) and infix (HW) modes + multi-block (>64 bp) boundary
    res_shw = align("ACGT", "ACGTTTTT", mode="SHW", task="path")
    assert res_shw.distance == 0
    assert res_shw.target_start == 0
    assert res_shw.target_end == 4
    assert res_shw.cigar == "4="

    res_hw_loc = align("ACGT", "GGGGACGTCCCCACGTAA", mode="HW", task="locations")
    assert res_hw_loc.distance == 0
    assert res_hw_loc.locations == ((4, 8), (12, 16))
    assert res_hw_loc.edlib_locations == [(4, 7), (12, 15)]

    q_129 = ("ACGT" * 33)[:129]
    t_160 = "GGGGGG" + q_129 + "TTTTTT"
    res_hw_mb = align(q_129, t_160, mode="HW", task="path")
    assert res_hw_mb.distance == 0
    assert (res_hw_mb.target_start, res_hw_mb.target_end) == (6, 135)
    assert res_hw_mb.cigar == "129="


def test_gotoh_nw_sw_blosum62_and_custom_matrix() -> None:
    res_nw = align(
        "ACGTGGGGACGT",
        "ACGTACGT",
        mode="NW",
        task="path",
        match_score=2,
        mismatch_penalty=4,
        gap_open=4,
        gap_extend=2,
    )
    assert res_nw.score == 4
    assert res_nw.cigar == "4=4I4="

    res_sw = align(
        "TTTTACGTACGTAAAA",
        "GGGGACGTACGTCCCC",
        mode="SW",
        task="path",
        match_score=2,
        mismatch_penalty=5,
        gap_open=4,
        gap_extend=2,
    )
    assert res_sw.score == 16
    assert (res_sw.query_start, res_sw.query_end) == (4, 12)
    assert (res_sw.target_start, res_sw.target_end) == (4, 12)
    assert res_sw.cigar == "4S8=4S"

    res_sw_noclip = align(
        "TTTTACGTACGTAAAA",
        "GGGGACGTACGTCCCC",
        mode="SW",
        task="path",
        match_score=2,
        mismatch_penalty=5,
        gap_open=4,
        gap_extend=2,
        soft_clip=False,
    )
    assert res_sw_noclip.cigar == "8="

    prot = align(
        "HEAGAWGHEE",
        "PAWHEAE",
        mode="SW",
        task="path",
        matrix=BLOSUM62,
        gap_open=10,
        gap_extend=1,
    )
    assert prot.score == 17
    assert prot.cigar is not None

    ti_tv = SubstitutionMatrix.from_sequences(
        "ACGT",
        [
            [3, -5, -1, -5],
            [-5, 3, -5, -1],
            [-1, -5, 3, -5],
            [-5, -1, -5, 3],
        ],
        default_score=-6,
    )
    res_cust = align("AG", "GG", mode="NW", task="path", matrix=ti_tv, gap_open=5, gap_extend=2)
    assert res_cust.score == 2
    assert res_cust.cigar == "1X1="

    res_cust_case = align("ag", "GG", mode="NW", task="path", matrix=ti_tv, gap_open=5, gap_extend=2)
    assert res_cust_case.score == 2
    assert res_cust_case.cigar == "2X"


def test_align_batch_multithreaded() -> None:
    queries = [f"ACGT{'A' * (i % 70)}TGCA".encode("ascii") for i in range(64)]
    targets = [b"GGG" + q + b"CCC" for q in queries]

    batch_hw = align_batch(queries, targets, mode="HW", task="path", threads=4)
    assert len(batch_hw) == 64
    for i, r in enumerate(batch_hw):
        assert r.distance == 0
        assert (r.target_start, r.target_end) == (3, 3 + len(queries[i]))
        assert r.cigar == f"{len(queries[i])}="

    batch_sw = align_batch(
        queries,
        targets,
        mode="SW",
        task="distance",
        match_score=2,
        mismatch_penalty=4,
        gap_open=4,
        gap_extend=2,
        threads=4,
    )
    for i, r in enumerate(batch_sw):
        assert r.score == 2 * len(queries[i])


def test_hamming_distance_and_buffer_protocol() -> None:
    assert hamming_distance("ACGTACGT", "ACGTTCGA") == 2
    assert hamming_distance(b"ACGTACGT", b"ACGTTCGA") == 2
    assert hamming_distance(bytearray(b"ACGTACGT"), memoryview(b"ACGTTCGA")) == 2
    assert hamming_distance(b"A\x00C\x00G", b"A\x00T\x00G") == 1
    assert hamming_distance("", "") == 0
    assert hamming_distance(b"", b"") == 0
    with pytest.raises(BufferError):
        hamming_distance(memoryview(b"ACGTACGT")[::2], b"ACGT")
    with pytest.raises(BufferError):
        edit_distance(memoryview(b"ACGTACGT")[::2], b"ACGT")


def test_hamming_align_extended_and_classic() -> None:
    res_ext = hamming_align("ACGTACGT", "ACGTTCGA")
    assert res_ext.cigar == "4=1X2=1X"
    assert res_ext.distance == 2

    res_classic = hamming_align("ACGTACGT", "ACGTTCGA", cigar_mode=CigarMode.CLASSIC)
    assert res_classic.cigar == "8M"
    assert res_classic.distance == 2

    res_no_cigar = hamming_align("ACGTACGT", "ACGTTCGA", compute_cigar=False)
    assert res_no_cigar.distance == 2
    assert res_no_cigar.cigar is None


def test_cigar_to_classic_conversion() -> None:
    assert cigar_to_classic("") == ""
    assert cigar_to_classic("4=1X2=1X") == "8M"
    assert cigar_to_classic("3=2X1I4=2D5X2S") == "5M1I4M2D5M2S"
    with pytest.raises(ValueError):
        cigar_to_classic("12Z")
    with pytest.raises(ValueError):
        cigar_to_classic("0=")


def test_error_handling() -> None:
    with pytest.raises(LengthMismatchError):
        hamming_distance("ACGT", "ACG")
    with pytest.raises(LeanAlignError):
        hamming_align("ACGT", "ACG")
    with pytest.raises(ValueError):
        align("ACGT", "AGT", mode="SHW", match_score=2, mismatch_penalty=4, gap_open=4, gap_extend=2)
    with pytest.raises(ValueError):
        align("ACGT", "AGT", mode="SW", k=2)
    with pytest.raises(ValueError):
        align("ACGT", "AGT", mode="NW", backend="wfa", k=2)
    r_ok = align("ACGT", "AGT", mode="NW", task="path", k=1)
    assert r_ok.distance == 1
    assert not r_ok.exceeded_threshold
    assert r_ok.cigar == "1=1I2="
    r_cut = align("kitten", "sitting", mode="NW", task="path", max_distance=2)
    assert r_cut.distance == -1
    assert r_cut.exceeded_threshold
    assert r_cut.cigar is None
    with pytest.raises(ValueError):
        align_batch(["ACGT"], ["ACGT", "TTTT"])
    with pytest.raises(TypeError):
        edit_distance(12345, "ACGT")  # type: ignore[arg-type]


def test_multithreaded_gil_free_execution() -> None:
    def worker(idx: int) -> tuple[int, str]:
        q = ("ACGT" * 32).encode("ascii")
        t = bytearray(("ACGT" * 30).encode("ascii"))
        t[idx % len(t)] = ord("N")
        res = align(
            q,
            t,
            mode="SW",
            task="path",
            cigar_format="extended",
            match_score=2,
            mismatch_penalty=4,
            gap_open=4,
            gap_extend=2,
        )
        assert res.cigar is not None
        return res.score, cigar_to_classic(res.cigar)

    with ThreadPoolExecutor(max_workers=8) as pool:
        results = list(pool.map(worker, range(120)))

    assert len(results) == 120
    for sc, classic in results:
        assert sc > 0
        assert len(classic) >= 2


def test_cross_language_memory_lifecycle_no_leak() -> None:
    q = b"TTTT" + (b"ACGT" * 28) + b"AAAA"
    t = b"GGGG" + (b"ACGA" * 26) + b"CCCC"
    cfg = AffineScoring(match_score=2, mismatch_penalty=4, gap_open=4, gap_extend=2)
    for _ in range(200):
        align(q, t, mode="SW", task="path", scoring=cfg)

    rss_before = _read_rss_kb()
    for _ in range(5000):
        res = align(q, t, mode="SW", task="path", scoring=cfg)
        assert res.cigar is not None
        _ = cigar_to_classic(res.cigar)
    rss_after = _read_rss_kb()

    assert (rss_after - rss_before) < 4096
