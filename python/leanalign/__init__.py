"""LeanAlign: Formally verified high-performance pairwise sequence alignment library."""

from __future__ import annotations

from array import array
from dataclasses import dataclass
from enum import IntEnum
from typing import Optional, Sequence, Tuple, Union

from . import _binding

LeanAlignError = _binding.LeanAlignError
LengthMismatchError = _binding.LengthMismatchError

SequenceLike = Union[str, bytes, bytearray, memoryview]


class AlignMode(IntEnum):
    """Alignment objective mode (modeled on Edlib & Parasail)."""

    NW = 0   # Global end-to-end alignment (Myers Levenshtein or Gotoh Needleman-Wunsch)
    SHW = 1  # Prefix semi-global alignment (free trailing gaps on target)
    HW = 2   # Infix semi-global alignment (free leading & trailing gaps on target)
    SW = 3   # Local substring alignment (Gotoh Smith-Waterman)


class AlignTask(IntEnum):
    """Alignment computation task granularity (modeled on Edlib)."""

    DISTANCE = 0   # Optimal distance / score only
    LOCATIONS = 1  # Optimal distance / score and all optimal target (start, end) locations
    PATH = 2       # Full verified CIGAR path and coordinates


class CigarMode(IntEnum):
    """Output SAM CIGAR dialect."""

    EXTENDED = 0  # '=', 'X', 'I', 'D', 'S' (default)
    CLASSIC = 1   # 'M', 'I', 'D', 'S' (merges '=' and 'X' into 'M')


class ScoreModel(IntEnum):
    """Scoring model selector for `align`."""

    DEFAULT = 0
    AFFINE = 1
    BLOSUM62 = 2
    CUSTOM_MATRIX = 3


class Backend(IntEnum):
    """Execution backend selector for `align` and `align_batch`."""

    AUTO = 0   # Adaptive dispatcher (Banded Myers / Hirschberg / WFA / BiWFA / Gotoh SIMD)
    MYERS = 1  # Explicit 64-bit / Banded Myers + Hirschberg unit-cost engine
    GOTOH = 2  # Explicit Gotoh SIMD / DP affine engine
    WFA = 3    # Explicit Exact Gap-Affine WFA / Linear-Space BiWFA engine


@dataclass(frozen=True, slots=True)
class AffineScoring:
    """Affine gap scoring model matching ksw2 / minimap2 / WFA2-lib:
    g(0) = 0, and g(k) = gap_open + gap_extend * k for k >= 1.
    """

    match_score: int = 2
    mismatch_penalty: int = 4
    gap_open: int = 4
    gap_extend: int = 2

    def __post_init__(self) -> None:
        if self.mismatch_penalty < 0 or self.gap_open < 0 or self.gap_extend < 0:
            raise ValueError("Penalty parameters must be non-negative integers")

    def gap_penalty(self, length: int) -> int:
        if length < 0:
            raise ValueError("Gap length must be non-negative")
        return 0 if length == 0 else self.gap_open + self.gap_extend * length


class SubstitutionMatrix:
    """Substitution matrix specification (`BLOSUM62` built-in or arbitrary 256x256 `int32` table)."""

    __slots__ = ("_kind", "_buffer", "_name")

    def __init__(self, *, _kind: int, _buffer: Optional[bytes] = None, _name: str = "custom") -> None:
        self._kind = _kind
        self._buffer = _buffer
        self._name = _name

    def __repr__(self) -> str:
        return f"SubstitutionMatrix({self._name!r})"

    @classmethod
    def blosum62(cls) -> "SubstitutionMatrix":
        """Return the built-in formally verified NCBI 24x24 `BLOSUM62` matrix."""
        return cls(_kind=int(ScoreModel.BLOSUM62), _buffer=None, _name="BLOSUM62")

    @classmethod
    def create(
        cls,
        alphabet: SequenceLike,
        match_score: int,
        mismatch_score: int,
        *,
        default_score: int = -4,
        case_insensitive: bool = True,
    ) -> "SubstitutionMatrix":
        """Create a custom substitution matrix over `alphabet` (matching `parasail.matrix_create`).
        Note: `mismatch_score` is signed (e.g., `-4` for penalty 4), matching Parasail's convention.
        """
        alpha_bytes = alphabet.encode("utf-8") if isinstance(alphabet, str) else bytes(alphabet)
        n = len(alpha_bytes)
        if n > 256:
            raise ValueError("Alphabet length must be <= 256")
        flat = array("i", [int(mismatch_score)] * (n * n))
        for idx in range(n):
            flat[idx * n + idx] = int(match_score)
        buf = _binding.build_custom_matrix(
            alpha_bytes, memoryview(flat), int(default_score), 1 if case_insensitive else 0
        )
        return cls(_kind=int(ScoreModel.CUSTOM_MATRIX), _buffer=buf, _name="create")

    @classmethod
    def from_sequences(
        cls,
        alphabet: SequenceLike,
        rows: Sequence[Sequence[int]],
        *,
        default_score: int = -4,
        case_insensitive: bool = True,
    ) -> "SubstitutionMatrix":
        """Create a custom 256x256 matrix from `alphabet` and a 2D `len(alphabet) x len(alphabet)` table."""
        alpha_bytes = alphabet.encode("utf-8") if isinstance(alphabet, str) else bytes(alphabet)
        n = len(alpha_bytes)
        if len(rows) != n or any(len(r) != n for r in rows):
            raise ValueError("rows must have shape (len(alphabet), len(alphabet))")
        flat = array("i", (int(val) for r in rows for val in r))
        buf = _binding.build_custom_matrix(
            alpha_bytes, memoryview(flat), int(default_score), 1 if case_insensitive else 0
        )
        return cls(_kind=int(ScoreModel.CUSTOM_MATRIX), _buffer=buf, _name="table")

    @classmethod
    def from_flat_256x256(cls, flat_int32_buffer: Union[bytes, bytearray, memoryview]) -> "SubstitutionMatrix":
        """Wrap an already-expanded 256x256 (`65536`-entry / `262144`-byte) `int32` table."""
        raw = bytes(flat_int32_buffer)
        if len(raw) != 65536 * 4:
            raise ValueError("flat_int32_buffer must have exact byte length 262144 (65536 int32 entries)")
        return cls(_kind=int(ScoreModel.CUSTOM_MATRIX), _buffer=raw, _name="flat256x256")


BLOSUM62: SubstitutionMatrix = SubstitutionMatrix.blosum62()


@dataclass(frozen=True, slots=True)
class AlignmentResult:
    """Formally verified pairwise sequence alignment result."""

    score: int
    distance: int
    query_start: int
    query_end: int
    target_start: int
    target_end: int
    cigar: Optional[str]
    locations: Tuple[Tuple[int, int], ...] = ()
    exceeded_threshold: bool = False

    @property
    def edit_distance(self) -> int:
        """Alias matching Edlib's `editDistance` terminology."""
        return self.distance

    @property
    def edlib_locations(self) -> list[tuple[Optional[int], int]]:
        """Convert half-open `(start, end)` target intervals to Edlib's inclusive `(start, end - 1)` format."""
        return [(s, e - 1) for s, e in self.locations]


def _resolve_mode(mode: Union[AlignMode, str, int]) -> int:
    if isinstance(mode, AlignMode):
        return int(mode)
    if isinstance(mode, str):
        norm = mode.strip().upper()
        mapping = {
            "NW": int(AlignMode.NW),
            "GLOBAL": int(AlignMode.NW),
            "SHW": int(AlignMode.SHW),
            "HW": int(AlignMode.HW),
            "SW": int(AlignMode.SW),
            "LOCAL": int(AlignMode.SW),
        }
        if norm in mapping:
            return mapping[norm]
        raise ValueError(f"Unsupported mode: {mode!r}")
    if isinstance(mode, int) and mode in (0, 1, 2, 3):
        return mode
    raise ValueError(f"Unsupported mode: {mode!r}")


def _resolve_task(task: Union[AlignTask, str, int]) -> int:
    if isinstance(task, AlignTask):
        return int(task)
    if isinstance(task, str):
        norm = task.strip().lower()
        mapping = {
            "distance": int(AlignTask.DISTANCE),
            "dist": int(AlignTask.DISTANCE),
            "score": int(AlignTask.DISTANCE),
            "locations": int(AlignTask.LOCATIONS),
            "loc": int(AlignTask.LOCATIONS),
            "path": int(AlignTask.PATH),
        }
        if norm in mapping:
            return mapping[norm]
        raise ValueError(f"Unsupported task: {task!r}")
    if isinstance(task, int) and task in (0, 1, 2):
        return task
    raise ValueError(f"Unsupported task: {task!r}")


def _resolve_cigar_format(fmt: Union[CigarMode, str, int]) -> int:
    if isinstance(fmt, CigarMode):
        return int(fmt)
    if isinstance(fmt, str):
        norm = fmt.strip().lower()
        if norm in ("extended", "ext", "=x"):
            return int(CigarMode.EXTENDED)
        if norm in ("classic", "m"):
            return int(CigarMode.CLASSIC)
        raise ValueError(f"Unsupported cigar_format: {fmt!r}")
    if isinstance(fmt, int) and fmt in (0, 1):
        return fmt
    raise ValueError(f"Unsupported cigar_format: {fmt!r}")


def _resolve_backend(backend: Union[Backend, str, int]) -> int:
    if isinstance(backend, Backend):
        return int(backend)
    if isinstance(backend, str):
        norm = backend.strip().lower()
        mapping = {
            "auto": int(Backend.AUTO),
            "myers": int(Backend.MYERS),
            "gotoh": int(Backend.GOTOH),
            "wfa": int(Backend.WFA),
            "biwfa": int(Backend.WFA),
        }
        if norm in mapping:
            return mapping[norm]
        raise ValueError(f"Unsupported backend: {backend!r}")
    if isinstance(backend, int) and backend in (0, 1, 2, 3):
        return backend
    raise ValueError(f"Unsupported backend: {backend!r}")


def _resolve_max_distance(k: int, max_distance: Optional[int]) -> int:
    if max_distance is None:
        return int(k)
    if int(k) != -1 and int(k) != int(max_distance):
        raise ValueError("Specify either `k` or `max_distance`, not conflicting values")
    return int(max_distance)


def _resolve_scoring_params(
    scoring: Optional[AffineScoring],
    match_score: Optional[int],
    mismatch_penalty: Optional[int],
    gap_open: Optional[int],
    gap_extend: Optional[int],
    matrix: Optional[Union[SubstitutionMatrix, str]],
) -> tuple[int, int, int, int, int, Optional[bytes]]:
    mat_obj: Optional[SubstitutionMatrix] = None
    if matrix is not None:
        if isinstance(matrix, SubstitutionMatrix):
            mat_obj = matrix
        elif isinstance(matrix, str) and matrix.strip().upper() == "BLOSUM62":
            mat_obj = BLOSUM62
        else:
            raise ValueError(f"Unsupported matrix specification: {matrix!r}")

    has_affine_kwargs = any(
        x is not None for x in (scoring, match_score, mismatch_penalty, gap_open, gap_extend)
    )

    if mat_obj is not None:
        score_model_int = mat_obj._kind
        base_open = scoring.gap_open if scoring is not None else 10
        base_ext = scoring.gap_extend if scoring is not None else 1
        eff_match = 0
        eff_mismatch = 0
        eff_open = base_open if gap_open is None else int(gap_open)
        eff_ext = base_ext if gap_extend is None else int(gap_extend)
        custom_buf = mat_obj._buffer
    elif has_affine_kwargs:
        score_model_int = int(ScoreModel.AFFINE)
        base = scoring if scoring is not None else AffineScoring()
        eff_match = base.match_score if match_score is None else int(match_score)
        eff_mismatch = base.mismatch_penalty if mismatch_penalty is None else int(mismatch_penalty)
        eff_open = base.gap_open if gap_open is None else int(gap_open)
        eff_ext = base.gap_extend if gap_extend is None else int(gap_extend)
        custom_buf = None
    else:
        score_model_int = int(ScoreModel.DEFAULT)
        eff_match = 2
        eff_mismatch = 4
        eff_open = 4
        eff_ext = 2
        custom_buf = None

    if eff_mismatch < 0 or eff_open < 0 or eff_ext < 0:
        raise ValueError("mismatch_penalty, gap_open, and gap_extend must be non-negative")

    return score_model_int, eff_match, eff_mismatch, eff_open, eff_ext, custom_buf


def version() -> str:
    """Return the underlying LeanAlign native runtime version string."""
    return _binding.version()


def simd_isa() -> str:
    """Return active SIMD instruction set name ('avx512bw', 'avx2', 'neon', or 'scalar')."""
    return _binding.simd_isa()


def edit_distance(query: SequenceLike, target: SequenceLike) -> int:
    """Compute formally verified Myers Levenshtein edit distance."""
    return int(_binding.edit_distance(query, target))


def align(
    query: SequenceLike,
    target: SequenceLike,
    *,
    mode: Union[AlignMode, str, int] = "NW",
    task: Union[AlignTask, str, int] = "distance",
    cigar_format: Union[CigarMode, str, int] = "extended",
    k: int = -1,
    max_distance: Optional[int] = None,
    backend: Union[Backend, str, int] = "auto",
    scoring: Optional[AffineScoring] = None,
    match_score: Optional[int] = None,
    mismatch_penalty: Optional[int] = None,
    gap_open: Optional[int] = None,
    gap_extend: Optional[int] = None,
    matrix: Optional[Union[SubstitutionMatrix, str]] = None,
    soft_clip: bool = True,
) -> AlignmentResult:
    """Unified Edlib / WFA / BiWFA / Gotoh pairwise sequence alignment interface.

    - `"NW"`, `"SHW"`, or `"HW"` mode with no `scoring` / `matrix` kwargs (and `backend` in `{"auto", "myers"}`):
      executes Ukkonen Banded Myers + Hirschberg (`NW`) or Multi-Block Myers (`SHW`/`HW`).
      Supports `k` / `max_distance >= 0` early-exit threshold pruning (`distance == -1`, `exceeded_threshold == True`).
    - `"NW"` or `"SW"` mode with `scoring`, `matrix`, explicit affine kwargs, or `backend` in `{"wfa", "gotoh"}`:
      executes Exact Gap-Affine WFA / Linear-Space BiWFA (`backend="wfa"` or `"auto"` on positive-match `NW`)
      or Narrow-Lane / Workspace SIMD Gotoh (`backend="gotoh"`, `SW`, `BLOSUM62`, `SubstitutionMatrix`).
    """
    mode_int = _resolve_mode(mode)
    task_int = _resolve_task(task)
    fmt_int = _resolve_cigar_format(cigar_format)
    backend_int = _resolve_backend(backend)
    eff_k = _resolve_max_distance(k, max_distance)
    score_model_int, eff_match, eff_mismatch, eff_open, eff_ext, custom_buf = (
        _resolve_scoring_params(scoring, match_score, mismatch_penalty, gap_open, gap_extend, matrix)
    )

    score, dist, qs, qe, ts, te, cigar, locations, exceeded = _binding.align(
        query,
        target,
        mode_int,
        task_int,
        fmt_int,
        eff_k,
        score_model_int,
        1 if soft_clip else 0,
        eff_match,
        eff_mismatch,
        eff_open,
        eff_ext,
        custom_buf,
        backend_int,
    )
    return AlignmentResult(
        score=score,
        distance=dist,
        query_start=qs,
        query_end=qe,
        target_start=ts,
        target_end=te,
        cigar=cigar,
        locations=locations,
        exceeded_threshold=bool(exceeded),
    )


def align_batch(
    queries: Sequence[SequenceLike],
    targets: Sequence[SequenceLike],
    *,
    mode: Union[AlignMode, str, int] = "NW",
    task: Union[AlignTask, str, int] = "distance",
    cigar_format: Union[CigarMode, str, int] = "extended",
    k: int = -1,
    max_distance: Optional[int] = None,
    backend: Union[Backend, str, int] = "auto",
    scoring: Optional[AffineScoring] = None,
    match_score: Optional[int] = None,
    mismatch_penalty: Optional[int] = None,
    gap_open: Optional[int] = None,
    gap_extend: Optional[int] = None,
    matrix: Optional[Union[SubstitutionMatrix, str]] = None,
    soft_clip: bool = True,
    threads: int = 0,
) -> list[AlignmentResult]:
    """High-throughput multi-threaded batch pairwise alignment releasing the Python GIL once.

    Pass `threads=0` to automatically utilize all available CPU cores via C worker threads,
    each equipped with a dedicated 64-byte aligned `leanalign_workspace_t` arena.
    """
    mode_int = _resolve_mode(mode)
    task_int = _resolve_task(task)
    fmt_int = _resolve_cigar_format(cigar_format)
    backend_int = _resolve_backend(backend)
    eff_k = _resolve_max_distance(k, max_distance)
    score_model_int, eff_match, eff_mismatch, eff_open, eff_ext, custom_buf = (
        _resolve_scoring_params(scoring, match_score, mismatch_penalty, gap_open, gap_extend, matrix)
    )

    raw_list = _binding.align_batch(
        queries,
        targets,
        mode_int,
        task_int,
        fmt_int,
        eff_k,
        score_model_int,
        1 if soft_clip else 0,
        eff_match,
        eff_mismatch,
        eff_open,
        eff_ext,
        custom_buf,
        int(threads),
        backend_int,
    )
    return [
        AlignmentResult(
            score=score,
            distance=dist,
            query_start=qs,
            query_end=qe,
            target_start=ts,
            target_end=te,
            cigar=cigar,
            locations=locations,
            exceeded_threshold=bool(exceeded),
        )
        for score, dist, qs, qe, ts, te, cigar, locations, exceeded in raw_list
    ]


def hamming_distance(query: SequenceLike, target: SequenceLike) -> int:
    """Compute exact SIMD Hamming mismatch count between two equal-length sequences."""
    return int(_binding.hamming_distance(query, target))


def hamming_align(
    query: SequenceLike,
    target: SequenceLike,
    *,
    cigar_mode: Union[CigarMode, str, int] = CigarMode.EXTENDED,
    compute_cigar: bool = True,
) -> AlignmentResult:
    """Compute verified gap-free Hamming alignment with coordinates and SAM CIGAR."""
    mode_int = _resolve_cigar_format(cigar_mode)
    score, dist, qs, qe, ts, te, cigar, locations, _ = _binding.hamming_align(
        query, target, mode_int, 1 if compute_cigar else 0
    )
    return AlignmentResult(
        score=score,
        distance=dist,
        query_start=qs,
        query_end=qe,
        target_start=ts,
        target_end=te,
        cigar=cigar if compute_cigar else None,
        locations=locations,
    )


def cigar_to_classic(ext_cigar: str) -> str:
    """Convert an Extended CIGAR string ('=', 'X', 'I', 'D', 'S') to Classic 'M' CIGAR."""
    if not isinstance(ext_cigar, str):
        raise TypeError("ext_cigar must be a str")
    return _binding.cigar_to_classic(ext_cigar)


__version__ = version()

__all__ = [
    "__version__",
    "AffineScoring",
    "AlignMode",
    "AlignTask",
    "AlignmentResult",
    "BLOSUM62",
    "Backend",
    "CigarMode",
    "LeanAlignError",
    "LengthMismatchError",
    "ScoreModel",
    "SubstitutionMatrix",
    "align",
    "align_batch",
    "cigar_to_classic",
    "edit_distance",
    "hamming_align",
    "hamming_distance",
    "simd_isa",
    "version",
]
