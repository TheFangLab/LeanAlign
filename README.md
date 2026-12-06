# LeanAlign

**LeanAlign** is an open-source, formally verified, high-performance pairwise sequence alignment and edit distance library written in **Lean 4** (`v4.37.0-rc2`), with standalone **C11**, **C++17**, and **Python** bindings.

Pairwise sequence alignment engines rely on intricate dynamic programming recurrences, bit-parallel word carries, wavefront state coalescing, and coordinate boundary conditions where subtle off-by-one bugs are notoriously common. LeanAlign bridges interactive theorem proving and systems programming: **every core alignment algorithm, score optimality claim, `k`-threshold cutoff, and SAM CIGAR traceback is machine-checked in Lean 4 (`zero sorry`, `zero Mathlib`)**, while hot inner loops execute at native SIMD speed (`AVX-512BW` / `AVX2` / `ARM NEON` / `64-bit SWAR`) over a zero-allocation memory arena.

---

## Key Features

- **End-to-End Formal Verification**: 725 machine-checked Lean 4 theorems (independently verified by `leanchecker`) certifying score/distance optimality, coordinate bounds, exact `k`-threshold dichotomy, and lossless Extended (`=`, `X`, `I`, `D`, `S`) & Classic (`M`, `I`, `D`, `S`) CIGAR reconstruction — with **zero `sorryAx`**, **zero `Lean.trustCompiler`**, **zero `unsafe`**, and **zero `Mathlib` dependencies**.
- **Comprehensive Bioinformatics Algorithm Suite**:
  - **Edit & Semi-Global Distance**: Multi-block 64-bit Myers (`NW` global, `SHW` prefix, `HW` infix), Ukkonen `k`-banded Myers, linear-space Hirschberg traceback, and SIMD Hamming distance.
  - **Affine-Gap Alignment (`g(k) = open + extend * k`)**: Exact Gap-Affine Wavefront Alignment (**WFA**) and linear-space Bidirectional WFA (**BiWFA**), plus Gotoh global (**Needleman-Wunsch**) and local (**Smith-Waterman** with SAM `'S'` soft-clipping) supporting uniform scores, certified NCBI **BLOSUM62**, and custom `256×256` substitution matrices.
- **Scales from Short Reads to `100,000+ bp` Long Reads**: Output-sensitive $O(ns)$ time and $O(s)$ / $O(n + m)$ linear workspace memory align `100,000 bp` HiFi/ONT reads with full verified CIGAR in megabytes of RAM (`~2 MB` at 1% divergence) and zero hot-path `malloc`/`free`.
- **Standalone Native C/C++ & GIL-Free Python**: Compiles to a self-contained `libleanalign.so` / `libleanalign_static.a` linking **only `libc` and `libm`** (no Lean toolchain required at deployment), accompanied by a header-only C++17 RAII wrapper and zero-copy Python Buffer Protocol bindings with lock-free multi-threaded `align_batch`.

---

## Supported Algorithms & Complexity

| Objective / Mode | Scoring Model | Verified Engine | Time | Space |
| :--- | :--- | :--- | :--- | :--- |
| **Global Edit (`NW`)** | Unit Levenshtein (`k` optional) | Ukkonen Banded 64-bit Myers + Hirschberg | $O(nk / w)$ / $O(nm / w)$ | $O(n + m)$ |
| **Semi-Global (`SHW`, `HW`)** | Prefix / Infix Edit (`k` optional) | Multi-block 64-bit Myers + Bit-Vector Trace | $O(nm / w)$ | $O(n / w)$ (`SCORE`) |
| **Global Affine (`NW`)** | `match > 0`, `g(k) = O + E·k` | **Exact WFA** (`SCORE`) / **Linear BiWFA** (`PATH`) | $O(ns)$ | $O(s)$ |
| **Global Affine (`NW`)** | Arbitrary / `BLOSUM62` / Custom `256×256` | Anti-Diagonal SIMD Gotoh NW | $O(nm)$ | $O(m)$ (`SCORE`) / $O(nm)$ (`PATH`) |
| **Local Affine (`SW`)** | Uniform / `BLOSUM62` / Custom `256×256` | Farrar Striped `u8 → u16 → i32` SIMD SW | $O(nm)$ | $O(m)$ (`SCORE`) / $O(nm)$ (`PATH`) |
| **Fixed-Length (`Hamming`)** | Substitutions only (`|q| == |t|`) | Wide-Vector `vpcmpeqb` + `popcnt` | $O(n / w)$ | $O(1)$ |

*(Above, $w$ denotes machine/SIMD word width, and $s$ denotes the optimal reduced wavefront penalty score. Setting `backend="auto"` automatically selects the fastest certified engine for the given mode, sequence length, and divergence.)*

---

## Quick Start

### Python

```python
import leanalign
from leanalign import AffineScoring, BLOSUM62, align, align_batch

# 1. Global edit distance, Ukkonen k-threshold cutoff, and Hirschberg Extended CIGAR
res = align("ACGTACGT", "ACGTTCGT", mode="NW", task="path")
print(res.distance, res.cigar)  # 1 '4=1X3='

cut = align("ACGTACGT", "TTTTTTTT", mode="NW", max_distance=2)
print(cut.exceeded_threshold, cut.distance)  # True -1

# 2. Exact Gap-Affine WFA / Linear-Space BiWFA (g(k) = 4 + 2*k)
scoring = AffineScoring(match_score=2, mismatch_penalty=4, gap_open=4, gap_extend=2)
wfa_res = align("ACGTACGTACGT", "ACGTAGTACGT", mode="NW", task="path", scoring=scoring)
print(wfa_res.score, wfa_res.cigar)  # 14 '4=1D7='

# 3. Local Smith-Waterman with certified BLOSUM62 and SAM 'S' soft-clipping
prot = align("ARNDCQEG", "XXRNDCYY", mode="SW", task="path", matrix=BLOSUM62, gap_open=10, gap_extend=1)
print(prot.score, (prot.query_start, prot.query_end), prot.cigar)  # 26 (1, 5) '1S4=3S'

# 4. GIL-free multi-threaded batch alignment
batch = align_batch(["ACGTACGT"] * 1000, ["ACGTTCGT"] * 1000, mode="NW", task="distance", threads=8)
```

### C11 (with Explicit Zero-Allocation `Workspace`)

```c
#include "leanalign.h"
#include <stdio.h>
#include <string.h>

int main(void) {
    const char* q = "ACGTACGTACGT";
    const char* t = "ACGTAGTACGT";

    leanalign_workspace_t* ws = leanalign_workspace_create(0);
    leanalign_options_t opts = leanalign_default_options();
    opts.mode = LEANALIGN_MODE_NW;
    opts.task = LEANALIGN_TASK_PATH;
    opts.score_model = LEANALIGN_SCORE_AFFINE;
    opts.scoring = (leanalign_affine_scoring_t){ .match_score = 2, .mismatch_penalty = 4, .gap_open = 4, .gap_extend = 2 };

    leanalign_result_t res;
    if (leanalign_align_ws(ws, (const uint8_t*)q, strlen(q),
                           (const uint8_t*)t, strlen(t), &opts, &res) == LEANALIGN_OK) {
        printf("score=%lld cigar=%s\n", (long long)res.score, res.cigar);
        leanalign_result_free(&res);
    }

    leanalign_workspace_free(ws);
    return 0;
}
```

### C++17 (Header-Only RAII Wrapper)

```cpp
#include "leanalign.hpp"
#include <iostream>

int main() {
    leanalign::Workspace ws;
    leanalign_affine_scoring_t sc{2, 4, 4, 2};

    auto res = leanalign::align_affine(
        "ACGTACGTACGT", "ACGTAGTACGT", sc,
        leanalign::Mode::NW, leanalign::Task::Path,
        leanalign::CigarMode::Extended, true, &ws);

    std::cout << "score=" << res.score << " cigar=" << res.cigar << "\n";
    return 0;
}
```

---

## Verification Architecture & Trust Boundary

LeanAlign is structured around a **4-Layer Refinement Architecture** in Lean 4:

```text
Layer 0: LeanAlign.Kernel      Algorithm-independent path & RLE CIGAR semantics (ValidGlobalTrace, ValidLocalTrace, g(k))
            │
Layer 1: LeanAlign.Spec        Declarative mathematical specifications (IsOptimalEditDistance, IsOptimalAffineGlobal/Local)
            │
Layer 2: LeanAlign.RefDP       Pure functional recurrences (Myers, Ukkonen Band, Hirschberg, Gotoh, Eizenga WFA Duality)
            │                  [Strictly pure Lean kernel axioms: propext, Classical.choice, Quot.sound]
Layer 3: LeanAlign.ExecDP      Fixed-width word/slice algorithms, narrow-lane overflow guards & streaming BiWFA verifier
            │
Primitives & FFI               19 BitVec `bv_decide` lane lemmas + 12 coarse-grained `@[extern]` C SIMD slice kernels
```

- **Minimal Audited SIMD Boundary**: Rather than trusting unverified C alignment routines, Layers 0–2 contain zero `@[extern]` calls and zero SMT/SAT axioms. Layer 3 delegates only **12 coarse-grained slice micro-kernels** (each paired with a pure Lean `*_pureSpec` shadow specification), while global traceback correctness in `BiWFA` is additionally checked at $O(n + m)$ cost by a formally proved streaming finite-state verifier (`execBiWFAAlign_certified`).
- **Continuous Differential & Sanitizer Verification**:
  - **105,686** multi-ISA (`scalar` / `avx2`) bit-for-bit primitive equivalence fuzzing cases (`1.26M+` kernel invocations) against Lean `*_pureSpec`.
  - **74,000+** end-to-end differential fuzzing cases (`0 bp – 20,000 bp`) cross-checked against **Edlib**, **WFA2-lib**, and **Parasail**, with independent byte-by-byte CIGAR replay.
  - Full **AddressSanitizer + UndefinedBehaviorSanitizer + LeakSanitizer** coverage across single-threaded C11 and multi-threaded C++17 `align_batch` workloads.

---

## Performance Snapshot

Single-thread latency and `Workspace` peak memory on AMD EPYC 7552 (`AVX2`, affine scoring `M=2, X=4, O=4, E=2`):

| Workload | Task | LeanAlign (`v0.1.0`) | Reference Library | Peak Workspace Memory |
| :--- | :---: | :---: | :---: | :---: |
| **`1,000 bp` @ 1% (HiFi)**, Edit | `SCORE` | **`0.025 ms`** (Banded Myers) | `0.047 ms` (`Edlib`) | `0.2 KB` |
| **`10,000 bp` @ 1% (HiFi)**, Affine | `SCORE` | **`0.51 ms`** (Exact WFA) | `1.06 ms` (`WFA2-lib`) / `41.1 ms` (`Parasail`) | `195.5 KB` |
| **`10,000 bp` @ 1% (HiFi)**, Affine | `PATH` | **`2.62 ms`** (Linear BiWFA) | `1.51 ms` (`WFA2-lib`) / `253.3 ms` (`Parasail`) | `195.5 KB` |
| **`100,000 bp` @ 1% (HiFi)**, Edit | `SCORE` | **`19.1 ms`** (Banded Myers) | `22.3 ms` (`Edlib`) | `24.4 KB` |
| **`100,000 bp` @ 1% (HiFi)**, Affine | `SCORE` | **`50.1 ms`** (Exact WFA) | `99.6 ms` (`WFA2-lib`) | `1.90 MB` |
| **`100,000 bp` @ 1% (HiFi)**, Affine | `PATH` | **`115.8 ms`** (Linear BiWFA) | `77.6 ms` (`WFA2-lib`) / OOM (`Parasail`) | **`2.05 MB`** |
| **`100,000 bp` @ 5% (ONT)**, Affine | `SCORE` | **`1.09 s`** (Exact WFA) | `2.38 s` (`WFA2-lib`) | `7.16 MB` |

---

## Building & Testing

### Prerequisites
- **Lean 4** (`v4.37.0-rc2`, configured in `lean-toolchain` / `scripts/env.sh`) — *required only when compiling from Lean source*
- **CMake** (`>= 3.18`) and a C11 / C++17 compiler (`GCC >= 10` or `Clang >= 12`)
- **Python** (`>= 3.10`) and `uv` (optional, for Python bindings and differential test suite)

### Standard Make Targets

```bash
# Build Lean core, standalone C/C++ shared & static libraries, and Python wheel
make all

# Run full formal verification audit (Lean unit tests + AxiomAudit + leanchecker)
make lean-verify

# Run C11 & C++17 Release and ASan/UBSan/LSan test suites (includes 105k+ SIMD equiv fuzzing)
make c-test
make c-asan

# Run Python smoke & 74,000+ differential fuzzing suite (vs Edlib, WFA2-lib, Parasail)
make py-test

# Run short-read & long-read (1k / 10k / 100k bp) native and cross-library benchmarks
make bench
```

---

## Repository Layout

```text
LeanAlign/
├── LeanAlign/
│   ├── Kernel/        # Layer 0: Path validity, RLE CIGAR & affine FSM equivalence
│   ├── Spec/          # Layer 1: Declarative optimality specs & metric meta-theorems
│   ├── RefDP/         # Layer 2: Pure functional DP, Ukkonen band, Hirschberg & WFA duality
│   ├── Primitives/    # Dual-track BitVec `bv_decide` lemmas & coarse-grained SIMD specs
│   ├── ExecDP/        # Layer 3: Bit-parallel Myers, Gotoh SIMD, Exact WFA & Linear BiWFA
│   └── FFI/           # `@[export]` C ABI boundary & top-level certification theorems
├── LeanAlignTest/     # Executable Lean test runner & automated axiom whitelist auditor
├── c/                 # Standalone C11 library (`leanalign.h`), Workspace arena, SIMD kernels & C++17 header
├── python/            # Zero-copy Python C-extension (`leanalign`) & differential fuzzing suite
└── benchmarks/        # Native C11 and cross-library (`Edlib`, `WFA2-lib`, `Parasail`) benchmarks
```
