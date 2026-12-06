import LeanAlign.Kernel
import LeanAlign.Spec
import LeanAlign.RefDP
import LeanAlign.Primitives.Simd
import LeanAlign.ExecDP

namespace LeanAlign.FFI

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP
open LeanAlign.Primitives
open LeanAlign.ExecDP

/-!
# FFI C ABI Boundary & End-to-End Top-Level Correctness Theorems (M4)

Exposes C-callable `@[export]` entrypoints with explicit boundary/overflow/threshold status codes
(never panicking or aborting across FFI), backed by:
- Ukkonen Banded Myers (`k`-threshold pruning + exponential doubling) & Hirschberg $O(n+m)$ CIGAR traceback
- Multi-block Myers semi-global engine (`SHW` / `HW`)
- Exact Gap-Affine WFA & Linear-Space Bidirectional WFA (`BiWFA`, $O(s)$ workspace memory)
- Narrow-Lane / Workspace SIMD Gotoh engine (`NW` / `SW` / `BLOSUM62` / `CUSTOM_MATRIX`)
together with machine-checked end-to-end correctness theorems directly on the exported functions.
-/

def versionString : String := "0.5.0-m4"

def statusOk                : UInt64 := 0
def statusLengthMismatch    : UInt64 := 1
def statusInvalidArgument   : UInt64 := 2
def statusUnsupportedMode   : UInt64 := 5
def statusSequenceTooLong   : UInt64 := 6
def statusThresholdExceeded : UInt64 := 9

/-- Uniform 2-object + 7-scalar constructor returned across the Lean-C ABI.
    Object slots:
      0: `cigar : String`
      1: `locationsBytes : ByteArray` (packed little-endian `(tStart : UInt64, tEnd : UInt64)` pairs)
    Scalar offsets `2 * sizeof(void*) + 8 * k` (`k = 0..6`):
      0: `status`      (`UInt64`)
      1: `score`       (`Int64`)
      2: `distance`    (`UInt64`)
      3: `queryStart`  (`UInt64`)
      4: `queryEnd`    (`UInt64`)
      5: `targetStart` (`UInt64`)
      6: `targetEnd`   (`UInt64`) -/
structure RawAlignResult where
  status         : UInt64
  score          : Int64
  distance       : UInt64
  queryStart     : UInt64
  queryEnd       : UInt64
  targetStart    : UInt64
  targetEnd      : UInt64
  cigar          : String
  locationsBytes : ByteArray

private def mkErrorResult (st : UInt64) : RawAlignResult :=
  { status := st, score := 0, distance := 0,
    queryStart := 0, queryEnd := 0, targetStart := 0, targetEnd := 0,
    cigar := "", locationsBytes := ByteArray.empty }

private def packLocationsLoop (locs : @& Array (Nat × Nat)) (i : Nat) (out : ByteArray) : ByteArray :=
  if hi : i < locs.size then
    let (ts, te) := locs[i]'hi
    let out1 := Simd.pushU64LE out (UInt64.ofNat ts)
    let out2 := Simd.pushU64LE out1 (UInt64.ofNat te)
    packLocationsLoop locs (i + 1) out2
  else
    out
termination_by locs.size - i

@[inline]
def packLocationsBytes (locs : @& Array (Nat × Nat)) : ByteArray :=
  if locs.size == 0 then
    ByteArray.empty
  else
    packLocationsLoop locs 0 (ByteArray.emptyWithCapacity (16 * locs.size))

@[export leanalign_core_version]
def coreVersion (_ : Unit) : String :=
  versionString

/-- Exported Levenshtein edit distance powered by Ukkonen banded 64-bit / SIMD Myers + LCP/LCS skip.
    Returns exact distance `>= 0` when `q.size + t.size < UInt32.size`, or `-2` if too long. -/
@[export leanalign_core_levenshtein_distance]
def coreLevenshteinDistance (q : ByteArray) (t : ByteArray) : Int64 :=
  if hBound : q.size + t.size < UInt32.size then
    Int64.ofNat (execUkkonenMyersDist q t hBound).toNat
  else
    -2

/-- Exported Edlib-compatible unit-cost Myers alignment entrypoint:
    `mode`: `0 = NW` (Global), `1 = SHW` (Prefix Semi-Global), `2 = HW` (Infix Semi-Global)
    `task`: `0 = DISTANCE`, `1 = LOC`, `2 = PATH`
    `cigarFormat`: `0 = EXTENDED` (`=`, `X`, `I`, `D`), `1 = CLASSIC` (`M`, `I`, `D`) -/
@[export leanalign_core_align]
def coreAlign (q : ByteArray) (t : ByteArray)
    (mode : UInt8) (task : UInt8) (cigarFormat : UInt8) : RawAlignResult :=
  if mode > 2 then
    mkErrorResult statusUnsupportedMode
  else if task > 2 || cigarFormat > 1 then
    mkErrorResult statusInvalidArgument
  else if hBound : q.size + t.size < UInt32.size then
    let out := execMyersAlign q t mode task cigarFormat hBound
    let distNat := out.distance.toNat
    let locsBytes := if task == 0 then ByteArray.empty else packLocationsBytes out.locations
    { status         := statusOk
      score          := -(Int64.ofNat distNat)
      distance       := UInt64.ofNat distNat
      queryStart     := 0
      queryEnd       := UInt64.ofNat q.size
      targetStart    := UInt64.ofNat out.tStart
      targetEnd      := UInt64.ofNat out.tEnd
      cigar          := out.cigar
      locationsBytes := locsBytes }
  else
    mkErrorResult statusSequenceTooLong

/-- Exported M4 extended unit-cost Myers + Ukkonen `k`-threshold + Hirschberg linear-space entrypoint:
    - `maxDistance < 0`: unbounded exact search (`execUkkonenMyersDist` / `execHirschbergAlign` in `NW`,
      `execMyersAlign` in `SHW`/`HW`).
    - `maxDistance >= 0`: exact `k`-threshold pruning (`statusThresholdExceeded` iff `optimalDist > k`).
    - `backend`: `0 = AUTO`, `1 = MYERS` (`> 1` returns `statusUnsupportedMode` / `statusInvalidArgument`). -/
@[export leanalign_core_align_ex]
def coreAlignEx (q : ByteArray) (t : ByteArray)
    (mode : UInt8) (task : UInt8) (cigarFormat : UInt8)
    (maxDistance : Int64) (backend : UInt8) : RawAlignResult :=
  if backend > 3 then
    mkErrorResult statusInvalidArgument
  else if backend > 1 then
    mkErrorResult statusUnsupportedMode
  else if mode > 2 then
    mkErrorResult statusUnsupportedMode
  else if task > 2 || cigarFormat > 1 then
    mkErrorResult statusInvalidArgument
  else if hBound : q.size + t.size < UInt32.size then
    if mode == 0 then
      if maxDistance ≥ 0 then
        let k := maxDistance.toInt.toNat
        match execMyersKThreshold q t k hBound with
        | none =>
          mkErrorResult statusThresholdExceeded
        | some d32 =>
          if task < 2 then
            let distNat := d32.toNat
            let locsBytes := if task == 1 then packLocationsBytes #[(0, t.size)] else ByteArray.empty
            { status         := statusOk
              score          := -(Int64.ofNat distNat)
              distance       := UInt64.ofNat distNat
              queryStart     := 0
              queryEnd       := UInt64.ofNat q.size
              targetStart    := 0
              targetEnd      := UInt64.ofNat t.size
              cigar          := ""
              locationsBytes := locsBytes }
          else
            let out := execHirschbergAlign q t cigarFormat hBound
            let distNat := out.distance.toNat
            { status         := statusOk
              score          := -(Int64.ofNat distNat)
              distance       := UInt64.ofNat distNat
              queryStart     := 0
              queryEnd       := UInt64.ofNat q.size
              targetStart    := 0
              targetEnd      := UInt64.ofNat t.size
              cigar          := out.cigar
              locationsBytes := packLocationsBytes #[(0, t.size)] }
      else
        if task < 2 then
          let distNat := (execUkkonenMyersDist q t hBound).toNat
          let locsBytes := if task == 1 then packLocationsBytes #[(0, t.size)] else ByteArray.empty
          { status         := statusOk
            score          := -(Int64.ofNat distNat)
            distance       := UInt64.ofNat distNat
            queryStart     := 0
            queryEnd       := UInt64.ofNat q.size
            targetStart    := 0
            targetEnd      := UInt64.ofNat t.size
            cigar          := ""
            locationsBytes := locsBytes }
        else
          let out := execHirschbergAlign q t cigarFormat hBound
          let distNat := out.distance.toNat
          { status         := statusOk
            score          := -(Int64.ofNat distNat)
            distance       := UInt64.ofNat distNat
            queryStart     := 0
            queryEnd       := UInt64.ofNat q.size
            targetStart    := 0
            targetEnd      := UInt64.ofNat t.size
            cigar          := out.cigar
            locationsBytes := packLocationsBytes #[(0, t.size)] }
    else
      let out := execMyersAlign q t mode task cigarFormat hBound
      let distNat := out.distance.toNat
      if maxDistance ≥ 0 && distNat > maxDistance.toInt.toNat then
        mkErrorResult statusThresholdExceeded
      else
        let locsBytes := if task == 0 then ByteArray.empty else packLocationsBytes out.locations
        { status         := statusOk
          score          := -(Int64.ofNat distNat)
          distance       := UInt64.ofNat distNat
          queryStart     := 0
          queryEnd       := UInt64.ofNat q.size
          targetStart    := UInt64.ofNat out.tStart
          targetEnd      := UInt64.ofNat out.tEnd
          cigar          := out.cigar
          locationsBytes := locsBytes }
  else
    mkErrorResult statusSequenceTooLong

/-- Resolve `(SubModel32, subSpec : ByteArray)` with zero 256 KB copying:
    - `scoreModel = 1` (`AFFINE`): 8-byte compact `encodeSimpleSubSpec` ($O(1)$)
    - `scoreModel = 2` (`BLOSUM62`): persistent static `blosum62MatBytes` ($O(1)$)
    - `scoreModel = 3` (`CUSTOM_MATRIX`): zero-copy `mkCustomBytesSubModel?` -/
def resolveSubModelSpec? (scoreModel : UInt8) (matchScore : Int64) (mismatchPenalty : UInt64)
    (customMatrixBytes : ByteArray) :
    Option { p : SubModel32 × ByteArray // SubSpecMatches p.1 p.2 } :=
  if scoreModel == 1 then
    let mInt := matchScore.toInt
    let xNat := mismatchPenalty.toNat
    if -536870911 ≤ mInt && mInt ≤ 536870911 && xNat ≤ 536870911 then
      let m32 := Int32.ofInt mInt
      let x32 := Int32.ofInt (-(Int.ofNat xNat))
      some ⟨(simpleSubModel m32 x32, encodeSimpleSubSpec m32 x32),
            encodeSimpleSubSpec_matches m32 x32⟩
    else
      none
  else if scoreModel == 2 then
    some ⟨(blosum62SubModel, blosum62MatBytes), blosum62MatBytes_matches⟩
  else if scoreModel == 3 then
    match mkCustomBytesSubModel? customMatrixBytes with
    | some ⟨sm, hMatch⟩ => some ⟨(sm, customMatrixBytes), hMatch⟩
    | none => none
  else
    none

instance (sm : SubModel32) (o e n m : Nat) : Decidable (SafeGotohBound sm o e n m) :=
  inferInstanceAs (Decidable ((n + m + 1) * (sm.maxAbs + o + e) ≤ scoreLimit))

/-- Exported M3 Gotoh affine-gap alignment entrypoint (`NW` global & `SW` local):
    - `DISTANCE` (`task = 0`) uses Narrow-Lane SIMD (`8-bit -> 16-bit -> Int32` lossless fallback)
      for `SW` (`mode = 3`) and Workspace/SIMD fast score for `NW` (`mode = 0`).
    - `LOC` / `PATH` (`task = 1, 2`) reconstructs verified coordinates and Extended/Classic CIGAR. -/
@[export leanalign_core_gotoh_align]
def coreGotohAlign
    (q : ByteArray) (t : ByteArray)
    (mode : UInt8) (task : UInt8) (cigarFormat : UInt8)
    (scoreModel : UInt8) (softClip : UInt8)
    (matchScore : Int64) (mismatchPenalty : UInt64)
    (gapOpen : UInt64) (gapExtend : UInt64)
    (customMatrixBytes : ByteArray) : RawAlignResult :=
  if mode != 0 && mode != 3 then
    mkErrorResult statusUnsupportedMode
  else if task > 2 || cigarFormat > 1 then
    mkErrorResult statusInvalidArgument
  else
    match resolveSubModelSpec? scoreModel matchScore mismatchPenalty customMatrixBytes with
    | none =>
      mkErrorResult statusInvalidArgument
    | some ⟨(sm, subSpec), hSpec⟩ =>
      let o := gapOpen.toNat
      let e := gapExtend.toNat
      if hSafe : SafeGotohBound sm o e q.size t.size then
        if mode == 0 then
          if task < 2 then
            let s32 := execGotohGlobalScoreSimd sm subSpec hSpec o e q t hSafe
            let locsBytes := if task == 1 then packLocationsBytes #[(0, t.size)] else ByteArray.empty
            { status         := statusOk
              score          := Int64.ofInt s32.toInt
              distance       := 0
              queryStart     := 0
              queryEnd       := UInt64.ofNat q.size
              targetStart    := 0
              targetEnd      := UInt64.ofNat t.size
              cigar          := ""
              locationsBytes := locsBytes }
          else
            let out := execGotohGlobalAlign sm o e q t hSafe (classicCigar := (cigarFormat == 1))
            { status         := statusOk
              score          := Int64.ofInt out.score.toInt
              distance       := 0
              queryStart     := 0
              queryEnd       := UInt64.ofNat q.size
              targetStart    := 0
              targetEnd      := UInt64.ofNat t.size
              cigar          := out.cigar
              locationsBytes := packLocationsBytes #[(0, t.size)] }
        else
          if task == 0 then
            let s32 := execGotohLocalScoreSimd sm subSpec hSpec o e q t hSafe
            { status         := statusOk
              score          := Int64.ofInt s32.toInt
              distance       := 0
              queryStart     := 0
              queryEnd       := 0
              targetStart    := 0
              targetEnd      := 0
              cigar          := ""
              locationsBytes := ByteArray.empty }
          else if task == 1 then
            let lt := execGotohLocalTrace sm o e q t hSafe
            { status         := statusOk
              score          := Int64.ofInt lt.score.toInt
              distance       := 0
              queryStart     := UInt64.ofNat lt.qStart
              queryEnd       := UInt64.ofNat lt.qEnd
              targetStart    := UInt64.ofNat lt.tStart
              targetEnd      := UInt64.ofNat lt.tEnd
              cigar          := ""
              locationsBytes := packLocationsBytes #[(lt.tStart, lt.tEnd)] }
          else
            let out := execGotohLocalAlign sm o e q t hSafe
                         (classicCigar := (cigarFormat == 1))
                         (includeSoftClip := (softClip != 0))
            { status         := statusOk
              score          := Int64.ofInt out.score.toInt
              distance       := 0
              queryStart     := UInt64.ofNat out.qStart
              queryEnd       := UInt64.ofNat out.qEnd
              targetStart    := UInt64.ofNat out.tStart
              targetEnd      := UInt64.ofNat out.tEnd
              cigar          := out.cigar
              locationsBytes := packLocationsBytes #[(out.tStart, out.tEnd)] }
      else
        mkErrorResult statusSequenceTooLong

theorem simpleSubModel_eq_uniformSubFn (M X : Nat)
    (hM : M ≤ 536870911) (hX : X ≤ 536870911) :
    (simpleSubModel (Int32.ofInt (Int.ofNat M))
                    (Int32.ofInt (-(Int.ofNat X)))).toSubFn =
      uniformSubFn M X := by
  funext a b
  unfold SubModel32.toSubFn simpleSubModel uniformSubFn
  dsimp only
  simp only [Int.ofNat_eq_natCast] at *
  by_cases hab : a == b
  · simp only [hab, ↓reduceIte]
    exact i32_ofInt_toInt (↑M) (by omega) (by omega)
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    exact i32_ofInt_toInt (-↑X) (by omega) (by omega)

/-- Resolve uniform positive-match WFA scoring model `(M ≥ 1, X, sm, subSpec)` with certified
    `SubSpecMatches sm subSpec` and `sm.toSubFn = uniformSubFn M X`. -/
def resolveWFAUniformModel? (matchScore : Int64) (mismatchPenalty : UInt64) :
    Option { t : Nat × Nat × SubModel32 × ByteArray //
      1 ≤ t.1 ∧ SubSpecMatches t.2.2.1 t.2.2.2 ∧
      t.2.2.1.toSubFn = uniformSubFn t.1 t.2.1 } :=
  let mInt := matchScore.toInt
  let xNat := mismatchPenalty.toNat
  if h : 1 ≤ mInt ∧ mInt ≤ 536870911 ∧ xNat ≤ 536870911 then
    let M := mInt.toNat
    have hM_pos : 1 ≤ M := by omega
    have hM_le : M ≤ 536870911 := by omega
    let m32 := Int32.ofInt (Int.ofNat M)
    let x32 := Int32.ofInt (-(Int.ofNat xNat))
    some ⟨(M, xNat, simpleSubModel m32 x32, encodeSimpleSubSpec m32 x32),
          hM_pos, encodeSimpleSubSpec_matches m32 x32,
          simpleSubModel_eq_uniformSubFn M xNat hM_le h.2.2⟩
  else
    none

/-- Exported M4 adaptive affine-gap alignment entrypoint (`GOTOH` vs `WFA`/`BiWFA` vs `AUTO`):
    `backend`: `0 = AUTO`, `1 = MYERS` (invalid for affine), `2 = GOTOH`, `3 = WFA`. -/
@[export leanalign_core_gotoh_align_ex]
def coreGotohAlignEx
    (q : ByteArray) (t : ByteArray)
    (mode : UInt8) (task : UInt8) (cigarFormat : UInt8)
    (scoreModel : UInt8) (softClip : UInt8)
    (matchScore : Int64) (mismatchPenalty : UInt64)
    (gapOpen : UInt64) (gapExtend : UInt64)
    (customMatrixBytes : ByteArray)
    (backend : UInt8) : RawAlignResult :=
  if backend > 3 then
    mkErrorResult statusInvalidArgument
  else if backend == 1 then
    mkErrorResult statusUnsupportedMode
  else if backend == 2 then
    coreGotohAlign q t mode task cigarFormat scoreModel softClip
      matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes
  else if backend == 3 then
    if mode != 0 || scoreModel != 1 || gapExtend == 0 then
      mkErrorResult statusUnsupportedMode
    else if task > 2 || cigarFormat > 1 then
      mkErrorResult statusInvalidArgument
    else
      match resolveWFAUniformModel? matchScore mismatchPenalty with
      | none =>
        if matchScore.toInt ≤ 0 then mkErrorResult statusUnsupportedMode
        else mkErrorResult statusInvalidArgument
      | some ⟨(M, X, sm, subSpec), _, hSpec, hSubEq⟩ =>
        let o := gapOpen.toNat
        let e := gapExtend.toNat
        if hSafe : SafeGotohBound sm o e q.size t.size then
          if task < 2 then
            let s32 := execWFAGlobalScore M X o e sm subSpec hSpec hSubEq q t hSafe 536870911
            let locsBytes := if task == 1 then packLocationsBytes #[(0, t.size)] else ByteArray.empty
            { status         := statusOk
              score          := Int64.ofInt s32.toInt
              distance       := 0
              queryStart     := 0
              queryEnd       := UInt64.ofNat q.size
              targetStart    := 0
              targetEnd      := UInt64.ofNat t.size
              cigar          := ""
              locationsBytes := locsBytes }
          else
            let (s32, _, cig) := execBiWFAAlign M X o e sm subSpec hSpec hSubEq q t hSafe
                                   536870911 (classicCigar := (cigarFormat == 1))
            { status         := statusOk
              score          := Int64.ofInt s32.toInt
              distance       := 0
              queryStart     := 0
              queryEnd       := UInt64.ofNat q.size
              targetStart    := 0
              targetEnd      := UInt64.ofNat t.size
              cigar          := cig
              locationsBytes := packLocationsBytes #[(0, t.size)] }
        else
          mkErrorResult statusSequenceTooLong
  else
    -- `backend == 0` (`AUTO`)
    if mode == 0 && scoreModel == 1 && gapExtend > 0 then
      if task > 2 || cigarFormat > 1 then
        mkErrorResult statusInvalidArgument
      else
        match resolveWFAUniformModel? matchScore mismatchPenalty with
        | none =>
          coreGotohAlign q t mode task cigarFormat scoreModel softClip
            matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes
        | some ⟨(M, X, sm, subSpec), _, hSpec, hSubEq⟩ =>
          let o := gapOpen.toNat
          let e := gapExtend.toNat
          if hSafe : SafeGotohBound sm o e q.size t.size then
            if task < 2 then
              let s32 := execWFAGlobalScore M X o e sm subSpec hSpec hSubEq q t hSafe 536870911
              let locsBytes := if task == 1 then packLocationsBytes #[(0, t.size)] else ByteArray.empty
              { status         := statusOk
                score          := Int64.ofInt s32.toInt
                distance       := 0
                queryStart     := 0
                queryEnd       := UInt64.ofNat q.size
                targetStart    := 0
                targetEnd      := UInt64.ofNat t.size
                cigar          := ""
                locationsBytes := locsBytes }
            else
              let (s32, _, cig) := execBiWFAAlign M X o e sm subSpec hSpec hSubEq q t hSafe
                                     536870911 (classicCigar := (cigarFormat == 1))
              { status         := statusOk
                score          := Int64.ofInt s32.toInt
                distance       := 0
                queryStart     := 0
                queryEnd       := UInt64.ofNat q.size
                targetStart    := 0
                targetEnd      := UInt64.ofNat t.size
                cigar          := cig
                locationsBytes := packLocationsBytes #[(0, t.size)] }
          else
            mkErrorResult statusSequenceTooLong
    else
      coreGotohAlign q t mode task cigarFormat scoreModel softClip
        matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes

/-- Exported SIMD-accelerated Hamming distance (`-1` if lengths differ). -/
@[export leanalign_core_hamming_distance]
def coreHammingDistance (q : ByteArray) (t : ByteArray) : Int64 :=
  match execHammingDistance q t with
  | some d => Int64.ofNat d
  | none   => -1

/-- Exported gap-free Hamming alignment. -/
@[export leanalign_core_hamming_align]
def coreHammingAlign (q : ByteArray) (t : ByteArray)
    (cigarMode : UInt8) (computeCigar : UInt8) : RawAlignResult :=
  if cigarMode > 1 then
    mkErrorResult statusInvalidArgument
  else if computeCigar == 0 then
    match execHammingDistance q t with
    | some d =>
      { status         := statusOk
        score          := -(Int64.ofNat d)
        distance       := UInt64.ofNat d
        queryStart     := 0
        queryEnd       := UInt64.ofNat q.size
        targetStart    := 0
        targetEnd      := UInt64.ofNat t.size
        cigar          := ""
        locationsBytes := ByteArray.empty }
    | none =>
      mkErrorResult statusLengthMismatch
  else
    match hammingAlign q t (classicCigar := (cigarMode == 1)) with
    | some out =>
      { status         := statusOk
        score          := -(Int64.ofNat out.distance)
        distance       := UInt64.ofNat out.distance
        queryStart     := UInt64.ofNat out.queryStart
        queryEnd       := UInt64.ofNat out.queryEnd
        targetStart    := UInt64.ofNat out.targetStart
        targetEnd      := UInt64.ofNat out.targetEnd
        cigar          := out.cigar
        locationsBytes := packLocationsBytes #[(0, t.size)] }
    | none =>
      mkErrorResult statusLengthMismatch

/-- Exported Extended-to-Classic CIGAR conversion accepting `(ptr, len)` `ByteArray`. -/
@[export leanalign_core_cigar_to_classic]
def coreCigarToClassic (extCigar : ByteArray) : Option String :=
  match String.fromUTF8? extCigar with
  | some s => cigarStringToClassic s
  | none   => none

/-- Diagnostic Gate 2 entrypoint comparing all 12 `@[extern]` C SIMD primitives directly against
    their `@[noinline]` pure Lean `*_pureSpec` shadows on `(q, t, subSpec, ...)`.
    Returns `0` iff all 12 outputs are bit-for-bit identical (`bit k = 1` indicates mismatch on primitive `k`). -/
@[export leanalign_core_simd_equiv_check]
def coreSimdEquivCheck
    (q : ByteArray) (t : ByteArray) (subSpec : ByteArray)
    (qOff : UInt64) (tOff : UInt64) (tLen : UInt64)
    (gapOpen : UInt32) (gapExtend : UInt32) (mode : UInt8) : UInt64 :=
  let mode3 : UInt8 := mode % 3
  let stIn : UInt8 := mode % 3
  let tc : UInt8 := (mode / 3) % 3
  let qSliceLen : UInt64 := UInt64.ofNat (q.size - min qOff.toNat q.size)
  let maxDist : UInt64 := gapOpen.toUInt64 + (tLen &&& 0x3F)
  let tx : UInt32 := if gapOpen == 0 then 2 else gapOpen + 1
  let to : UInt32 := gapOpen
  let te : UInt32 := if gapExtend == 0 then 1 else gapExtend
  let maxSteps : UInt32 := 4096
  let m0 : UInt64 :=
    if Simd.lcpSkip q qOff t tOff == Simd.lcpSkip_pureSpec q qOff t tOff then 0 else ((1 : UInt64) <<< 0)
  let m1 : UInt64 :=
    if Simd.hammingSlice q t == Simd.hammingSlice_pureSpec q t then 0 else ((1 : UInt64) <<< 1)
  let m2 : UInt64 :=
    if Simd.myersScore q t mode3 == Simd.myersScore_pureSpec q t mode3 then 0 else ((1 : UInt64) <<< 2)
  let m3 : UInt64 :=
    if Simd.myersEndScores q t mode3 == Simd.myersEndScores_pureSpec q t mode3 then 0 else ((1 : UInt64) <<< 3)
  let m4 : UInt64 :=
    if Simd.myersTraceWords q t tLen mode3 == Simd.myersTraceWords_pureSpec q t tLen mode3 then 0 else ((1 : UInt64) <<< 4)
  let m5 : UInt64 :=
    if Simd.gotohSWNarrowScore q t subSpec gapOpen gapExtend ==
         Simd.gotohSWNarrowScore_pureSpec q t subSpec gapOpen gapExtend then 0 else ((1 : UInt64) <<< 5)
  let m6 : UInt64 :=
    if Simd.gotohNWScoreFast q t subSpec gapOpen gapExtend ==
         Simd.gotohNWScoreFast_pureSpec q t subSpec gapOpen gapExtend then 0 else ((1 : UInt64) <<< 6)
  let m7 : UInt64 :=
    if Simd.lcsSkip q qOff qSliceLen t tOff tLen ==
         Simd.lcsSkip_pureSpec q qOff qSliceLen t tOff tLen then 0 else ((1 : UInt64) <<< 7)
  let m8 : UInt64 :=
    if Simd.myersBandedScore q qOff qSliceLen t tOff tLen maxDist ==
         Simd.myersBandedScore_pureSpec q qOff qSliceLen t tOff tLen maxDist then 0 else ((1 : UInt64) <<< 8)
  let m9 : UInt64 :=
    if Simd.myersHirschbergSplit q qOff qSliceLen t tOff tLen ==
         Simd.myersHirschbergSplit_pureSpec q qOff qSliceLen t tOff tLen then 0 else ((1 : UInt64) <<< 9)
  let m10 : UInt64 :=
    if Simd.wfaScoreSlice q qOff qSliceLen t tOff tLen tx to te maxSteps ==
         Simd.wfaScoreSlice_pureSpec q qOff qSliceLen t tOff tLen tx to te maxSteps then 0 else ((1 : UInt64) <<< 10)
  let m11 : UInt64 :=
    if Simd.wfaBiSplitSlice q qOff qSliceLen t tOff tLen tx to te stIn tc ==
         Simd.wfaBiSplitSlice_pureSpec q qOff qSliceLen t tOff tLen tx to te stIn tc then 0 else ((1 : UInt64) <<< 11)
  m0 ||| m1 ||| m2 ||| m3 ||| m4 ||| m5 ||| m6 ||| m7 ||| m8 ||| m9 ||| m10 ||| m11

/-- Extended M4 Gate 2 diagnostic entrypoint with explicit parameter control over Primitives 8–12
    (`lcsSkip`, `myersBandedScore`, `myersHirschbergSplit`, `wfaScoreSlice`, `wfaBiSplitSlice`). -/
@[export leanalign_core_simd_equiv_check_m4]
def coreSimdEquivCheckM4
    (q : ByteArray) (qOff qLen : UInt64)
    (t : ByteArray) (tOff tLen : UInt64)
    (maxDist : UInt64)
    (tx to te maxSteps : UInt32)
    (stIn tc : UInt8) : UInt64 :=
  let m7 : UInt64 :=
    if Simd.lcsSkip q qOff qLen t tOff tLen ==
         Simd.lcsSkip_pureSpec q qOff qLen t tOff tLen then 0 else ((1 : UInt64) <<< 7)
  let m8 : UInt64 :=
    if Simd.myersBandedScore q qOff qLen t tOff tLen maxDist ==
         Simd.myersBandedScore_pureSpec q qOff qLen t tOff tLen maxDist then 0 else ((1 : UInt64) <<< 8)
  let m9 : UInt64 :=
    if Simd.myersHirschbergSplit q qOff qLen t tOff tLen ==
         Simd.myersHirschbergSplit_pureSpec q qOff qLen t tOff tLen then 0 else ((1 : UInt64) <<< 9)
  let m10 : UInt64 :=
    if Simd.wfaScoreSlice q qOff qLen t tOff tLen tx to te maxSteps ==
         Simd.wfaScoreSlice_pureSpec q qOff qLen t tOff tLen tx to te maxSteps then 0 else ((1 : UInt64) <<< 10)
  let m11 : UInt64 :=
    if Simd.wfaBiSplitSlice q qOff qLen t tOff tLen tx to te stIn tc ==
         Simd.wfaBiSplitSlice_pureSpec q qOff qLen t tOff tLen tx to te stIn tc then 0 else ((1 : UInt64) <<< 11)
  m7 ||| m8 ||| m9 ||| m10 ||| m11

/-! ## End-to-End Top-Level Correctness Theorems for `@[export]` Functions -/

private theorem cigarFmt_not_gt_one {cigarFormat : UInt8} (hfmt : cigarFormat ≤ 1) :
    decide (cigarFormat > 1) = false := by
  simp only [gt_iff_lt, decide_eq_false_iff_not]
  intro hlt
  have h1 : 1 < cigarFormat.toNat := UInt8.lt_iff_toNat_lt.mp hlt
  have h2 : cigarFormat.toNat ≤ 1 := UInt8.le_iff_toNat_le.mp hfmt
  omega

/-- End-to-end correctness theorem for `@[export leanalign_core_levenshtein_distance]`. -/
theorem coreLevenshteinDistance_isOptimal (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    ∃ d : Nat,
      coreLevenshteinDistance q t = Int64.ofNat d ∧
      IsOptimalEditDistance (bytesToList q) (bytesToList t) d := by
  unfold coreLevenshteinDistance
  simp only [hBound, ↓reduceDIte]
  exact ⟨(execUkkonenMyersDist q t hBound).toNat, rfl, execUkkonenMyersDist_isOptimal q t hBound⟩

/-- End-to-end overflow guard theorem for `@[export leanalign_core_levenshtein_distance]`. -/
theorem coreLevenshteinDistance_overflow_safe (q t : ByteArray)
    (hOver : ¬(q.size + t.size < UInt32.size)) :
    coreLevenshteinDistance q t = -2 := by
  unfold coreLevenshteinDistance
  simp [hOver]

/-- End-to-end correctness theorem for `@[export leanalign_core_align]` in `NW` `PATH` mode (`mode = 0, task = 2`). -/
theorem coreAlign_nw_path_certified (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (cigarFormat : UInt8) (hfmt : cigarFormat ≤ 1) :
    let res := coreAlign q t 0 2 cigarFormat
    ∃ (d : Nat) (tr : Trace),
      res.status = statusOk ∧
      res.distance = UInt64.ofNat d ∧
      IsOptimalEditDistance (bytesToList q) (bytesToList t) d ∧
      ValidGlobalTrace (bytesToList q) (bytesToList t) tr ∧
      traceEditCost tr = d ∧
      (∀ tr' : Trace, ValidGlobalTrace (bytesToList q) (bytesToList t) tr' → traceEditCost tr ≤ traceEditCost tr') ∧
      runsToTrace (traceToRuns tr) = tr ∧
      res.cigar = traceToCigar tr (cigarFormat == 1) := by
  have hm_gt : ¬((0 : UInt8) > 2) := by decide
  have ht_gt : ¬((2 : UInt8) > 2) := by decide
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  let out := execMyersAlign q t 0 2 cigarFormat hBound
  have hcigar : out.cigar = traceToCigar out.trace (cigarFormat == 1) := by
    unfold out execMyersAlign; rfl
  rcases execMyersAlign_nw_certified q t cigarFormat hBound with ⟨hOpt, hV, hC⟩
  dsimp only
  unfold coreAlign
  simp only [hm_gt, ht_gt, hfmt_gt, ↓reduceIte, hBound, ↓reduceDIte]
  refine ⟨out.distance.toNat, out.trace, rfl, rfl, hOpt, hV, hC, ?_, runsToTrace_traceToRuns out.trace, hcigar⟩
  intro tr' hv'
  rw [hC]
  exact hOpt.2 tr' hv'

/-- End-to-end correctness theorem for `@[export leanalign_core_align]` in `SHW` (Prefix Semi-Global)
    `PATH` mode (`mode = 1, task = 2`). -/
theorem coreAlign_shw_path_certified (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (cigarFormat : UInt8) (hfmt : cigarFormat ≤ 1) :
    let res := coreAlign q t 1 2 cigarFormat
    ∃ (d tEnd : Nat) (tr : Trace),
      res.status = statusOk ∧
      res.distance = UInt64.ofNat d ∧
      res.targetStart = 0 ∧
      res.targetEnd = UInt64.ofNat tEnd ∧
      IsOptimalPrefixDistance (bytesToList q) (bytesToList t) d ∧
      ValidPrefixTrace (bytesToList q) (bytesToList t) tEnd tr ∧
      traceEditCost tr = d ∧
      runsToTrace (traceToRuns tr) = tr ∧
      res.cigar = traceToCigar tr (cigarFormat == 1) := by
  have hm_gt : ¬((1 : UInt8) > 2) := by decide
  have ht_gt : ¬((2 : UInt8) > 2) := by decide
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  let out := execMyersAlign q t 1 2 cigarFormat hBound
  have hts0 : out.tStart = 0 := by unfold out execMyersAlign; rfl
  have hcigar : out.cigar = traceToCigar out.trace (cigarFormat == 1) := by
    unfold out execMyersAlign; rfl
  rcases execMyersAlign_shw_certified q t cigarFormat hBound with ⟨hOpt, hV, hC⟩
  dsimp only
  unfold coreAlign
  simp only [hm_gt, ht_gt, hfmt_gt, ↓reduceIte, hBound, ↓reduceDIte]
  refine ⟨out.distance.toNat, out.tEnd, out.trace, rfl, rfl, ?_, rfl, hOpt, hV, hC,
          runsToTrace_traceToRuns out.trace, hcigar⟩
  change UInt64.ofNat out.tStart = 0
  rw [hts0]; rfl

/-- End-to-end correctness theorem for `@[export leanalign_core_align]` in `HW` (Infix Semi-Global)
    `PATH` mode (`mode = 2, task = 2`). -/
theorem coreAlign_hw_path_certified (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (cigarFormat : UInt8) (hfmt : cigarFormat ≤ 1) :
    let res := coreAlign q t 2 2 cigarFormat
    ∃ (d tStart tEnd : Nat) (tr : Trace),
      res.status = statusOk ∧
      res.distance = UInt64.ofNat d ∧
      res.targetStart = UInt64.ofNat tStart ∧
      res.targetEnd = UInt64.ofNat tEnd ∧
      IsOptimalInfixDistance (bytesToList q) (bytesToList t) d ∧
      ValidInfixTrace (bytesToList q) (bytesToList t) tStart tEnd tr ∧
      traceEditCost tr = d ∧
      runsToTrace (traceToRuns tr) = tr ∧
      res.cigar = traceToCigar tr (cigarFormat == 1) := by
  have hm_gt : ¬((2 : UInt8) > 2) := by decide
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  let out := execMyersAlign q t 2 2 cigarFormat hBound
  have hempty_cigar : "" = traceToCigar [] (cigarFormat == 1) := by
    unfold traceToCigar; split <;> rfl
  have hcigar : out.cigar = traceToCigar out.trace (cigarFormat == 1) := by
    dsimp only [out, execMyersAlign]
    repeat' (first | rfl | exact hempty_cigar | split)
  rcases execMyersAlign_hw_certified q t cigarFormat hBound with ⟨hOpt, hV, hC⟩
  dsimp only
  unfold coreAlign
  simp only [hm_gt, hfmt_gt, ↓reduceIte, hBound, ↓reduceDIte]
  exact ⟨out.distance.toNat, out.tStart, out.tEnd, out.trace, rfl, rfl, rfl, rfl,
         hOpt, hV, hC, runsToTrace_traceToRuns out.trace, hcigar⟩

/-- End-to-end certification theorem for `@[export leanalign_core_gotoh_align]` in Global (`NW`, `mode = 0`)
    SIMD `DISTANCE` (`task = 0`) mode. -/
theorem coreGotohAlign_nw_score_certified
    (q t : ByteArray) (cigarFormat scoreModel softClip : UInt8)
    (matchScore : Int64) (mismatchPenalty gapOpen gapExtend : UInt64)
    (customMatrixBytes : ByteArray)
    (sm : SubModel32) (subSpec : ByteArray) (hSpec : SubSpecMatches sm subSpec)
    (hfmt : cigarFormat ≤ 1)
    (hModel : resolveSubModelSpec? scoreModel matchScore mismatchPenalty customMatrixBytes =
                some ⟨(sm, subSpec), hSpec⟩)
    (hSafe : SafeGotohBound sm gapOpen.toNat gapExtend.toNat q.size t.size) :
    let res := coreGotohAlign q t 0 0 cigarFormat scoreModel softClip
                 matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes
    ∃ s : Int,
      res.status = statusOk ∧
      res.score = Int64.ofInt s ∧
      IsOptimalAffineGlobal sm.toSubFn gapOpen.toNat gapExtend.toNat (bytesToList q) (bytesToList t) s := by
  have hmode_chk : (((0 : UInt8) != 0 && (0 : UInt8) != 3)) = false := rfl
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  have hmode0 : ((0 : UInt8) == 0) = true := rfl
  have htask_lt : (0 : UInt8) < 2 := by decide
  have htask_gt : ¬((0 : UInt8) > 2) := by decide
  let s32 := execGotohGlobalScoreSimd sm subSpec hSpec gapOpen.toNat gapExtend.toNat q t hSafe
  dsimp only
  unfold coreGotohAlign
  simp only [hmode_chk, htask_gt, hfmt_gt, Bool.false_eq_true, ↓reduceIte,
             hModel, hSafe, ↓reduceDIte, hmode0, htask_lt]
  exact ⟨s32.toInt, rfl, rfl,
         execGotohGlobalScoreSimd_isOptimal sm subSpec hSpec gapOpen.toNat gapExtend.toNat q t hSafe⟩

/-- End-to-end certification theorem for `@[export leanalign_core_gotoh_align]` in Local (`SW`, `mode = 3`)
    Narrow-Lane SIMD `DISTANCE` (`task = 0`) mode (including lossless `Int32` fallback on saturation!). -/
theorem coreGotohAlign_sw_score_certified
    (q t : ByteArray) (cigarFormat scoreModel softClip : UInt8)
    (matchScore : Int64) (mismatchPenalty gapOpen gapExtend : UInt64)
    (customMatrixBytes : ByteArray)
    (sm : SubModel32) (subSpec : ByteArray) (hSpec : SubSpecMatches sm subSpec)
    (hfmt : cigarFormat ≤ 1)
    (hModel : resolveSubModelSpec? scoreModel matchScore mismatchPenalty customMatrixBytes =
                some ⟨(sm, subSpec), hSpec⟩)
    (hSafe : SafeGotohBound sm gapOpen.toNat gapExtend.toNat q.size t.size) :
    let res := coreGotohAlign q t 3 0 cigarFormat scoreModel softClip
                 matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes
    ∃ s : Int,
      res.status = statusOk ∧
      res.score = Int64.ofInt s ∧
      0 ≤ s ∧
      IsOptimalAffineLocal sm.toSubFn gapOpen.toNat gapExtend.toNat (bytesToList q) (bytesToList t) s := by
  have hmode_chk : (((3 : UInt8) != 0 && (3 : UInt8) != 3)) = false := rfl
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  have hmode0 : ((3 : UInt8) == 0) = false := rfl
  have htask0 : ((0 : UInt8) == 0) = true := rfl
  have htask_gt : ¬((0 : UInt8) > 2) := by decide
  let s32 := execGotohLocalScoreSimd sm subSpec hSpec gapOpen.toNat gapExtend.toNat q t hSafe
  have hOpt := execGotohLocalScoreSimd_isOptimal sm subSpec hSpec gapOpen.toNat gapExtend.toNat q t hSafe
  dsimp only
  unfold coreGotohAlign
  simp only [hmode_chk, htask_gt, hfmt_gt, Bool.false_eq_true, ↓reduceIte,
             hModel, hSafe, ↓reduceDIte, hmode0, htask0]
  exact ⟨s32.toInt, rfl, rfl, hOpt.nonneg, hOpt⟩

/-- End-to-end certification theorem for `@[export leanalign_core_gotoh_align]` in Global (`NW`, `mode = 0`)
    `PATH` (`task = 2`) mode under any resolved `(SubModel32, subSpec)`. -/
theorem coreGotohAlign_nw_path_certified
    (q t : ByteArray) (cigarFormat scoreModel softClip : UInt8)
    (matchScore : Int64) (mismatchPenalty gapOpen gapExtend : UInt64)
    (customMatrixBytes : ByteArray)
    (sm : SubModel32) (subSpec : ByteArray) (hSpec : SubSpecMatches sm subSpec)
    (hfmt : cigarFormat ≤ 1)
    (hModel : resolveSubModelSpec? scoreModel matchScore mismatchPenalty customMatrixBytes =
                some ⟨(sm, subSpec), hSpec⟩)
    (hSafe : SafeGotohBound sm gapOpen.toNat gapExtend.toNat q.size t.size) :
    let res := coreGotohAlign q t 0 2 cigarFormat scoreModel softClip
                 matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes
    ∃ (s : Int) (tr : Trace),
      res.status = statusOk ∧
      res.score = Int64.ofInt s ∧
      IsOptimalAffineGlobal sm.toSubFn gapOpen.toNat gapExtend.toNat (bytesToList q) (bytesToList t) s ∧
      ValidGlobalTrace (bytesToList q) (bytesToList t) tr ∧
      traceAffineScore sm.toSubFn gapOpen.toNat gapExtend.toNat (bytesToList q) (bytesToList t) tr = s ∧
      runsToTrace (traceToRuns tr) = tr ∧
      res.cigar = traceToCigar tr (cigarFormat == 1) := by
  have hmode_chk : (((0 : UInt8) != 0 && (0 : UInt8) != 3)) = false := rfl
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  have hmode0 : ((0 : UInt8) == 0) = true := rfl
  have htask_lt : ¬((2 : UInt8) < 2) := by decide
  have htask_gt : ¬((2 : UInt8) > 2) := by decide
  let pair := execGotohGlobalTrace sm gapOpen.toNat gapExtend.toNat q t hSafe
  have hres : coreGotohAlign q t 0 2 cigarFormat scoreModel softClip
      matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes =
      { status         := statusOk
        score          := Int64.ofInt pair.1.toInt
        distance       := 0
        queryStart     := 0
        queryEnd       := UInt64.ofNat q.size
        targetStart    := 0
        targetEnd      := UInt64.ofNat t.size
        cigar          := traceToCigar pair.2 (cigarFormat == 1)
        locationsBytes := packLocationsBytes #[(0, t.size)] } := by
    unfold coreGotohAlign execGotohGlobalAlign
    simp only [hmode_chk, htask_gt, Bool.false_eq_true, ↓reduceIte, hfmt_gt,
               hModel, hSafe, ↓reduceDIte, hmode0, pair]
    rfl
  dsimp only
  rw [hres]
  rcases execGotohGlobalTrace_valid_and_optimal sm gapOpen.toNat gapExtend.toNat q t hSafe with
    ⟨hvalid, hscore, hopt⟩
  exact ⟨pair.1.toInt, pair.2, rfl, rfl, hopt, hvalid, hscore, runsToTrace_traceToRuns pair.2, rfl⟩

/-- End-to-end certification theorem for `@[export leanalign_core_gotoh_align]` in Local (`SW`, `mode = 3`)
    `PATH` (`task = 2`) mode with `'S'` soft-clipping (`softClip = 1`). -/
theorem coreGotohAlign_sw_path_certified
    (q t : ByteArray) (cigarFormat scoreModel : UInt8)
    (matchScore : Int64) (mismatchPenalty gapOpen gapExtend : UInt64)
    (customMatrixBytes : ByteArray)
    (sm : SubModel32) (subSpec : ByteArray) (hSpec : SubSpecMatches sm subSpec)
    (hfmt : cigarFormat ≤ 1)
    (hModel : resolveSubModelSpec? scoreModel matchScore mismatchPenalty customMatrixBytes =
                some ⟨(sm, subSpec), hSpec⟩)
    (hSafe : SafeGotohBound sm gapOpen.toNat gapExtend.toNat q.size t.size) :
    let res := coreGotohAlign q t 3 2 cigarFormat scoreModel 1
                 matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes
    ∃ (s : Int) (qs qe ts te : Nat) (tr : Trace),
      res.status = statusOk ∧
      res.score = Int64.ofInt s ∧
      0 ≤ s ∧
      res.queryStart = UInt64.ofNat qs ∧
      res.queryEnd = UInt64.ofNat qe ∧
      res.targetStart = UInt64.ofNat ts ∧
      res.targetEnd = UInt64.ofNat te ∧
      IsOptimalAffineLocal sm.toSubFn gapOpen.toNat gapExtend.toNat (bytesToList q) (bytesToList t) s ∧
      ValidLocalTrace (bytesToList q) (bytesToList t) qs qe ts te tr ∧
      localTraceScore sm.toSubFn gapOpen.toNat gapExtend.toNat (bytesToList q) (bytesToList t) ts te tr = s ∧
      runsToTrace (traceToRuns tr) = tr ∧
      res.cigar = traceToCigar tr (cigarFormat == 1) := by
  have hmode_chk : (((3 : UInt8) != 0 && (3 : UInt8) != 3)) = false := rfl
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  have hmode0 : ((3 : UInt8) == 0) = false := rfl
  have htask0 : ((2 : UInt8) == 0) = false := rfl
  have htask1 : ((2 : UInt8) == 1) = false := rfl
  have htask_gt : ¬((2 : UInt8) > 2) := by decide
  have hsc : ((1 : UInt8) != 0) = true := rfl
  let lt := execGotohLocalTrace sm gapOpen.toNat gapExtend.toNat q t hSafe
  have hres : coreGotohAlign q t 3 2 cigarFormat scoreModel 1
      matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes =
      { status         := statusOk
        score          := Int64.ofInt lt.score.toInt
        distance       := 0
        queryStart     := UInt64.ofNat lt.qStart
        queryEnd       := UInt64.ofNat lt.qEnd
        targetStart    := UInt64.ofNat lt.tStart
        targetEnd      := UInt64.ofNat lt.tEnd
        cigar          := traceToCigar lt.fullTr (cigarFormat == 1)
        locationsBytes := packLocationsBytes #[(lt.tStart, lt.tEnd)] } := by
    unfold coreGotohAlign execGotohLocalAlign
    simp only [hmode_chk, htask_gt, Bool.false_eq_true, ↓reduceIte, hfmt_gt,
               hModel, hSafe, ↓reduceDIte, hmode0, htask0, htask1, hsc, lt]
    rfl
  dsimp only
  rw [hres]
  rcases execGotohLocalTrace_valid_and_optimal sm gapOpen.toNat gapExtend.toNat q t hSafe with
    ⟨hvalid, hscore, hopt⟩
  exact ⟨lt.score.toInt, lt.qStart, lt.qEnd, lt.tStart, lt.tEnd, lt.fullTr,
         rfl, rfl, hopt.nonneg, rfl, rfl, rfl, rfl, hopt, hvalid, hscore,
         runsToTrace_traceToRuns lt.fullTr, rfl⟩

/-- End-to-end correctness theorem for `@[export leanalign_core_hamming_distance]`. -/
theorem coreHammingDistance_exact (q t : ByteArray) :
    coreHammingDistance q t =
      match hammingDistance q t with
      | some d => Int64.ofNat d
      | none   => -1 := by
  unfold coreHammingDistance
  rw [execHammingDistance_eq_hammingDistance]

/-! ## M4 End-to-End Top-Level Certification Theorems (`coreAlignEx` & `coreGotohAlignEx`) -/

/-- End-to-end `k`-threshold dichotomy certification theorem for `@[export leanalign_core_align_ex]`
    in Global `NW` `DISTANCE` mode (`mode = 0, task = 0, maxDistance >= 0`):
    - Either returns `statusThresholdExceeded` and certifies `maxDistance.toInt.toNat < d` for the optimal `d`,
    - Or returns `statusOk` with exact `d <= maxDistance.toInt.toNat` and `IsOptimalEditDistance`. -/
theorem coreAlignEx_nw_k_distance_certified (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (cigarFormat : UInt8) (hfmt : cigarFormat ≤ 1)
    (maxDistance : Int64) (hk_nn : maxDistance ≥ 0) :
    let res := coreAlignEx q t 0 0 cigarFormat maxDistance 0
    (res.status = statusThresholdExceeded ∧
      ∀ d, IsOptimalEditDistance (bytesToList q) (bytesToList t) d → maxDistance.toInt.toNat < d) ∨
    (∃ d : Nat,
      res.status = statusOk ∧
      d ≤ maxDistance.toInt.toNat ∧
      res.distance = UInt64.ofNat d ∧
      IsOptimalEditDistance (bytesToList q) (bytesToList t) d) := by
  have hb_gt3 : ¬((0 : UInt8) > 3) := by decide
  have hb_gt1 : ¬((0 : UInt8) > 1) := by decide
  have hm_gt2 : ¬((0 : UInt8) > 2) := by decide
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  have hm0 : ((0 : UInt8) == 0) = true := rfl
  have ht_lt2 : (0 : UInt8) < 2 := by decide
  let k := maxDistance.toInt.toNat
  have hCert := execMyersKThreshold_certified q t k hBound
  dsimp only
  unfold coreAlignEx
  simp only [hb_gt3, hb_gt1, hm_gt2, hfmt_gt, ↓reduceIte, hBound, ↓reduceDIte, hm0, hk_nn]
  cases hThr : execMyersKThreshold q t k hBound with
  | none =>
    rw [hThr] at hCert
    left
    exact ⟨rfl, hCert⟩
  | some d32 =>
    rw [hThr] at hCert
    simp only [ht_lt2, ↓reduceIte]
    right
    exact ⟨d32.toNat, rfl, hCert.1, rfl, hCert.2⟩

/-- End-to-end linear-space Hirschberg `PATH` certification theorem for `@[export leanalign_core_align_ex]`
    in Global `NW` mode (`mode = 0, task = 2, maxDistance < 0`). -/
theorem coreAlignEx_nw_hirschberg_certified (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (cigarFormat : UInt8) (hfmt : cigarFormat ≤ 1)
    (maxDistance : Int64) (hk_neg : ¬(maxDistance ≥ 0)) :
    let res := coreAlignEx q t 0 2 cigarFormat maxDistance 0
    ∃ (d : Nat) (tr : Trace),
      res.status = statusOk ∧
      res.distance = UInt64.ofNat d ∧
      IsOptimalEditDistance (bytesToList q) (bytesToList t) d ∧
      ValidGlobalTrace (bytesToList q) (bytesToList t) tr ∧
      traceEditCost tr = d ∧
      runsToTrace (traceToRuns tr) = tr ∧
      res.cigar = traceToCigar tr (cigarFormat == 1) := by
  have hb_gt3 : ¬((0 : UInt8) > 3) := by decide
  have hb_gt1 : ¬((0 : UInt8) > 1) := by decide
  have hm_gt2 : ¬((0 : UInt8) > 2) := by decide
  have ht_gt2 : ¬((2 : UInt8) > 2) := by decide
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  have hm0 : ((0 : UInt8) == 0) = true := rfl
  let out := execHirschbergAlign q t cigarFormat hBound
  have hcigar : out.cigar = traceToCigar out.trace (cigarFormat == 1) := by
    unfold out execHirschbergAlign; rfl
  rcases execHirschbergAlign_certified q t cigarFormat hBound with ⟨hOpt, hV, hC⟩
  dsimp only
  unfold coreAlignEx
  simp only [hb_gt3, hb_gt1, hm_gt2, ht_gt2, hfmt_gt, ↓reduceIte, hBound, ↓reduceDIte, hm0, hk_neg]
  exact ⟨out.distance.toNat, out.trace, rfl, rfl, hOpt, hV, hC,
         runsToTrace_traceToRuns out.trace, hcigar⟩

/-- End-to-end WFA Global `SCORE` (`backend = 3, mode = 0, task = 0`) certification theorem
    for `@[export leanalign_core_gotoh_align_ex]`. -/
theorem coreGotohAlignEx_wfa_score_certified
    (q t : ByteArray) (cigarFormat softClip : UInt8)
    (matchScore : Int64) (mismatchPenalty gapOpen gapExtend : UInt64)
    (customMatrixBytes : ByteArray)
    (M X : Nat) (sm : SubModel32) (subSpec : ByteArray)
    (hM1 : 1 ≤ M) (hSpec : SubSpecMatches sm subSpec) (hSubEq : sm.toSubFn = uniformSubFn M X)
    (hfmt : cigarFormat ≤ 1) (hge_nz : gapExtend ≠ 0)
    (hModel : resolveWFAUniformModel? matchScore mismatchPenalty =
                some ⟨(M, X, sm, subSpec), hM1, hSpec, hSubEq⟩)
    (hSafe : SafeGotohBound sm gapOpen.toNat gapExtend.toNat q.size t.size) :
    let res := coreGotohAlignEx q t 0 0 cigarFormat 1 softClip
                 matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes 3
    ∃ s : Int,
      res.status = statusOk ∧
      res.score = Int64.ofInt s ∧
      IsOptimalAffineGlobal (uniformSubFn M X) gapOpen.toNat gapExtend.toNat
        (bytesToList q) (bytesToList t) s := by
  have hb_gt3 : ¬((3 : UInt8) > 3) := by decide
  have hb1 : ((3 : UInt8) == 1) = false := rfl
  have hb2 : ((3 : UInt8) == 2) = false := rfl
  have hb3 : ((3 : UInt8) == 3) = true := rfl
  have hm0 : ((0 : UInt8) != 0) = false := rfl
  have hsm1 : ((1 : UInt8) != 1) = false := rfl
  have hge_b : (gapExtend == 0) = false := beq_false_of_ne hge_nz
  have ht_gt2 : ¬((0 : UInt8) > 2) := by decide
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  have ht_lt2 : (0 : UInt8) < 2 := by decide
  let s32 := execWFAGlobalScore M X gapOpen.toNat gapExtend.toNat sm subSpec hSpec hSubEq q t hSafe 536870911
  have hOpt := execWFAGlobalScore_isOptimal M X gapOpen.toNat gapExtend.toNat sm subSpec hSpec hSubEq q t hSafe 536870911
  rw [hSubEq] at hOpt
  dsimp only
  unfold coreGotohAlignEx
  simp only [hb_gt3, hb1, hb2, hb3, hm0, hsm1, hge_b, ht_gt2, hfmt_gt,
             Bool.false_or, Bool.false_eq_true, ↓reduceIte,
             hModel, hSafe, ↓reduceDIte, ht_lt2]
  exact ⟨s32.toInt, rfl, rfl, hOpt⟩

/-- End-to-end linear-space BiWFA Global `PATH` (`backend = 3, mode = 0, task = 2`) certification theorem
    for `@[export leanalign_core_gotoh_align_ex]`. -/
theorem coreGotohAlignEx_biwfa_path_certified
    (q t : ByteArray) (cigarFormat softClip : UInt8)
    (matchScore : Int64) (mismatchPenalty gapOpen gapExtend : UInt64)
    (customMatrixBytes : ByteArray)
    (M X : Nat) (sm : SubModel32) (subSpec : ByteArray)
    (hM1 : 1 ≤ M) (hSpec : SubSpecMatches sm subSpec) (hSubEq : sm.toSubFn = uniformSubFn M X)
    (hfmt : cigarFormat ≤ 1) (hge_nz : gapExtend ≠ 0)
    (hModel : resolveWFAUniformModel? matchScore mismatchPenalty =
                some ⟨(M, X, sm, subSpec), hM1, hSpec, hSubEq⟩)
    (hSafe : SafeGotohBound sm gapOpen.toNat gapExtend.toNat q.size t.size) :
    let res := coreGotohAlignEx q t 0 2 cigarFormat 1 softClip
                 matchScore mismatchPenalty gapOpen gapExtend customMatrixBytes 3
    ∃ (s : Int) (tr : Trace),
      res.status = statusOk ∧
      res.score = Int64.ofInt s ∧
      IsOptimalAffineGlobal (uniformSubFn M X) gapOpen.toNat gapExtend.toNat
        (bytesToList q) (bytesToList t) s ∧
      ValidGlobalTrace (bytesToList q) (bytesToList t) tr ∧
      traceAffineScore (uniformSubFn M X) gapOpen.toNat gapExtend.toNat
        (bytesToList q) (bytesToList t) tr = s ∧
      runsToTrace (traceToRuns tr) = tr ∧
      res.cigar = traceToCigar tr (cigarFormat == 1) := by
  have hb_gt3 : ¬((3 : UInt8) > 3) := by decide
  have hb1 : ((3 : UInt8) == 1) = false := rfl
  have hb2 : ((3 : UInt8) == 2) = false := rfl
  have hb3 : ((3 : UInt8) == 3) = true := rfl
  have hm0 : ((0 : UInt8) != 0) = false := rfl
  have hsm1 : ((1 : UInt8) != 1) = false := rfl
  have hge_b : (gapExtend == 0) = false := beq_false_of_ne hge_nz
  have ht_gt2 : ¬((2 : UInt8) > 2) := by decide
  have hfmt_gt := cigarFmt_not_gt_one hfmt
  let out := execBiWFAAlign M X gapOpen.toNat gapExtend.toNat sm subSpec hSpec hSubEq q t hSafe
               536870911 (classicCigar := (cigarFormat == 1))
  have hcigar : out.2.2 = traceToCigar out.2.1 (cigarFormat == 1) := by
    dsimp only [out]; unfold execBiWFAAlign; dsimp only
    split
    · split <;> rfl
    · rfl
  rcases execBiWFAAlign_certified M X gapOpen.toNat gapExtend.toNat sm subSpec hSpec hSubEq q t hSafe
           536870911 (classicCigar := (cigarFormat == 1)) with ⟨hV, hScore, hOpt⟩
  rw [hSubEq] at hScore hOpt
  dsimp only
  unfold coreGotohAlignEx
  simp only [hb_gt3, hb1, hb2, hb3, hm0, hsm1, hge_b, ht_gt2, hfmt_gt,
             Bool.false_or, Bool.false_eq_true, ↓reduceIte,
             hModel, hSafe, ↓reduceDIte]
  exact ⟨out.1.toInt, out.2.1, rfl, rfl, hOpt, hV, hScore,
         runsToTrace_traceToRuns out.2.1, hcigar⟩

end LeanAlign.FFI
