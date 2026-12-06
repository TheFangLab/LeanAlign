import LeanAlign.ExecDP.Gotoh
import LeanAlign.Primitives.Simd

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP
open LeanAlign.Primitives
open LeanAlign.Primitives.Simd

/-!
# Layer 3 Extension: Narrow-Lane (`8-bit -> 16-bit`) SIMD Gotoh `SW` & Workspace `NW` Kernels

Connects the whitelisted `@[extern]` Gotoh micro-kernels (`Simd.gotohSWNarrowScore` and
`Simd.gotohNWScoreFast`) to `RefDP` and `Spec`:

1. **Compact & Full Substitution Encodings (`SubSpecMatches`)**:
   - 8-byte compact encoding (`encodeSimpleSubSpec`) for parameterized `(matchScore, mismatchPenalty)`
     with $O(1)$ zero-scan bounds and $O(1)$ lookup.
   - Precomputed persistent 262,144-byte `blosum62MatBytes` for NCBI `BLOSUM62`.
   - Zero-copy `mkCustomBytesSubModel?` directly wrapping 262,144-byte user matrices.
2. **Narrow-Lane Biased Saturating `SW` Certification (`execGotohLocalScoreSimd_isOptimal`)**:
   - Proves that unsigned `0`-clamped `E^+ = max(0, E)` and `F^+ = max(0, F)` yield the 100% identical
     `H` matrix as signed Gotoh `SW`.
   - Proves via monotone `rowMax` bounding + `biasedAddSubU16_exact` (`bv_decide`) that whenever
     `(raw &&& simdOverflowFlag) == 0`, no cell anywhere in the DP matrix saturated, and the returned
     score equals `refGotohLocalScore` 100%; when `simdOverflowFlag` is set, falls back losslessly
     to exact `Int32` (`execGotohLocalScoreEnd`).
3. **Workspace-Accelerated `NW` Certification (`execGotohGlobalScoreSimd_isOptimal`)**:
   - Proves exactness of `gotohNWScoreFast` with lossless `Int32` fallback.
-/

/-! ## 1. Little-Endian `Int32` Buffer Helpers & `SubSpecMatches` -/

private theorem ba_getElem_push_eq (bs : ByteArray) (x : UInt8) :
    (bs.push x)[bs.size]'(by rw [ByteArray.size_push]; omega) = x := by
  change (bs.data.push x)[bs.data.size]'(by simp) = x
  exact Array.getElem_push_eq ..

private theorem ba_getElem_push_lt (bs : ByteArray) (x : UInt8) (k : Nat) (hk : k < bs.size) :
    (bs.push x)[k]'(by rw [ByteArray.size_push]; omega) = bs[k]'hk := by
  change (bs.data.push x)[k]'(by rw [Array.size_push, ByteArray.size_data]; omega) =
    bs.data[k]'(by rw [ByteArray.size_data]; exact hk)
  exact Array.getElem_push_lt ..

private structure BaPrefix (a b : ByteArray) : Prop where
  hle  : a.size ≤ b.size
  hget : ∀ idx (h : idx < a.size), b[idx]'(Nat.lt_of_lt_of_le h hle) = a[idx]'h

private theorem baPrefix_refl (a : ByteArray) : BaPrefix a a :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem baPrefix_trans {a b c : ByteArray}
    (hab : BaPrefix a b) (hbc : BaPrefix b c) : BaPrefix a c := by
  refine ⟨Nat.le_trans hab.hle hbc.hle, fun idx h => ?_⟩
  exact (hbc.hget idx (Nat.lt_of_lt_of_le h hab.hle)).trans (hab.hget idx h)

private theorem baPrefix_push (bs : ByteArray) (x : UInt8) : BaPrefix bs (bs.push x) :=
  ⟨by rw [ByteArray.size_push]; omega, fun idx h => ba_getElem_push_lt bs x idx h⟩

private theorem pushU32LE_sz (bs : ByteArray) (v : UInt32) :
    (pushU32LE bs v).size = bs.size + 4 := by
  simp [pushU32LE, ByteArray.size_push]

private theorem baPrefix_pushU32LE (bs : ByteArray) (v : UInt32) :
    BaPrefix bs (pushU32LE bs v) := by
  unfold pushU32LE
  exact baPrefix_trans (baPrefix_push _ _)
    (baPrefix_trans (baPrefix_push _ _)
      (baPrefix_trans (baPrefix_push _ _) (baPrefix_push _ _)))

private theorem readU32LE_of_push_prefix (bs finalBs : ByteArray) (v : UInt32) (idx : Nat)
    (hsz : bs.size = 4 * idx)
    (hpref : BaPrefix (pushU32LE bs v) finalBs) :
    readU32LE finalBs idx = v := by
  have hpSz := pushU32LE_sz bs v
  have hfLe := hpref.hle
  have hlt3 : 4 * idx + 3 < finalBs.size := by omega
  unfold readU32LE
  simp only [hlt3, ↓reduceDIte]
  let x0 : UInt8 := (v &&& 0xFF).toUInt8
  let x1 : UInt8 := ((v >>> 8) &&& 0xFF).toUInt8
  let x2 : UInt8 := ((v >>> 16) &&& 0xFF).toUInt8
  let x3 : UInt8 := ((v >>> 24) &&& 0xFF).toUInt8
  let s1 := bs.push x0
  let s2 := s1.push x1
  let s3 := s2.push x2
  let s4 := s3.push x3
  have hs4 : pushU32LE bs v = s4 := rfl
  have hp1 := baPrefix_push bs x0
  have hp2 := baPrefix_push s1 x1
  have hp3 := baPrefix_push s2 x2
  have hp4 := baPrefix_push s3 x3
  have hpref4 : BaPrefix s4 finalBs := by rwa [← hs4]
  have hpref3 := baPrefix_trans hp4 hpref4
  have hpref2 := baPrefix_trans hp3 hpref3
  have hpref1 := baPrefix_trans hp2 hpref2
  have sz1 : s1.size = 4 * idx + 1 := by simp [s1, ByteArray.size_push, hsz]
  have sz2 : s2.size = 4 * idx + 2 := by simp [s2, ByteArray.size_push, sz1]
  have sz3 : s3.size = 4 * idx + 3 := by simp [s3, ByteArray.size_push, sz2]
  have sz4 : s4.size = 4 * idx + 4 := by simp [s4, ByteArray.size_push, sz3]
  have g0 : finalBs[4 * idx]'(by omega) = x0 := by
    rw [hpref1.hget (4 * idx) (by omega)]
    simpa [s1, hsz] using ba_getElem_push_eq bs x0
  have g1 : finalBs[4 * idx + 1]'(by omega) = x1 := by
    rw [hpref2.hget (4 * idx + 1) (by omega)]
    simpa [s2, sz1] using ba_getElem_push_eq s1 x1
  have g2 : finalBs[4 * idx + 2]'(by omega) = x2 := by
    rw [hpref3.hget (4 * idx + 2) (by omega)]
    simpa [s3, sz2] using ba_getElem_push_eq s2 x2
  have g3 : finalBs[4 * idx + 3]'hlt3 = x3 := by
    rw [hpref4.hget (4 * idx + 3) (by omega)]
    simpa [s4, sz3] using ba_getElem_push_eq s3 x3
  rw [g0, g1, g2, g3]
  exact u32_le_bytes_roundtrip v

private theorem readI32LE_of_push_prefix (bs finalBs : ByteArray) (v : Int32) (idx : Nat)
    (hsz : bs.size = 4 * idx)
    (hpref : BaPrefix (pushU32LE bs (UInt32.ofBitVec v.toBitVec)) finalBs) :
    readI32LE finalBs idx = v := by
  unfold readI32LE
  rw [readU32LE_of_push_prefix bs finalBs (UInt32.ofBitVec v.toBitVec) idx hsz hpref]
  exact Int32.ofBitVec_toBitVec v

/-- Agreement invariant between a mathematical `SubModel32` and a compact (8B) or full (256KB) `ByteArray`. -/
structure SubSpecMatches (sm : SubModel32) (subSpec : ByteArray) : Prop where
  hValidSz : subSpec.size = 8 ∨ subSpec.size = 262144
  hLookup  : ∀ a b : UInt8, evalSubSpec32 subSpec a b = sm.sub32 a b

/-- Encode `(matchScore, negMismatchScore)` as an 8-byte `subSpec` ($O(1)$, zero matrix scan). -/
@[inline]
def encodeSimpleSubSpec (matchScore negMismatchScore : Int32) : ByteArray :=
  let b0 := ByteArray.emptyWithCapacity 8
  let b1 := pushU32LE b0 (UInt32.ofBitVec matchScore.toBitVec)
  pushU32LE b1 (UInt32.ofBitVec negMismatchScore.toBitVec)

theorem encodeSimpleSubSpec_matches (matchScore negMismatchScore : Int32) :
    SubSpecMatches (simpleSubModel matchScore negMismatchScore)
      (encodeSimpleSubSpec matchScore negMismatchScore) := by
  let b0 := ByteArray.emptyWithCapacity 8
  let b1 := pushU32LE b0 (UInt32.ofBitVec matchScore.toBitVec)
  let b2 := pushU32LE b1 (UInt32.ofBitVec negMismatchScore.toBitVec)
  have hb0 : b0.size = 0 := rfl
  have hb1 : b1.size = 4 := by simp [b1, pushU32LE_sz, hb0]
  have hb2 : b2.size = 8 := by simp [b2, pushU32LE_sz, hb1]
  have hr0 : readI32LE b2 0 = matchScore :=
    readI32LE_of_push_prefix b0 b2 matchScore 0 hb0
      (baPrefix_pushU32LE b1 (UInt32.ofBitVec negMismatchScore.toBitVec))
  have hr1 : readI32LE b2 1 = negMismatchScore :=
    readI32LE_of_push_prefix b1 b2 negMismatchScore 1 hb1 (baPrefix_refl b2)
  refine ⟨Or.inl hb2, fun a b => ?_⟩
  unfold evalSubSpec32 simpleSubModel
  change (if b2.size == 8 then if a == b then readI32LE b2 0 else readI32LE b2 1 else _) = _
  have h8 : (b2.size == 8) = true := beq_iff_eq.mpr hb2
  simp only [h8, ↓reduceIte, hr0, hr1]

private def encodeSubModelBytesLoop (sm : SubModel32) (idx : Nat) (out : ByteArray) : ByteArray :=
  if idx < 65536 then
    let a := UInt8.ofNat (idx / 256)
    let b := UInt8.ofNat (idx % 256)
    let v := sm.sub32 a b
    encodeSubModelBytesLoop sm (idx + 1) (pushU32LE out (UInt32.ofBitVec v.toBitVec))
  else
    out
termination_by 65536 - idx

/-- Encode any `SubModel32` into a flat 262,144-byte little-endian `Int32` lookup table. -/
def encodeSubModelBytes (sm : SubModel32) : ByteArray :=
  encodeSubModelBytesLoop sm 0 (ByteArray.emptyWithCapacity 262144)

/-- Precomputed 262,144-byte persistent lookup table for built-in NCBI `BLOSUM62`. -/
def blosum62MatBytes : ByteArray :=
  encodeSubModelBytes blosum62SubModel

private theorem encodeSubModelBytesLoop_spec (sm : SubModel32) (idx : Nat) (hidx : idx ≤ 65536)
    (out : ByteArray) (houtSz : out.size = 4 * idx)
    (hPrev : ∀ finalBs, BaPrefix out finalBs →
      ∀ k (_hk : k < idx),
        readI32LE finalBs k = sm.sub32 (UInt8.ofNat (k / 256)) (UInt8.ofNat (k % 256))) :
    let res := encodeSubModelBytesLoop sm idx out
    res.size = 262144 ∧
    ∀ k (_hk : k < 65536),
      readI32LE res k = sm.sub32 (UInt8.ofNat (k / 256)) (UInt8.ofNat (k % 256)) := by
  induction hrem : 65536 - idx generalizing idx out with
  | zero =>
    have hieq : idx = 65536 := by omega
    subst hieq
    dsimp only
    unfold encodeSubModelBytesLoop
    have hnlt : ¬(65536 < 65536) := by omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨by omega, hPrev out (baPrefix_refl out)⟩
  | succ rem ih =>
    have hlt : idx < 65536 := by omega
    dsimp only
    unfold encodeSubModelBytesLoop
    simp only [hlt, ↓reduceIte]
    let v := sm.sub32 (UInt8.ofNat (idx / 256)) (UInt8.ofNat (idx % 256))
    let out' := pushU32LE out (UInt32.ofBitVec v.toBitVec)
    have hout'Sz : out'.size = 4 * (idx + 1) := by
      have := pushU32LE_sz out (UInt32.ofBitVec v.toBitVec)
      dsimp only [out'] at *; omega
    have hp := baPrefix_pushU32LE out (UInt32.ofBitVec v.toBitVec)
    exact ih (idx + 1) (by omega) out' hout'Sz
      (fun finalBs hpref' k hk1 => by
        by_cases hke : k = idx
        · subst hke
          exact readI32LE_of_push_prefix out finalBs v k houtSz hpref'
        · exact hPrev finalBs (baPrefix_trans hp hpref') k (by omega))
      (by omega)

theorem encodeSubModelBytes_matches (sm : SubModel32) :
    SubSpecMatches sm (encodeSubModelBytes sm) := by
  unfold encodeSubModelBytes
  have h0Sz : (ByteArray.emptyWithCapacity 262144).size = 4 * 0 := rfl
  rcases encodeSubModelBytesLoop_spec sm 0 (Nat.zero_le _)
    (ByteArray.emptyWithCapacity 262144) h0Sz (fun _ _ _ hk => by omega) with ⟨hSz, hGet⟩
  refine ⟨Or.inr hSz, fun a b => ?_⟩
  unfold evalSubSpec32
  have h8 : ((encodeSubModelBytesLoop sm 0 (ByteArray.emptyWithCapacity 262144)).size == 8) = false := by
    rw [hSz]; decide
  simp only [h8, Bool.false_eq_true, ↓reduceIte]
  have ha : a.toNat < 256 := UInt8.toNat_lt a
  have hb : b.toNat < 256 := UInt8.toNat_lt b
  have hidx_lt : a.toNat * 256 + b.toNat < 65536 := by omega
  have hg := hGet (a.toNat * 256 + b.toNat) hidx_lt
  have hdiv : (a.toNat * 256 + b.toNat) / 256 = a.toNat := by omega
  have hmod : (a.toNat * 256 + b.toNat) % 256 = b.toNat := by omega
  have hua : UInt8.ofNat a.toNat = a := UInt8.ofNat_toNat
  have hub : UInt8.ofNat b.toNat = b := UInt8.ofNat_toNat
  rw [hdiv, hmod, hua, hub] at hg
  exact hg

theorem blosum62MatBytes_matches : SubSpecMatches blosum62SubModel blosum62MatBytes :=
  encodeSubModelBytes_matches blosum62SubModel

/-! ## 2. Bounds Soundness of `scanSubMatBoundsLoop` & Zero-Copy Custom Matrix Model -/

private theorem scanSubMatBoundsLoop_mono (subMat256 : ByteArray) (i mp mb : Nat) :
    mp ≤ (scanSubMatBoundsLoop subMat256 i mp mb).1 ∧
    mb ≤ (scanSubMatBoundsLoop subMat256 i mp mb).2 := by
  induction hrem : 65536 - i generalizing i mp mb with
  | zero =>
    unfold scanSubMatBoundsLoop
    have hnlt : ¬(i < 65536) := by omega
    simp [hnlt]
  | succ rem ih =>
    have hlt : i < 65536 := by omega
    unfold scanSubMatBoundsLoop
    simp only [hlt, ↓reduceIte]
    let v := (readI32LE subMat256 i).toInt
    let mp' := if v > 0 then max mp v.toNat else mp
    let mb' := if v < 0 then max mb (-v).toNat else mb
    have h1 : mp ≤ mp' := by dsimp only [mp']; split <;> omega
    have h2 : mb ≤ mb' := by dsimp only [mb']; split <;> omega
    rcases ih (i + 1) mp' mb' (by omega) with ⟨ih1, ih2⟩
    exact ⟨Nat.le_trans h1 ih1, Nat.le_trans h2 ih2⟩

private theorem scanSubMatBoundsLoop_elem (subMat256 : ByteArray) (i mp mb k : Nat)
    (hk1 : i ≤ k) (hk2 : k < 65536) :
    0 ≤ (readI32LE subMat256 k).toInt + Int.ofNat (scanSubMatBoundsLoop subMat256 i mp mb).2 ∧
    (readI32LE subMat256 k).toInt ≤ Int.ofNat (scanSubMatBoundsLoop subMat256 i mp mb).1 := by
  induction hrem : 65536 - i generalizing i mp mb with
  | zero => omega
  | succ rem ih =>
    have hlt : i < 65536 := by omega
    unfold scanSubMatBoundsLoop
    simp only [hlt, ↓reduceIte]
    let vi := (readI32LE subMat256 i).toInt
    let mp' := if vi > 0 then max mp vi.toNat else mp
    let mb' := if vi < 0 then max mb (-vi).toNat else mb
    by_cases hki : k = i
    · subst hki
      rcases scanSubMatBoundsLoop_mono subMat256 (k + 1) mp' mb' with ⟨hmp_le, hmb_le⟩
      rcases hOut : scanSubMatBoundsLoop subMat256 (k + 1) mp' mb' with ⟨maxPos, bias⟩
      rw [hOut] at hmp_le hmb_le
      dsimp only at hmp_le hmb_le ⊢
      simp only [Int.ofNat_eq_natCast]
      refine ⟨?_, ?_⟩
      · by_cases hneg : vi < 0
        · have hmb_ge : (-vi).toNat ≤ mb' := by
            dsimp only [mb']; simp only [hneg, ↓reduceIte]; exact Nat.le_max_right _ _
          dsimp only [vi] at hneg hmb_ge
          omega
        · dsimp only [vi] at hneg
          omega
      · by_cases hpos : vi > 0
        · have hmp_ge : vi.toNat ≤ mp' := by
            dsimp only [mp']; simp only [hpos, ↓reduceIte]; exact Nat.le_max_right _ _
          dsimp only [vi] at hpos hmp_ge
          omega
        · dsimp only [vi] at hpos
          omega
    · exact ih (i + 1) mp' mb' (by omega) (by omega)

private theorem two_val_bounds (v0 v1 : Int) :
    let mp0 := if v0 > 0 then v0.toNat else 0
    let mp  := if v1 > 0 then max mp0 v1.toNat else mp0
    let mb0 := if v0 < 0 then (-v0).toNat else 0
    let mb  := if v1 < 0 then max mb0 (-v1).toNat else mb0
    (-(Int.ofNat mb) ≤ v0 ∧ v0 ≤ Int.ofNat mp ∧ v0.natAbs ≤ max mp mb) ∧
    (-(Int.ofNat mb) ≤ v1 ∧ v1 ≤ Int.ofNat mp ∧ v1.natAbs ≤ max mp mb) := by
  dsimp only
  simp only [Int.ofNat_eq_natCast, Nat.max_def]
  split <;> split <;> split <;> split <;>
    repeat' (first | split | omega)

theorem subSpecBounds?_sound {sm : SubModel32} {subSpec : ByteArray}
    (hMatch : SubSpecMatches sm subSpec)
    {maxPos bias : Nat}
    (hBnd : subSpecBounds? subSpec = some (maxPos, bias)) :
    (∀ a b : UInt8,
      -(Int.ofNat bias) ≤ sm.toSubFn a b ∧
      sm.toSubFn a b ≤ Int.ofNat maxPos ∧
      (sm.sub32 a b).toInt.natAbs ≤ max maxPos bias) := by
  intro a b
  unfold SubModel32.toSubFn
  rw [← hMatch.hLookup a b]
  unfold subSpecBounds? at hBnd
  rcases hMatch.hValidSz with h8 | h256
  · have h8b : (subSpec.size == 8) = true := beq_iff_eq.mpr h8
    simp only [h8b, ↓reduceIte, Option.some.injEq] at hBnd
    rcases Prod.mk.inj hBnd with ⟨hmp, hmb⟩
    unfold evalSubSpec32
    simp only [h8b, ↓reduceIte]
    subst hmp; subst hmb
    have h2b := two_val_bounds (readI32LE subSpec 0).toInt (readI32LE subSpec 1).toInt
    dsimp only at h2b
    by_cases hab : a == b
    · simp only [hab, ↓reduceIte]
      exact h2b.1
    · simp only [hab, Bool.false_eq_true, ↓reduceIte]
      exact h2b.2
  · have h8f : (subSpec.size == 8) = false := by rw [h256]; decide
    have h256t : (subSpec.size == 262144) = true := beq_iff_eq.mpr h256
    simp only [h8f, h256t, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hBnd
    unfold evalSubSpec32
    simp only [h8f, Bool.false_eq_true, ↓reduceIte]
    have ha : a.toNat < 256 := UInt8.toNat_lt a
    have hb : b.toNat < 256 := UInt8.toNat_lt b
    have hElem := scanSubMatBoundsLoop_elem subSpec 0 0 0 (a.toNat * 256 + b.toNat)
      (Nat.zero_le _) (by omega)
    rw [hBnd] at hElem
    dsimp only at hElem
    simp only [Int.ofNat_eq_natCast] at hElem ⊢
    refine ⟨by omega, hElem.2, ?_⟩
    simp only [Nat.max_def]
    split <;> omega

/-- Zero-copy `SubModel32` directly backed by a 262,144-byte custom matrix `ByteArray`. -/
def mkCustomBytesSubModel? (customBytes : ByteArray) :
    Option { sm : SubModel32 // SubSpecMatches sm customBytes } :=
  if hSz : customBytes.size = 262144 then
    let bnd := scanSubMatBoundsLoop customBytes 0 0 0
    let sm : SubModel32 := {
      sub32  := fun a b => readI32LE customBytes (a.toNat * 256 + b.toNat)
      maxAbs := max bnd.1 bnd.2
      hBound := fun a b => by
        have ha : a.toNat < 256 := UInt8.toNat_lt a
        have hb : b.toNat < 256 := UInt8.toNat_lt b
        have hElem := scanSubMatBoundsLoop_elem customBytes 0 0 0 (a.toNat * 256 + b.toNat)
          (Nat.zero_le _) (by omega)
        dsimp only [bnd]
        simp only [Int.ofNat_eq_natCast] at hElem
        simp only [Nat.max_def]
        split <;> omega
    }
    some ⟨sm, ⟨Or.inr hSz, fun a b => by
      unfold evalSubSpec32
      have h8f : (customBytes.size == 8) = false := by rw [hSz]; decide
      simp [h8f, sm]⟩⟩
  else
    none

/-! ## 3. Narrow-Lane (`8-bit -> 16-bit`) Biased Saturating `SW` Exactness Proof -/

/-- Non-negative integer clamping of `ScoreVal` (`E^+ = max(0, E)`, `F^+ = max(0, F)`). -/
def svClamp0 : ScoreVal → Nat
  | .negInf => 0
  | .val v  => v.toNat

private theorem svClamp0_val_nonneg {v : Int} (hv : 0 ≤ v) :
    .val (Int.ofNat (svClamp0 (.val v))) = ScoreVal.val v := by
  simp only [svClamp0, Int.ofNat_eq_natCast]
  rw [Int.toNat_of_nonneg hv]

private theorem svClamp0_max_subNat (hNat oPlusE e : Nat) (sv : ScoreVal) :
    svClamp0 (ScoreVal.max ((ScoreVal.val (Int.ofNat hNat)).subNat oPlusE) (sv.subNat e)) =
      max (hNat - oPlusE) (svClamp0 sv - e) := by
  cases sv with
  | negInf =>
    simp only [ScoreVal.subNat, ScoreVal.max, svClamp0, Int.ofNat_eq_natCast]
    omega
  | val v =>
    simp only [ScoreVal.subNat, ScoreVal.max, svClamp0, Int.ofNat_eq_natCast]
    split <;> omega

private theorem subsU16_toNat (a b : BitVec 16) :
    (subsU16 a b).toNat = a.toNat - b.toNat := by
  unfold subsU16
  by_cases h : a ≥ b
  · have hle : b.toNat ≤ a.toNat := BitVec.le_def.mp h
    simp only [h, ↓reduceIte, BitVec.toNat_sub_of_le h]
  · have hlt : a.toNat < b.toNat := by
      have : ¬(b ≤ a) := h
      rw [BitVec.le_def] at this; omega
    simp only [h, ↓reduceIte]
    change 0 = a.toNat - b.toNat
    omega

private theorem maxU16_toNat (a b : BitVec 16) :
    (maxU16 a b).toNat = max a.toNat b.toNat := by
  unfold maxU16
  by_cases h : a ≥ b
  · have hle : b.toNat ≤ a.toNat := BitVec.le_def.mp h
    simp only [h, ↓reduceIte]; omega
  · have hlt : a.toNat < b.toNat := by
      have : ¬(b ≤ a) := h
      rw [BitVec.le_def] at this; omega
    simp only [h, ↓reduceIte]; omega

private theorem biasedAddSubU16_toNat_exact (diagH subBias bias : BitVec 16)
    (hNoSat : diagH.toNat + subBias.toNat ≤ 65535) :
    (subsU16 (addsU16 diagH subBias) bias).toNat =
      (diagH.toNat + subBias.toNat) - bias.toNat := by
  have hz1 : (diagH.zeroExtend 17).toNat = diagH.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := diagH.isLt; omega)]
  have hz2 : (subBias.zeroExtend 17).toNat = subBias.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := subBias.isLt; omega)]
  have hz3 : (bias.zeroExtend 17).toNat = bias.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := bias.isLt; omega)]
  have hsum17 : (diagH.zeroExtend 17 + subBias.zeroExtend 17).toNat =
      diagH.toNat + subBias.toNat := by
    rw [BitVec.toNat_add, hz1, hz2, Nat.mod_eq_of_lt (by omega)]
  have hle17 : diagH.zeroExtend 17 + subBias.zeroExtend 17 ≤ 65535#17 := by
    rw [BitVec.le_def, hsum17]
    exact hNoSat
  have hex := biasedAddSubU16_exact diagH subBias bias hle17
  dsimp only at hex
  let res := subsU16 (addsU16 diagH subBias) bias
  have hres17 : (res.zeroExtend 17).toNat = res.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := res.isLt; omega)]
  have hcongr := congrArg BitVec.toNat hex
  change (res.zeroExtend 17).toNat = _ at hcongr
  rw [hres17] at hcongr
  rw [hcongr]
  by_cases hge : diagH.zeroExtend 17 + subBias.zeroExtend 17 ≥ bias.zeroExtend 17
  · have hge_nat : bias.toNat ≤ diagH.toNat + subBias.toNat := by
      have := BitVec.le_def.mp hge
      rwa [hz3, hsum17] at this
    simp only [hge, ↓reduceIte, BitVec.toNat_sub_of_le hge, hsum17, hz3]
  · have hlt_nat : diagH.toNat + subBias.toNat < bias.toNat := by
      have : ¬(bias.zeroExtend 17 ≤ diagH.zeroExtend 17 + subBias.zeroExtend 17) := hge
      rw [BitVec.le_def, hz3, hsum17] at this; omega
    simp only [hge, ↓reduceIte]
    change 0 = _
    omega

/-- Fact A: `rowMax` in `swNarrowInner16` is monotonically non-decreasing and bounds all `dpH` entries. -/
private theorem swNarrowInner16_bounds (qByte : UInt8) (t subSpec : ByteArray)
    (bias16 openExt16 ext16 : BitVec 16)
    (j : Nat) (diagH leftH leftF : BitVec 16)
    (dpH dpE : Array (BitVec 16)) (rowMax : BitVec 16)
    (hDiag : diagH.toNat ≤ rowMax.toNat)
    (hAllH : ∀ k (hk : k < dpH.size), (dpH[k]'hk).toNat ≤ rowMax.toNat) :
    let res :=
      swNarrowInner16 qByte t subSpec bias16 openExt16 ext16 j diagH leftH leftF dpH dpE rowMax
    res.1.size = dpH.size ∧
    res.2.1.size = dpE.size ∧
    rowMax.toNat ≤ res.2.2.toNat ∧
    ∀ k (hk : k < res.1.size), (res.1[k]'hk).toNat ≤ res.2.2.toNat := by
  induction hrem : t.size - j generalizing j diagH leftH leftF dpH dpE rowMax with
  | zero =>
    dsimp only
    unfold swNarrowInner16
    have hnlt : ¬(j < t.size) := by omega
    simp [hnlt]
    exact hAllH
  | succ rem ih =>
    have hj_lt : j < t.size := by omega
    dsimp only
    unfold swNarrowInner16
    simp only [hj_lt, ↓reduceDIte]
    let upH := if h1 : j + 1 < dpH.size then dpH[j + 1]'h1 else 0#16
    let upE := if h2 : j + 1 < dpE.size then dpE[j + 1]'h2 else 0#16
    let subInt := (evalSubSpec32 subSpec qByte (t[j]'hj_lt)).toInt
    let subBiased16 : BitVec 16 := BitVec.ofNat 16 (subInt + Int.ofNat bias16.toNat).toNat
    let mVal := subsU16 (addsU16 diagH subBiased16) bias16
    let eVal := maxU16 (subsU16 upH openExt16) (subsU16 upE ext16)
    let fVal := maxU16 (subsU16 leftH openExt16) (subsU16 leftF ext16)
    let hVal := maxU16 mVal (maxU16 eVal fVal)
    let dpH' := dpH.setIfInBounds (j + 1) hVal
    let dpE' := dpE.setIfInBounds (j + 1) eVal
    let rowMax' := maxU16 rowMax hVal
    have hrm_eq : rowMax'.toNat = max rowMax.toNat hVal.toNat := maxU16_toNat rowMax hVal
    have hup_le : upH.toNat ≤ rowMax'.toNat := by
      dsimp only [upH]
      by_cases h1 : j + 1 < dpH.size
      · simp only [h1, ↓reduceDIte]; have := hAllH (j + 1) h1; omega
      · simp only [h1, ↓reduceDIte]; change 0 ≤ _; omega
    have hAllH' : ∀ k (hk : k < dpH'.size), (dpH'[k]'hk).toNat ≤ rowMax'.toNat := by
      intro k hk
      have hk_orig : k < dpH.size := by simpa [dpH'] using hk
      by_cases hkj : j + 1 = k
      · subst hkj
        have hg : dpH'[j + 1]'hk = hVal := Array.getElem_setIfInBounds_self ..
        rw [hg]; omega
      · have hg : dpH'[k]'hk = dpH[k]'hk_orig := Array.getElem_setIfInBounds_ne hk_orig hkj
        rw [hg]; have := hAllH k hk_orig; omega
    have hrec := ih (j + 1) upH hVal fVal dpH' dpE' rowMax' hup_le hAllH' (by omega)
    dsimp only [upH, upE, subInt, subBiased16, mVal, eVal, fVal, hVal, dpH', dpE', rowMax'] at hrec hrm_eq
    rcases hrec with ⟨hSzH, hSzE, hLeM, hAllF⟩
    exact ⟨hSzH.trans (by simp), hSzE.trans (by simp), by omega, hAllF⟩

private theorem swNarrowOuter16_mono (q t subSpec : ByteArray)
    (bias16 openExt16 ext16 : BitVec 16)
    (i : Nat) (dpH dpE : Array (BitVec 16)) (best : BitVec 16)
    (hAllH : ∀ k (hk : k < dpH.size), (dpH[k]'hk).toNat ≤ best.toNat) :
    best.toNat ≤ (swNarrowOuter16 q t subSpec bias16 openExt16 ext16 i dpH dpE best).toNat := by
  induction hrem : q.size - i generalizing i dpH dpE best with
  | zero =>
    unfold swNarrowOuter16
    have hnlt : ¬(i < q.size) := by omega
    simp [hnlt]
  | succ rem ih =>
    have hi_lt : i < q.size := by omega
    unfold swNarrowOuter16
    simp only [hi_lt, ↓reduceDIte]
    let prevH0 := if h0 : 0 < dpH.size then dpH[0]'h0 else 0#16
    let prevE0 := if h1 : 0 < dpE.size then dpE[0]'h1 else 0#16
    let e0 := maxU16 (subsU16 prevH0 openExt16) (subsU16 prevE0 ext16)
    let dpH0 := dpH.setIfInBounds 0 0#16
    let dpE0 := dpE.setIfInBounds 0 e0
    have hp0_le : prevH0.toNat ≤ best.toNat := by
      dsimp only [prevH0]
      by_cases h0 : 0 < dpH.size
      · simp only [h0, ↓reduceDIte]; exact hAllH 0 h0
      · simp only [h0, ↓reduceDIte]; change 0 ≤ _; omega
    have hAllH0 : ∀ k (hk : k < dpH0.size), (dpH0[k]'hk).toNat ≤ best.toNat := by
      intro k hk
      have hk_orig : k < dpH.size := by simpa [dpH0] using hk
      by_cases hk0 : 0 = k
      · subst hk0
        have hg : dpH0[0]'hk = 0#16 := Array.getElem_setIfInBounds_self ..
        rw [hg]; change 0 ≤ _; omega
      · have hg : dpH0[k]'hk = dpH[k]'hk_orig := Array.getElem_setIfInBounds_ne hk_orig hk0
        rw [hg]; exact hAllH k hk_orig
    have hIn := swNarrowInner16_bounds (q[i]'hi_lt) t subSpec bias16 openExt16 ext16 0
      prevH0 0#16 0#16 dpH0 dpE0 best hp0_le hAllH0
    dsimp only at hIn
    rcases hIn with ⟨_, _, hLe1, hAll'⟩
    exact Nat.le_trans hLe1 (ih (i + 1) _ _ _ hAll' (by omega))

/-- Fact B: Exactness of `swNarrowInner16` whenever output `rowMax'.toNat < 65535 - bias - maxPos`. -/
private theorem swNarrowInner16_exact (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (maxPos bias o e : Nat)
    (hSubBnd : ∀ a b : UInt8, -(Int.ofNat bias) ≤ sm.toSubFn a b ∧ sm.toSubFn a b ≤ Int.ofNat maxPos)
    (hBiasMax : bias + maxPos < 65535)
    (hOpenExt : o + e < 65535)
    (q t : ByteArray) (i : Nat) (hi : i < q.size)
    (j : Nat) (hj : j ≤ t.size)
    (diagH leftH leftF : BitVec 16)
    (dpH dpE : Array (BitVec 16)) (rowMax : BitVec 16)
    (hSzH : dpH.size = t.size + 1)
    (hSzE : dpE.size = t.size + 1)
    (hDiagBound : diagH.toNat ≤ rowMax.toNat)
    (hAllHBound : ∀ k (hk : k < dpH.size), (dpH[k]'hk).toNat ≤ rowMax.toNat)
    (hDiagEq : ScoreVal.val (Int.ofNat diagH.toNat) =
      ((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)).h)
    (hLeftHEq : ScoreVal.val (Int.ofNat leftH.toNat) =
      ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).h)
    (hLeftFEq : leftF.toNat =
      svClamp0 ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del)
    (hPref : ∀ k (hk : k ≤ j),
      ScoreVal.val (Int.ofNat (dpH[k]'(by omega)).toNat) =
        ((refSWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refSWRowAt_len]; omega)).h ∧
      (dpE[k]'(by omega)).toNat =
        svClamp0 ((refSWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refSWRowAt_len]; omega)).ins)
    (hSuff : ∀ k (_hk1 : j < k) (hk2 : k ≤ t.size),
      ScoreVal.val (Int.ofNat (dpH[k]'(by omega)).toNat) =
        ((refSWRowAt sm.toSubFn o e q t i)[k]'(by rw [refSWRowAt_len]; omega)).h ∧
      (dpE[k]'(by omega)).toNat =
        svClamp0 ((refSWRowAt sm.toSubFn o e q t i)[k]'(by rw [refSWRowAt_len]; omega)).ins)
    (hRowMaxEq : Int.ofNat rowMax.toNat =
      max (refSWBestScoreAt sm.toSubFn o e q t i)
          (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 1)).foldl
            (fun b c => max b (c.h.getValD 0)) 0)) :
    let bias16 := BitVec.ofNat 16 bias
    let openExt16 := BitVec.ofNat 16 (o + e)
    let ext16 := BitVec.ofNat 16 e
    let res :=
      swNarrowInner16 (q[i]'hi) t subSpec bias16 openExt16 ext16 j diagH leftH leftF dpH dpE rowMax
    res.2.2.toNat < 65535 - bias - maxPos →
      (∀ k (hk : k ≤ t.size),
        ScoreVal.val (Int.ofNat (res.1[k]'(by
          have hb := (swNarrowInner16_bounds (q[i]'hi) t subSpec bias16 openExt16 ext16 j diagH leftH leftF dpH dpE rowMax hDiagBound hAllHBound).1
          dsimp only [res]; omega)).toNat) =
          ((refSWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refSWRowAt_len]; omega)).h ∧
        (res.2.1[k]'(by
          have hb := (swNarrowInner16_bounds (q[i]'hi) t subSpec bias16 openExt16 ext16 j diagH leftH leftF dpH dpE rowMax hDiagBound hAllHBound).2.1
          dsimp only [res]; omega)).toNat =
          svClamp0 ((refSWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refSWRowAt_len]; omega)).ins) ∧
      Int.ofNat res.2.2.toNat = refSWBestScoreAt sm.toSubFn o e q t (i + 1) := by
  let bias16 := BitVec.ofNat 16 bias
  let openExt16 := BitVec.ofNat 16 (o + e)
  let ext16 := BitVec.ofNat 16 e
  have hbias_toNat : bias16.toNat = bias := by
    dsimp only [bias16]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hoe_toNat : openExt16.toNat = o + e := by
    dsimp only [openExt16]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have he_toNat : ext16.toNat = e := by
    dsimp only [ext16]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  induction hrem : t.size - j generalizing j diagH leftH leftF dpH dpE rowMax with
  | zero =>
    have hjeq : j = t.size := by omega
    subst hjeq
    dsimp only
    unfold swNarrowInner16
    have hnlt : ¬(t.size < t.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    intro _
    have htake_all : (refSWRowAt sm.toSubFn o e q t (i + 1)).take (t.size + 1) =
        refSWRowAt sm.toSubFn o e q t (i + 1) :=
      List.take_of_length_le (by rw [refSWRowAt_len]; omega)
    rw [htake_all] at hRowMaxEq
    exact ⟨hPref, hRowMaxEq⟩
  | succ rem ih =>
    have hj_lt : j < t.size := by omega
    dsimp only
    unfold swNarrowInner16
    simp only [hj_lt, ↓reduceDIte]
    have hjp1_h : j + 1 < dpH.size := by omega
    have hjp1_e : j + 1 < dpE.size := by omega
    let upH := dpH[j + 1]'hjp1_h
    let upE := dpE[j + 1]'hjp1_e
    have hupH_if : (if h1 : j + 1 < dpH.size then dpH[j + 1]'h1 else 0#16) = upH := by simp [hjp1_h, upH]
    have hupE_if : (if h2 : j + 1 < dpE.size then dpE[j + 1]'h2 else 0#16) = upE := by simp [hjp1_e, upE]
    let subInt := (evalSubSpec32 subSpec (q[i]'hi) (t[j]'hj_lt)).toInt
    let subBiasedNat := (subInt + Int.ofNat bias16.toNat).toNat
    let subBiased16 : BitVec 16 := BitVec.ofNat 16 subBiasedNat
    let mVal := subsU16 (addsU16 diagH subBiased16) bias16
    let eVal := maxU16 (subsU16 upH openExt16) (subsU16 upE ext16)
    let fVal := maxU16 (subsU16 leftH openExt16) (subsU16 leftF ext16)
    let hVal := maxU16 mVal (maxU16 eVal fVal)
    let dpH' := dpH.setIfInBounds (j + 1) hVal
    let dpE' := dpE.setIfInBounds (j + 1) eVal
    let rowMax' := maxU16 rowMax hVal
    simp only [hupH_if, hupE_if]
    intro hFinalLt
    have hrm_eq : rowMax'.toNat = max rowMax.toNat hVal.toNat := maxU16_toNat rowMax hVal
    have hupBound : upH.toNat ≤ rowMax'.toNat := by
      have h1 := hAllHBound (j + 1) hjp1_h
      dsimp only [upH]; omega
    have hAllHBound' : ∀ k (hk : k < dpH'.size), (dpH'[k]'hk).toNat ≤ rowMax'.toNat := by
      intro k hk
      have hk_orig : k < dpH.size := by simpa [dpH'] using hk
      by_cases hkj : j + 1 = k
      · subst hkj
        rw [Array.getElem_setIfInBounds_self ..]; omega
      · rw [Array.getElem_setIfInBounds_ne hk_orig hkj]
        have := hAllHBound k hk_orig; omega
    have hMonoRest := swNarrowInner16_bounds (q[i]'hi) t subSpec bias16 openExt16 ext16 (j + 1)
      upH hVal fVal dpH' dpE' rowMax' hupBound hAllHBound'
    dsimp only [bias16, openExt16, ext16, upH, upE, subInt, subBiasedNat, subBiased16,
      mVal, eVal, fVal, hVal, dpH', dpE', rowMax'] at hMonoRest
    have hRowMax'Lt : rowMax'.toNat < 65535 - bias - maxPos := by
      have hm1 := hMonoRest.2.2.1
      dsimp only [bias16, openExt16, ext16, upH, upE, subInt, subBiasedNat, subBiased16,
        mVal, eVal, fVal, hVal, dpH', dpE', rowMax'] at hFinalLt ⊢
      omega
    have hDiagLt : diagH.toNat < 65535 - bias - maxPos := by omega
    -- Sub score bounds and exactness of `mVal`
    have hSubEq : subInt = sm.toSubFn (q[i]'hi) (t[j]'hj_lt) := by
      dsimp only [subInt, SubModel32.toSubFn]
      rw [hSpec.hLookup]
    rcases hSubBnd (q[i]'hi) (t[j]'hj_lt) with ⟨hSubLo, hSubHi⟩
    have hSubBiasedBound : subBiasedNat ≤ bias + maxPos := by
      dsimp only [subBiasedNat]; rw [hbias_toNat, hSubEq]
      simp only [Int.ofNat_eq_natCast] at hSubLo hSubHi ⊢
      omega
    have hSubBiased16_toNat : subBiased16.toNat = subBiasedNat := by
      dsimp only [subBiased16]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hNoSat : diagH.toNat + subBiased16.toNat ≤ 65535 := by
      rw [hSubBiased16_toNat]; omega
    have hmVal_toNat : mVal.toNat = (Int.ofNat diagH.toNat + sm.toSubFn (q[i]'hi) (t[j]'hj_lt)).toNat := by
      dsimp only [mVal]
      rw [biasedAddSubU16_toNat_exact diagH subBiased16 bias16 hNoSat,
          hSubBiased16_toNat, hbias_toNat]
      dsimp only [subBiasedNat]
      rw [hbias_toNat, hSubEq]
      simp only [Int.ofNat_eq_natCast] at hSubLo hSubHi ⊢
      omega
    -- Exactness of `eVal` and `fVal`
    rcases hSuff (j + 1) (by omega) (by omega) with ⟨hUpHEq, hUpEEq⟩
    have heVal_toNat : eVal.toNat =
        svClamp0 (ScoreVal.max
          (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).h.subNat (o + e))
          (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).ins.subNat e)) := by
      dsimp only [eVal]
      rw [maxU16_toNat, subsU16_toNat, subsU16_toNat, hoe_toNat, he_toNat,
          ← hUpHEq, hUpEEq, svClamp0_max_subNat]
    have hfVal_toNat : fVal.toNat =
        svClamp0 (ScoreVal.max
          (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).h.subNat (o + e))
          (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del.subNat e)) := by
      dsimp only [fVal]
      rw [maxU16_toNat, subsU16_toNat, subsU16_toNat, hoe_toNat, he_toNat,
          ← hLeftHEq, hLeftFEq, svClamp0_max_subNat]
    -- Connect `(hVal, eVal, fVal)` to `(refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]`
    have hrec_cell : (refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega) =
        let dCell  := (refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)
        let uCell  := (refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)
        let lCell  := (refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)
        let mSV    := dCell.h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))
        let insSV  := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
        let delSV  := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
        let hSV    := ScoreVal.max (.val 0) (ScoreVal.max mSV (ScoreVal.max insSV delSV))
        { h := hSV, ins := insSV, del := delSV } := by
      have hprevL' : (refSWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 :=
        (refSWRowAt_optimal sm.toSubFn o e q t i).hlen
      have hstep := swStepRow_getElem_succ sm.toSubFn o e (q[i]'hi) (bytesToList t)
        (refSWRowAt sm.toSubFn o e q t i) hprevL' j (by rw [bytesToList_length]; exact hj_lt)
      rw [getElem_bytesToList t j hj_lt] at hstep
      simpa [refSWRowAt_succ sm.toSubFn o e q t i hi] using hstep
    have hhVal_eq : ScoreVal.val (Int.ofNat hVal.toNat) =
        ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).h := by
      rw [hrec_cell]
      dsimp only [hVal]
      rw [maxU16_toNat, maxU16_toNat, hmVal_toNat, heVal_toNat, hfVal_toNat, ← hDiagEq]
      simp only [ScoreVal.addInt]
      -- Case analyze `insSV` and `delSV`
      generalize hinsSV : ScoreVal.max
        (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).h.subNat (o + e))
        (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).ins.subNat e) = insSV
      generalize hdelSV : ScoreVal.max
        (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).h.subNat (o + e))
        (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del.subNat e) = delSV
      cases insSV <;> cases delSV <;>
        simp only [svClamp0, ScoreVal.max, ScoreVal.val.injEq, Int.ofNat_eq_natCast] <;>
        repeat (first | split | omega)
    have heVal_cell : eVal.toNat =
        svClamp0 ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).ins := by
      rw [hrec_cell]; exact heVal_toNat
    have hfVal_cell : fVal.toNat =
        svClamp0 ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).del := by
      rw [hrec_cell]; exact hfVal_toNat
    -- Update prefix max invariant `hRowMaxEq'`
    have hRowMaxEq' : Int.ofNat rowMax'.toNat =
        max (refSWBestScoreAt sm.toSubFn o e q t i)
            (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 2)).foldl
              (fun b c => max b (c.h.getValD 0)) 0) := by
      have hsnoc : (refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 2) =
          (refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 1) ++
          [(refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)] := by
        have hl : j + 1 < (refSWRowAt sm.toSubFn o e q t (i + 1)).length := by
          rw [refSWRowAt_len]; omega
        have hsn : ∀ (xs : List GotohCell) (k : Nat) (hk : k < xs.length),
            xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
          intro xs k hk
          induction xs generalizing k with
          | nil => simp at hk
          | cons c rest ihx =>
            cases k with
            | zero => rfl
            | succ k' =>
              change c :: rest.take (k' + 1) = (c :: rest.take k') ++ [rest[k']'(by simp at hk; omega)]
              rw [ihx k' (by simp at hk; omega)]; rfl
        exact hsn _ (j + 1) hl
      rw [hsnoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hcell_getVal : (((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).h).getValD 0 =
          Int.ofNat hVal.toNat := by
        rw [← hhVal_eq]; rfl
      rw [hcell_getVal, hrm_eq]
      simp only [Int.ofNat_eq_natCast] at hRowMaxEq ⊢
      omega
    exact ih (j + 1) (by omega) upH hVal fVal dpH' dpE' rowMax'
      (by simp [dpH', hSzH]) (by simp [dpE', hSzE])
      hupBound hAllHBound' hUpHEq hhVal_eq hfVal_cell
      (fun k hk => by
        by_cases hkj : j + 1 = k
        · subst hkj
          rw [Array.getElem_setIfInBounds_self .., Array.getElem_setIfInBounds_self ..]
          exact ⟨hhVal_eq, heVal_cell⟩
        · rw [Array.getElem_setIfInBounds_ne (by omega) hkj,
              Array.getElem_setIfInBounds_ne (by omega) hkj]
          exact hPref k (by omega))
      (fun k hk1 hk2 => by
        have hne : j + 1 ≠ k := by omega
        rw [Array.getElem_setIfInBounds_ne (by omega) hne,
            Array.getElem_setIfInBounds_ne (by omega) hne]
        exact hSuff k (by omega) hk2)
      hRowMaxEq' (by omega) hFinalLt

private theorem list_take_one_eq_singleton {α : Type} (l : List α) (h : 0 < l.length) :
    l.take 1 = [l[0]'h] := by
  cases l with
  | nil => simp at h
  | cons _ _ => rfl

private theorem swNarrowOuter16_exact (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (maxPos bias o e : Nat)
    (hSubBnd : ∀ a b : UInt8, -(Int.ofNat bias) ≤ sm.toSubFn a b ∧ sm.toSubFn a b ≤ Int.ofNat maxPos)
    (hBiasMax : bias + maxPos < 65535)
    (hOpenExt : o + e < 65535)
    (q t : ByteArray)
    (i : Nat) (hi : i ≤ q.size)
    (dpH dpE : Array (BitVec 16)) (best : BitVec 16)
    (hSzH : dpH.size = t.size + 1)
    (hSzE : dpE.size = t.size + 1)
    (hAllHBound : ∀ k (hk : k < dpH.size), (dpH[k]'hk).toNat ≤ best.toNat)
    (hRowMatch : ∀ k (hk : k ≤ t.size),
      ScoreVal.val (Int.ofNat (dpH[k]'(by omega)).toNat) =
        ((refSWRowAt sm.toSubFn o e q t i)[k]'(by rw [refSWRowAt_len]; omega)).h ∧
      (dpE[k]'(by omega)).toNat =
        svClamp0 ((refSWRowAt sm.toSubFn o e q t i)[k]'(by rw [refSWRowAt_len]; omega)).ins)
    (hBestEq : Int.ofNat best.toNat = refSWBestScoreAt sm.toSubFn o e q t i) :
    let bias16 := BitVec.ofNat 16 bias
    let openExt16 := BitVec.ofNat 16 (o + e)
    let ext16 := BitVec.ofNat 16 e
    let finalBest := swNarrowOuter16 q t subSpec bias16 openExt16 ext16 i dpH dpE best
    finalBest.toNat < 65535 - bias - maxPos →
      Int.ofNat finalBest.toNat = refSWBestScoreAt sm.toSubFn o e q t q.size := by
  let bias16 := BitVec.ofNat 16 bias
  let openExt16 := BitVec.ofNat 16 (o + e)
  let ext16 := BitVec.ofNat 16 e
  have hoe_toNat : openExt16.toNat = o + e := by
    dsimp only [openExt16]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have he_toNat : ext16.toNat = e := by
    dsimp only [ext16]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  induction hrem : q.size - i generalizing i dpH dpE best with
  | zero =>
    have hieq : i = q.size := by omega
    subst hieq
    dsimp only
    unfold swNarrowOuter16
    have hnlt : ¬(q.size < q.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    intro _
    exact hBestEq
  | succ rem ih =>
    have hi_lt : i < q.size := by omega
    dsimp only
    unfold swNarrowOuter16
    simp only [hi_lt, ↓reduceDIte]
    have h0_h : 0 < dpH.size := by omega
    have h0_e : 0 < dpE.size := by omega
    let prevH0 := dpH[0]'h0_h
    let prevE0 := dpE[0]'h0_e
    have hp0_if : (if h0 : 0 < dpH.size then dpH[0]'h0 else 0#16) = prevH0 := by simp [h0_h, prevH0]
    have he0_if : (if h1 : 0 < dpE.size then dpE[0]'h1 else 0#16) = prevE0 := by simp [h0_e, prevE0]
    simp only [hp0_if, he0_if]
    let e0 := maxU16 (subsU16 prevH0 openExt16) (subsU16 prevE0 ext16)
    let dpH0 := dpH.setIfInBounds 0 0#16
    let dpE0 := dpE.setIfInBounds 0 e0
    have hp0_bound : prevH0.toNat ≤ best.toNat := hAllHBound 0 h0_h
    have hAllH0 : ∀ k (hk : k < dpH0.size), (dpH0[k]'hk).toNat ≤ best.toNat := by
      intro k hk
      have hk_orig : k < dpH.size := by simpa [dpH0] using hk
      by_cases hk0 : 0 = k
      · subst hk0
        rw [Array.getElem_setIfInBounds_self ..]; change 0 ≤ _; omega
      · rw [Array.getElem_setIfInBounds_ne hk_orig hk0]; exact hAllHBound k hk_orig
    rcases hRowMatch 0 (Nat.zero_le _) with ⟨hp0_eq, he0_eq⟩
    have hcell0 : (refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega) =
        let prev0 := (refSWRowAt sm.toSubFn o e q t i)[0]'(by rw [refSWRowAt_len]; omega)
        let insSV := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
        { h := ScoreVal.max (.val 0) insSV, ins := insSV, del := .negInf } := by
      have hprevL' : (refSWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 :=
        (refSWRowAt_optimal sm.toSubFn o e q t i).hlen
      simpa [refSWRowAt_succ sm.toSubFn o e q t i hi_lt] using
        swStepRow_getElem_zero sm.toSubFn o e (q[i]'hi_lt) (bytesToList t) _ hprevL'
    have hh0_zero := sw_col0_h_zero sm.toSubFn o e q t (i + 1)
    have he0_cell : e0.toNat =
        svClamp0 ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).ins := by
      rw [hcell0]
      dsimp only [e0]
      rw [maxU16_toNat, subsU16_toNat, subsU16_toNat, hoe_toNat, he_toNat,
          ← hp0_eq, he0_eq, svClamp0_max_subNat]
    have htake1 : ((refSWRowAt sm.toSubFn o e q t (i + 1)).take 1).foldl
        (fun b c => max b (c.h.getValD 0)) 0 = 0 := by
      have hlen1 : 0 < (refSWRowAt sm.toSubFn o e q t (i + 1)).length := by
        rw [refSWRowAt_len]; omega
      rw [list_take_one_eq_singleton _ hlen1, List.foldl_cons, List.foldl_nil, hh0_zero]
      rfl
    have hRowMaxInit : Int.ofNat best.toNat =
        max (refSWBestScoreAt sm.toSubFn o e q t i)
            (((refSWRowAt sm.toSubFn o e q t (i + 1)).take 1).foldl
              (fun b c => max b (c.h.getValD 0)) 0) := by
      rw [htake1, ← hBestEq]
      simp only [Int.ofNat_eq_natCast]
      omega
    have hInnerExact := swNarrowInner16_exact sm subSpec hSpec maxPos bias o e
      hSubBnd hBiasMax hOpenExt q t i hi_lt 0 (Nat.zero_le _)
      prevH0 0#16 0#16 dpH0 dpE0 best
      (by simp [dpH0, hSzH]) (by simp [dpE0, hSzE])
      hp0_bound hAllH0 hp0_eq hh0_zero.symm
      (by rw [hcell0]; rfl)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0
        rw [Array.getElem_setIfInBounds_self .., Array.getElem_setIfInBounds_self ..]
        exact ⟨hh0_zero.symm, he0_cell⟩)
      (fun k hk1 hk2 => by
        have hne : 0 ≠ k := by omega
        rw [Array.getElem_setIfInBounds_ne (by omega) hne,
            Array.getElem_setIfInBounds_ne (by omega) hne]
        exact hRowMatch k hk2)
      hRowMaxInit
    have hInnerBnd := swNarrowInner16_bounds (q[i]'hi_lt) t subSpec bias16 openExt16 ext16 0
      prevH0 0#16 0#16 dpH0 dpE0 best hp0_bound hAllH0
    dsimp only at hInnerExact hInnerBnd
    rcases hInnerBnd with ⟨hSzH', hSzE', _, hAll'⟩
    intro hFinalLt
    let step := swNarrowInner16 (q[i]'hi_lt) t subSpec bias16 openExt16 ext16 0
      prevH0 0#16 0#16 dpH0 dpE0 best
    have hMonoOut := swNarrowOuter16_mono q t subSpec bias16 openExt16 ext16 (i + 1)
      step.1 step.2.1 step.2.2 hAll'
    have hBest'Lt : step.2.2.toNat < 65535 - bias - maxPos :=
      Nat.lt_of_le_of_lt hMonoOut hFinalLt
    rcases hInnerExact hBest'Lt with ⟨hRowMatch', hBestEq'⟩
    exact ih (i + 1) (by omega) step.1 step.2.1 step.2.2
      (hSzH'.trans (by simp [dpH0, hSzH]))
      (hSzE'.trans (by simp [dpE0, hSzE]))
      hAll' hRowMatch' hBestEq' (by omega) hFinalLt

/-- **Narrow-Lane SIMD `SW` Non-Saturating Exactness Theorem**:
    Whenever `(gotohSWNarrowScore q t subSpec gapOpen gapExtend &&& simdOverflowFlag) == 0`,
    the returned unsigned score equals `refGotohLocalScore` 100%! -/
theorem gotohSWNarrowScore_exact_when_nonsat
    (sm : SubModel32) (subSpec : ByteArray) (hSpec : SubSpecMatches sm subSpec)
    (q t : ByteArray) (gapOpen gapExtend : UInt32) :
    let raw := Simd.gotohSWNarrowScore q t subSpec gapOpen gapExtend
    (raw &&& Simd.simdOverflowFlag) == 0 →
      Int.ofNat raw.toNat =
        refGotohLocalScore sm.toSubFn gapOpen.toNat gapExtend.toNat (bytesToList q) (bytesToList t) := by
  unfold Simd.gotohSWNarrowScore gotohSWNarrowScoreCore
  cases hBndOpt : subSpecBounds? subSpec with
  | none =>
    dsimp only
    intro hFalse
    exact absurd hFalse (by decide)
  | some pair =>
    rcases pair with ⟨maxPos, bias⟩
    dsimp only
    by_cases hOverCfg : (bias + maxPos ≥ 65535 || gapOpen.toNat + gapExtend.toNat ≥ 65535) = true
    · simp only [hOverCfg, ↓reduceIte]
      intro hFalse
      exact absurd hFalse (by decide)
    · simp only [hOverCfg, Bool.false_eq_true, ↓reduceIte]
      have hCfgLt : bias + maxPos < 65535 ∧ gapOpen.toNat + gapExtend.toNat < 65535 := by
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hOverCfg
        omega
      let maxH16 := swNarrowOuter16 q t subSpec
        (BitVec.ofNat 16 bias) (BitVec.ofNat 16 (gapOpen.toNat + gapExtend.toNat))
        (BitVec.ofNat 16 gapExtend.toNat) 0
        (Array.replicate (t.size + 1) 0#16) (Array.replicate (t.size + 1) 0#16) 0#16
      by_cases hSat : maxH16.toNat ≥ 65535 - bias - maxPos
      · simp only [maxH16] at hSat
        simp only [hSat, ↓reduceIte]
        intro hFalse
        exact absurd hFalse (by decide)
      · have hLtCeil : maxH16.toNat < 65535 - bias - maxPos := by omega
        simp only [maxH16] at hSat
        simp only [hSat, ↓reduceIte]
        intro _
        have hu64 : maxH16.toNat.toUInt64.toNat = maxH16.toNat := by
          have := maxH16.isLt
          exact UInt64.toNat_ofNat_of_lt (by change maxH16.toNat < 18446744073709551616; omega)
        rw [hu64]
        have hSubSound := subSpecBounds?_sound hSpec hBndOpt
        have hInitRow : ∀ k (hk : k ≤ t.size),
            ScoreVal.val (Int.ofNat ((Array.replicate (t.size + 1) 0#16)[k]'(by simp; omega)).toNat) =
              ((refSWRowAt sm.toSubFn gapOpen.toNat gapExtend.toNat q t 0)[k]'(by rw [refSWRowAt_len]; omega)).h ∧
            ((Array.replicate (t.size + 1) 0#16)[k]'(by simp; omega)).toNat =
              svClamp0 ((refSWRowAt sm.toSubFn gapOpen.toNat gapExtend.toNat q t 0)[k]'(by rw [refSWRowAt_len]; omega)).ins := by
          intro k hk
          simp only [Array.getElem_replicate, refSWRowAt_zero]
          rw [swInitRow_getElem gapOpen.toNat gapExtend.toNat t.size k (by omega)]
          by_cases hk0 : k == 0 <;> simp [hk0, svClamp0]
        have hInitBest : Int.ofNat (0#16).toNat =
            refSWBestScoreAt sm.toSubFn gapOpen.toNat gapExtend.toNat q t 0 := by
          unfold refSWBestScoreAt
          have hall : ∀ j (hj : j < (swInitRow gapOpen.toNat gapExtend.toNat t.size).length),
              ((swInitRow gapOpen.toNat gapExtend.toNat t.size)[j]'hj).h.getValD 0 = 0 := by
            intro j hj
            rw [swInitRow_getElem _ _ t.size j (by simpa using hj)]
            by_cases hj0 : j == 0 <;> simp [hj0, ScoreVal.getValD]
          unfold rowMaxH
          have hfold : ∀ (cs : List GotohCell),
              (∀ idx (h : idx < cs.length), (cs[idx]'h).h.getValD 0 = 0) →
              cs.foldl (fun b c => max b (c.h.getValD 0)) 0 = 0 := by
            intro cs hcs
            induction cs with
            | nil => rfl
            | cons c rest ihc =>
              have hc0 : c.h.getValD 0 = 0 := hcs 0 (by simp)
              simp only [List.foldl_cons, hc0]
              have hm0 : max (0 : Int) 0 = 0 := by omega
              rw [hm0]
              exact ihc (fun idx h => hcs (idx + 1) (by simp; omega))
          rw [hfold _ hall]
          rfl
        have hExact := swNarrowOuter16_exact sm subSpec hSpec maxPos bias gapOpen.toNat gapExtend.toNat
          (fun a b => ⟨(hSubSound a b).1, (hSubSound a b).2.1⟩)
          hCfgLt.1 hCfgLt.2 q t 0 (Nat.zero_le _)
          (Array.replicate (t.size + 1) 0#16) (Array.replicate (t.size + 1) 0#16) 0#16
          (by simp) (by simp)
          (fun k hk => by simp)
          hInitRow hInitBest hLtCeil
        exact hExact.trans (refSWBestScoreAt_eq_ref sm.toSubFn gapOpen.toNat gapExtend.toNat q t)

/-- High-speed Narrow-Lane SIMD Gotoh `SW` score with verified lossless fallback to `Int32`. -/
def execGotohLocalScoreSimd (sm : SubModel32) (subSpec : @& ByteArray)
    (_hSpec : SubSpecMatches sm subSpec)
    (o e : Nat) (q t : @& ByteArray)
    (hSafe : SafeGotohBound sm o e q.size t.size) : Int32 :=
  if _hU32 : o < UInt32.size ∧ e < UInt32.size then
    let raw := Simd.gotohSWNarrowScore q t subSpec (UInt32.ofNat o) (UInt32.ofNat e)
    if (raw &&& Simd.simdOverflowFlag) == 0 then
      Int32.ofInt (Int.ofNat raw.toNat)
    else
      (execGotohLocalScoreEnd sm o e q t hSafe).score
  else
    (execGotohLocalScoreEnd sm o e q t hSafe).score

theorem execGotohLocalScoreSimd_eq_ref (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (o e : Nat) (q t : ByteArray)
    (hSafe : SafeGotohBound sm o e q.size t.size) :
    (execGotohLocalScoreSimd sm subSpec hSpec o e q t hSafe).toInt =
      refGotohLocalScore sm.toSubFn o e (bytesToList q) (bytesToList t) := by
  have hFallback : (execGotohLocalScoreEnd sm o e q t hSafe).score.toInt =
      refGotohLocalScore sm.toSubFn o e (bytesToList q) (bytesToList t) := by
    have hsp := execGotohLocalScoreEnd_spec sm o e q t hSafe
    have hlim : scoreLimit = 536870911 := rfl
    have := hsp.hNonneg
    have := hsp.hBounded
    rw [hsp.hScore, i32_ofInt_toInt _ (by omega) (by omega)]
  unfold execGotohLocalScoreSimd
  split
  · next hU32 =>
    let raw := Simd.gotohSWNarrowScore q t subSpec (UInt32.ofNat o) (UInt32.ofNat e)
    by_cases hNoOver : (raw &&& Simd.simdOverflowFlag) == 0
    · simp only [raw] at hNoOver
      simp only [hNoOver, ↓reduceIte]
      have ho_eq : (UInt32.ofNat o).toNat = o := UInt32.toNat_ofNat_of_lt hU32.1
      have he_eq : (UInt32.ofNat e).toNat = e := UInt32.toNat_ofNat_of_lt hU32.2
      have hEx := gotohSWNarrowScore_exact_when_nonsat sm subSpec hSpec q t
        (UInt32.ofNat o) (UInt32.ofNat e) hNoOver
      rw [ho_eq, he_eq] at hEx
      have hsp := execGotohLocalScoreEnd_spec sm o e q t hSafe
      have hlim : scoreLimit = 536870911 := rfl
      have hNN := hsp.hNonneg
      have hBd := hsp.hBounded
      rw [← hEx] at hNN hBd
      simp only [Int.ofNat_eq_natCast] at hEx hNN hBd ⊢
      rw [i32_ofInt_toInt _ (by omega) (by omega), hEx]
    · simp only [raw] at hNoOver
      simp only [hNoOver, Bool.false_eq_true, ↓reduceIte]
      exact hFallback
  · exact hFallback

/-- **End-to-End Narrow-Lane SIMD Gotoh `SW` Optimality Theorem**. -/
theorem execGotohLocalScoreSimd_isOptimal (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (o e : Nat) (q t : ByteArray)
    (hSafe : SafeGotohBound sm o e q.size t.size) :
    IsOptimalAffineLocal sm.toSubFn o e (bytesToList q) (bytesToList t)
      (execGotohLocalScoreSimd sm subSpec hSpec o e q t hSafe).toInt := by
  rw [execGotohLocalScoreSimd_eq_ref sm subSpec hSpec o e q t hSafe]
  exact refGotohLocalScore_isOptimal sm.toSubFn o e (bytesToList q) (bytesToList t)

/-! ## 4. Workspace-Accelerated Gotoh Global (`NW`) Exactness Proof -/

private theorem nwFastInner_matches (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (o e : Nat) (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i < q.size)
    (j : Nat) (hj : j ≤ t.size)
    (diagH leftH leftF : Int32)
    (dpH dpE : Array Int32)
    (hSzH : dpH.size = t.size + 1)
    (hSzE : dpE.size = t.size + 1)
    (hdiag : diagH = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h)
    (hleftH : leftH = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).h)
    (hleftF : leftF = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).del)
    (hpref : ∀ k (hk : k ≤ j),
      dpH[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refNWRowAt_len]; omega)).h ∧
      dpE[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refNWRowAt_len]; omega)).ins)
    (hsuff : ∀ k (_hk1 : j < k) (hk2 : k ≤ t.size),
      dpH[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[k]'(by rw [refNWRowAt_len]; omega)).h ∧
      dpE[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[k]'(by rw [refNWRowAt_len]; omega)).ins) :
    let res := nwFastInner (q[i]'hi) t subSpec openExt32 ext32 j diagH leftH leftF dpH dpE
    ∃ (hSzH' : res.1.size = t.size + 1) (hSzE' : res.2.size = t.size + 1),
      ∀ k (hk : k ≤ t.size),
        res.1[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refNWRowAt_len]; omega)).h ∧
        res.2[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refNWRowAt_len]; omega)).ins := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, hmLim⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  induction hrem : t.size - j generalizing j diagH leftH leftF dpH dpE with
  | zero =>
    have hjeq : j = t.size := by omega
    subst hjeq
    dsimp only
    unfold nwFastInner
    have hnlt : ¬(t.size < t.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    exact ⟨hSzH, hSzE, hpref⟩
  | succ rem ih =>
    have hj_lt : j < t.size := by omega
    dsimp only
    unfold nwFastInner
    simp only [hj_lt, ↓reduceDIte]
    have hjp1_h : j + 1 < dpH.size := by omega
    have hjp1_e : j + 1 < dpE.size := by omega
    let upH := dpH[j + 1]'hjp1_h
    let upE := dpE[j + 1]'hjp1_e
    have hupH_if : (if h1 : j + 1 < dpH.size then dpH[j + 1]'h1 else nwNegInf32) = upH := by simp [hjp1_h, upH]
    have hupE_if : (if h2 : j + 1 < dpE.size then dpE[j + 1]'h2 else nwNegInf32) = upE := by simp [hjp1_e, upE]
    simp only [hupH_if, hupE_if]
    rcases hsuff (j + 1) (by omega) (by omega) with ⟨hup1, hup2⟩
    have hdB_raw := refNWRowAt_bounded sm o e q t i (by omega) j hj
    have huB_raw := refNWRowAt_bounded sm o e q t i (by omega) (j + 1) (by omega)
    have hlB_raw := refNWRowAt_bounded sm o e q t (i + 1) (by omega) j hj
    have hSafe_u : (i + (j + 1) + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have hSafe_d : (i + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_u
    have hSafe_l : (i + 1 + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have hdB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_d hdB_raw.1, svBounded_mono hSafe_d hdB_raw.2.1, svBounded_mono hSafe_d hdB_raw.2.2⟩
    have huB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_u huB_raw.1, svBounded_mono hSafe_u huB_raw.2.1, svBounded_mono hSafe_u huB_raw.2.2⟩
    have hlB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_l hlB_raw.1, svBounded_mono hSafe_l hlB_raw.2.1, svBounded_mono hSafe_l hlB_raw.2.2⟩
    have hsubLim : (sm.sub32 (q[i]'hi) (t[j]'hj_lt)).toInt.natAbs ≤ scoreLimit :=
      Nat.le_trans (sm.hBound _ _) hmLim
    have hmResB : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))) :=
      svBounded_mono (by omega) (svBounded_addInt hdB.1 hsubLim)
    have hi1B : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)).h.subNat (o + e)) :=
      svBounded_mono (by omega) (svBounded_subNat (p := o + e) huB.1)
    have hi2B : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)).ins.subNat e) :=
      svBounded_mono (by omega) (svBounded_subNat (p := e) huB.2.1)
    have hd1B : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).h.subNat (o + e)) :=
      svBounded_mono (by omega) (svBounded_subNat (p := o + e) hlB.1)
    have hd2B : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).del.subNat e) :=
      svBounded_mono (by omega) (svBounded_subNat (p := e) hlB.2.2)
    -- Note `nwAddI32 = addInt32`, `nwSubI32 = subNat32`, `nwMaxI32 = maxI32` definitionally!
    have hm_eq : nwAddI32 diagH (evalSubSpec32 subSpec (q[i]'hi) (t[j]'hj_lt)) =
        encodeScoreVal (((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h.addInt
          (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))) := by
      rw [hSpec.hLookup, hdiag]
      exact addInt32_encode _ _ hdB.1 hsubLim
    have he_eq : nwMaxI32 (nwSubI32 upH openExt32) (nwSubI32 upE ext32) =
        encodeScoreVal (ScoreVal.max
          (((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)).h.subNat (o + e))
          (((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)).ins.subNat e)) := by
      dsimp only [upH, upE]
      change maxI32 (subNat32 _ openExt32) (subNat32 _ ext32) = _
      rw [hup1, hup2, subNat32_encode _ (o + e) openExt32 hOE huB.1 hoLim,
          subNat32_encode _ e ext32 hE huB.2.1 heLim, maxI32_encode _ _ hi1B hi2B]
    have hf_eq : nwMaxI32 (nwSubI32 leftH openExt32) (nwSubI32 leftF ext32) =
        encodeScoreVal (ScoreVal.max
          (((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).h.subNat (o + e))
          (((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).del.subNat e)) := by
      change maxI32 (subNat32 leftH openExt32) (subNat32 leftF ext32) = _
      rw [hleftH, hleftF, subNat32_encode _ (o + e) openExt32 hOE hlB.1 hoLim,
          subNat32_encode _ e ext32 hE hlB.2.2 heLim, maxI32_encode _ _ hd1B hd2B]
    have hrec_cell : (refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega) =
        let dCell  := (refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)
        let uCell  := (refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)
        let lCell  := (refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)
        let mVal   := dCell.h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))
        let insVal := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
        let delVal := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
        let hVal   := ScoreVal.max mVal (ScoreVal.max insVal delVal)
        { h := hVal, ins := insVal, del := delVal } := by
      have hprevL' : (refNWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 :=
        (refNWRowAt_optimal sm.toSubFn o e q t i).hlen
      have hstep := nwStepRow_getElem_succ sm.toSubFn o e (q[i]'hi) (bytesToList t)
        (refNWRowAt sm.toSubFn o e q t i) hprevL' j (by rw [bytesToList_length]; exact hj_lt)
      rw [getElem_bytesToList t j hj_lt] at hstep
      simpa [refNWRowAt_succ sm.toSubFn o e q t i hi] using hstep
    let eVal := nwMaxI32 (nwSubI32 upH openExt32) (nwSubI32 upE ext32)
    let fVal := nwMaxI32 (nwSubI32 leftH openExt32) (nwSubI32 leftF ext32)
    let mVal := nwAddI32 diagH (evalSubSpec32 subSpec (q[i]'hi) (t[j]'hj_lt))
    let hVal := nwMaxI32 mVal (nwMaxI32 eVal fVal)
    have hh_final : hVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).h := by
      dsimp only [hVal, mVal, eVal, fVal]
      change maxI32 _ (maxI32 _ _) = _
      rw [hm_eq, he_eq, hf_eq,
          maxI32_encode _ _ (svBounded_max hi1B hi2B) (svBounded_max hd1B hd2B),
          maxI32_encode _ _ hmResB (svBounded_max (svBounded_max hi1B hi2B) (svBounded_max hd1B hd2B)),
          hrec_cell]
    have he_final : eVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).ins := by
      dsimp only [eVal]
      rw [he_eq, hrec_cell]
    have hf_final : fVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).del := by
      dsimp only [fVal]
      rw [hf_eq, hrec_cell]
    exact ih (j + 1) (by omega) upH hVal fVal
      (dpH.setIfInBounds (j + 1) hVal) (dpE.setIfInBounds (j + 1) eVal)
      (by simp [hSzH]) (by simp [hSzE])
      hup1 hh_final hf_final
      (fun k hk => by
        by_cases hkj : j + 1 = k
        · subst hkj
          rw [Array.getElem_setIfInBounds_self .., Array.getElem_setIfInBounds_self ..]
          exact ⟨hh_final, he_final⟩
        · rw [Array.getElem_setIfInBounds_ne (by omega) hkj,
              Array.getElem_setIfInBounds_ne (by omega) hkj]
          exact hpref k (by omega))
      (fun k hk1 hk2 => by
        have hne : j + 1 ≠ k := by omega
        rw [Array.getElem_setIfInBounds_ne (by omega) hne,
            Array.getElem_setIfInBounds_ne (by omega) hne]
        exact hsuff k (by omega) hk2)
      (by omega)

private theorem nwFastOuter_matches (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (o e : Nat) (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i ≤ q.size)
    (dpH dpE : Array Int32)
    (hSzH : dpH.size = t.size + 1)
    (hSzE : dpE.size = t.size + 1)
    (hRow : ∀ k (hk : k ≤ t.size),
      dpH[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[k]'(by rw [refNWRowAt_len]; omega)).h ∧
      dpE[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[k]'(by rw [refNWRowAt_len]; omega)).ins) :
    let finalH := nwFastOuter q t subSpec openExt32 ext32 i dpH dpE
    ∃ (hSzF : finalH.size = t.size + 1),
      ∀ k (hk : k ≤ t.size),
        finalH[k]'(by omega) = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t q.size)[k]'(by rw [refNWRowAt_len]; omega)).h := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  induction hrem : q.size - i generalizing i dpH dpE with
  | zero =>
    have hieq : i = q.size := by omega
    subst hieq
    dsimp only
    unfold nwFastOuter
    have hnlt : ¬(q.size < q.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    exact ⟨hSzH, fun k hk => (hRow k hk).1⟩
  | succ rem ih =>
    have hi_lt : i < q.size := by omega
    dsimp only
    unfold nwFastOuter
    simp only [hi_lt, ↓reduceDIte]
    have h0_h : 0 < dpH.size := by omega
    have h0_e : 0 < dpE.size := by omega
    let prevH0 := dpH[0]'h0_h
    let prevE0 := dpE[0]'h0_e
    have hp0_if : (if h0 : 0 < dpH.size then dpH[0]'h0 else 0) = prevH0 := by simp [h0_h, prevH0]
    have he0_if : (if h1 : 0 < dpE.size then dpE[0]'h1 else nwNegInf32) = prevE0 := by simp [h0_e, prevE0]
    simp only [hp0_if, he0_if]
    rcases hRow 0 (Nat.zero_le _) with ⟨hp0_eq, he0_eq⟩
    have h0B_raw := refNWRowAt_bounded sm o e q t i (by omega) 0 (Nat.zero_le _)
    have hSafe_0 : (i + 0 + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have h0H_B : ScoreValBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[0]'(by rw [refNWRowAt_len]; omega)).h :=
      svBounded_mono hSafe_0 h0B_raw.1
    have h0I_B : ScoreValBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[0]'(by rw [refNWRowAt_len]; omega)).ins :=
      svBounded_mono hSafe_0 h0B_raw.2.1
    have hcell0 : (refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega) =
        let prev0 := (refNWRowAt sm.toSubFn o e q t i)[0]'(by rw [refNWRowAt_len]; omega)
        let insSV := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
        { h := insSV, ins := insSV, del := .negInf } := by
      have hprevL' : (refNWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 :=
        (refNWRowAt_optimal sm.toSubFn o e q t i).hlen
      simpa [refNWRowAt_succ sm.toSubFn o e q t i hi_lt] using
        nwStepRow_getElem_zero sm.toSubFn o e (q[i]'hi_lt) (bytesToList t) _ hprevL'
    let e0 := nwMaxI32 (nwSubI32 prevH0 openExt32) (nwSubI32 prevE0 ext32)
    have he0_h : e0 = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega)).h := by
      dsimp only [e0, prevH0, prevE0]
      change maxI32 (subNat32 _ openExt32) (subNat32 _ ext32) = _
      rw [hp0_eq, he0_eq,
          subNat32_encode _ (o + e) openExt32 hOE h0H_B hoLim,
          subNat32_encode _ e ext32 hE h0I_B heLim,
          maxI32_encode _ _
            (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B))
            (svBounded_mono (by omega) (svBounded_subNat (p := e) h0I_B)),
          hcell0]
    have he0_i : e0 = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega)).ins := by
      rw [hcell0] at he0_h ⊢; exact he0_h
    have hIn := nwFastInner_matches sm subSpec hSpec o e openExt32 ext32 hOE hE q t hSafe
      i hi_lt 0 (Nat.zero_le _) prevH0 e0 nwNegInf32
      (dpH.setIfInBounds 0 e0) (dpE.setIfInBounds 0 e0)
      (by simp [hSzH]) (by simp [hSzE])
      hp0_eq he0_h (by rw [hcell0]; rfl)
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0
        rw [Array.getElem_setIfInBounds_self .., Array.getElem_setIfInBounds_self ..]
        exact ⟨he0_h, he0_i⟩)
      (fun k hk1 hk2 => by
        have hne : 0 ≠ k := by omega
        rw [Array.getElem_setIfInBounds_ne (by omega) hne,
            Array.getElem_setIfInBounds_ne (by omega) hne]
        exact hRow k hk2)
    dsimp only at hIn
    rcases hIn with ⟨hSzH', hSzE', hRow'⟩
    exact ih (i + 1) (by omega) _ _ hSzH' hSzE' hRow' (by omega)

/-- **Workspace-Accelerated `NW` Non-Overflow Exactness Theorem**:
    Whenever `(gotohNWScoreFast q t subSpec gapOpen gapExtend &&& simdOverflowFlag) == 0`,
    the unpacked 32-bit signed result equals `refGotohGlobalScore` 100%! -/
theorem gotohNWScoreFast_exact_when_nonsat
    (sm : SubModel32) (subSpec : ByteArray) (hSpec : SubSpecMatches sm subSpec)
    (q t : ByteArray) (gapOpen gapExtend : UInt32) :
    let raw := Simd.gotohNWScoreFast q t subSpec gapOpen gapExtend
    (raw &&& Simd.simdOverflowFlag) == 0 →
      (Int32.ofBitVec (raw.toBitVec.truncate 32)).toInt =
        refGotohGlobalScore sm.toSubFn gapOpen.toNat gapExtend.toNat (bytesToList q) (bytesToList t) := by
  unfold Simd.gotohNWScoreFast gotohNWScoreFastCore
  cases hBndOpt : subSpecBounds? subSpec with
  | none =>
    dsimp only
    intro hFalse
    exact absurd hFalse (by decide)
  | some pair =>
    rcases pair with ⟨maxPos, bias⟩
    dsimp only
    let maxAbs := max maxPos bias
    let o := gapOpen.toNat
    let e := gapExtend.toNat
    by_cases hOver : (q.size + t.size + 1) * (maxAbs + o + e) > 536870911
    · simp only [maxAbs, o, e] at hOver
      simp only [hOver, ↓reduceIte]
      intro hFalse
      exact absurd hFalse (by decide)
    · simp only [maxAbs, o, e] at hOver
      simp only [hOver, ↓reduceIte]
      intro _
      have hSubSound := subSpecBounds?_sound hSpec hBndOpt
      let sm' : SubModel32 := {
        sub32  := sm.sub32
        maxAbs := max maxPos bias
        hBound := fun a b => (hSubSound a b).2.2
      }
      have hSpec' : SubSpecMatches sm' subSpec := ⟨hSpec.hValidSz, hSpec.hLookup⟩
      have hSafe' : SafeGotohBound sm' o e q.size t.size := by
        unfold SafeGotohBound
        have hlim : scoreLimit = 536870911 := rfl
        dsimp only [sm', o, e]
        omega
      rcases safeBound_parts hSafe' with ⟨hoLim, heLim, _⟩
      have hlim_val : scoreLimit = 536870911 := rfl
      let openExt32 := Int32.ofInt (Int.ofNat (o + e))
      let ext32 := Int32.ofInt (Int.ofNat e)
      have hOE : openExt32.toInt = Int.ofNat (o + e) := by
        simp only [openExt32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
      have hE : ext32.toInt = Int.ofNat e := by
        simp only [ext32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
      let dpH0 := Array.ofFn (fun (k : Fin (t.size + 1)) =>
        if k.val == 0 then (0 : Int32) else Int32.ofInt (-(Int.ofNat (o + e * k.val))))
      let dpE0 := Array.replicate (t.size + 1) nwNegInf32
      have hInitRow : ∀ k (hk : k ≤ t.size),
          dpH0[k]'(by simp [dpH0]; omega) =
            encodeScoreVal ((refNWRowAt sm'.toSubFn o e q t 0)[k]'(by rw [refNWRowAt_len]; omega)).h ∧
          dpE0[k]'(by simp [dpE0]; omega) =
            encodeScoreVal ((refNWRowAt sm'.toSubFn o e q t 0)[k]'(by rw [refNWRowAt_len]; omega)).ins := by
        intro k hk
        simp only [dpH0, dpE0, Array.getElem_ofFn, Array.getElem_replicate, refNWRowAt_zero]
        rw [nwInitRow_getElem o e t.size k (by omega)]
        by_cases hk0 : k == 0
        · simp [hk0, encodeScoreVal, nwNegInf32, negInf32]
        · simp [hk0, encodeScoreVal, nwNegInf32, negInf32]
      rcases nwFastOuter_matches sm' subSpec hSpec' o e openExt32 ext32 hOE hE q t hSafe'
          0 (Nat.zero_le _) dpH0 dpE0 (by simp [dpH0]) (by simp [dpE0]) hInitRow with
        ⟨hSzF, hFinalGet⟩
      let finalH := nwFastOuter q t subSpec openExt32 ext32 0 dpH0 dpE0
      have hlast : t.size < finalH.size := by dsimp only [finalH]; omega
      have hres_if : (if h : t.size < finalH.size then finalH[t.size]'h else 0) = finalH[t.size]'hlast := by
        simp [hlast]
      change (Int32.ofBitVec ((UInt64.ofBitVec ((if h : t.size < finalH.size then finalH[t.size]'h else 0).toBitVec.zeroExtend 64)).toBitVec.truncate 32)).toInt = _
      rw [hres_if, i32_zeroExtend64_truncate32]
      have hLastEq := hFinalGet t.size (Nat.le_refl _)
      change finalH[t.size]'hlast = _ at hLastEq
      rw [hLastEq]
      -- Connect `encodeScoreVal ((refNWRowAt sm'.toSubFn ...)[t.size]).h` to `refGotohGlobalScore`
      have hsub_fn : sm'.toSubFn = sm.toSubFn := rfl
      have hB := refNWRowAt_bounded sm' o e q t q.size (Nat.le_refl _) t.size (Nat.le_refl _)
      have hH_B : ScoreValBounded scoreLimit ((refNWRowAt sm'.toSubFn o e q t q.size)[t.size]'(by rw [refNWRowAt_len]; omega)).h :=
        svBounded_mono hSafe' hB.1
      have hopt := (refNWRowAt_optimal sm'.toSubFn o e q t q.size).hopt t.size
        (by rw [bytesToList_length]; omega)
      have hex : ∃ tr, ValidGlobalTrace ((bytesToList q).take q.size) ((bytesToList t).take t.size) tr := by
        have hv := (ValidGlobalTrace.empty_right_replicate ((bytesToList q).take q.size)).append
                     (ValidGlobalTrace.empty_left_replicate ((bytesToList t).take t.size))
        simp only [List.append_nil, List.nil_append] at hv
        exact ⟨_, hv⟩
      rcases hopt.hOpt.nonempty_val hex.choose_spec with ⟨v, hv⟩
      rw [hv] at hH_B ⊢
      simp only [ScoreValBounded] at hH_B
      simp only [encodeScoreVal]
      rw [i32_ofInt_toInt v (by omega) (by omega)]
      have hrow_eq : refNWRowAt sm'.toSubFn o e q t q.size =
          nwFinalRow sm'.toSubFn o e (bytesToList q) (bytesToList t) := by
        unfold refNWRowAt nwFinalRow
        have htake : (bytesToList q).take q.size = bytesToList q :=
          List.take_of_length_le (by rw [bytesToList_length]; omega)
        rw [htake, bytesToList_length]
      have hgetLast : ∀ (l : List GotohCell) (m : Nat) (hl : l.length = m + 1),
          (l.getLastD default) = l[m]'(by omega) := by
        intro l m hl
        induction l generalizing m with
        | nil => simp at hl
        | cons x xs ihx =>
          cases xs with
          | nil => have hm : m = 0 := by simp at hl; omega
                   subst hm; rfl
          | cons y ys =>
            cases m with
            | zero => simp at hl
            | succ m' => exact ihx m' (by simp only [List.length_cons] at hl ⊢; omega)
      unfold refGotohGlobalScore
      rw [← hsub_fn, ← hrow_eq,
          hgetLast _ t.size (refNWRowAt_len sm'.toSubFn o e q t q.size), hv]
      rfl

/-- High-speed Workspace/SIMD Gotoh Global (`NW`) score with verified lossless fallback to `Int32`. -/
def execGotohGlobalScoreSimd (sm : SubModel32) (subSpec : @& ByteArray)
    (_hSpec : SubSpecMatches sm subSpec)
    (o e : Nat) (q t : @& ByteArray)
    (hSafe : SafeGotohBound sm o e q.size t.size) : Int32 :=
  if _hU32 : o < UInt32.size ∧ e < UInt32.size then
    let raw := Simd.gotohNWScoreFast q t subSpec (UInt32.ofNat o) (UInt32.ofNat e)
    if (raw &&& Simd.simdOverflowFlag) == 0 then
      Int32.ofBitVec (raw.toBitVec.truncate 32)
    else
      execGotohGlobalScore sm o e q t hSafe
  else
    execGotohGlobalScore sm o e q t hSafe

theorem execGotohGlobalScoreSimd_eq_ref (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (o e : Nat) (q t : ByteArray)
    (hSafe : SafeGotohBound sm o e q.size t.size) :
    (execGotohGlobalScoreSimd sm subSpec hSpec o e q t hSafe).toInt =
      refGotohGlobalScore sm.toSubFn o e (bytesToList q) (bytesToList t) := by
  unfold execGotohGlobalScoreSimd
  split
  · next hU32 =>
    let raw := Simd.gotohNWScoreFast q t subSpec (UInt32.ofNat o) (UInt32.ofNat e)
    by_cases hNoOver : (raw &&& Simd.simdOverflowFlag) == 0
    · simp only [raw] at hNoOver
      simp only [hNoOver, ↓reduceIte]
      have ho_eq : (UInt32.ofNat o).toNat = o := UInt32.toNat_ofNat_of_lt hU32.1
      have he_eq : (UInt32.ofNat e).toNat = e := UInt32.toNat_ofNat_of_lt hU32.2
      have hEx := gotohNWScoreFast_exact_when_nonsat sm subSpec hSpec q t
        (UInt32.ofNat o) (UInt32.ofNat e) hNoOver
      rw [ho_eq, he_eq] at hEx
      exact hEx
    · simp only [raw] at hNoOver
      simp only [hNoOver, Bool.false_eq_true, ↓reduceIte]
      exact execGotohGlobalScore_eq_ref sm o e q t hSafe
  · exact execGotohGlobalScore_eq_ref sm o e q t hSafe

/-- **End-to-End Workspace/SIMD Gotoh Global (`NW`) Optimality Theorem**. -/
theorem execGotohGlobalScoreSimd_isOptimal (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (o e : Nat) (q t : ByteArray)
    (hSafe : SafeGotohBound sm o e q.size t.size) :
    IsOptimalAffineGlobal sm.toSubFn o e (bytesToList q) (bytesToList t)
      (execGotohGlobalScoreSimd sm subSpec hSpec o e q t hSafe).toInt := by
  rw [execGotohGlobalScoreSimd_eq_ref sm subSpec hSpec o e q t hSafe]
  exact refGotohGlobalScore_isOptimal sm.toSubFn o e (bytesToList q) (bytesToList t)

end LeanAlign.ExecDP
