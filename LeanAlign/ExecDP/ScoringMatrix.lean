import LeanAlign.RefDP
import LeanAlign.ExecDP.Levenshtein

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP

/-!
# Layer 3 Foundation: `Int32` Sentinel Arithmetic & Substitution Models (`BLOSUM62` / Custom)

1. Establishes an exact order-preserving bijection between bounded `ScoreVal` (`-∞ ∪ ℤ`)
   and fixed-width signed `Int32` with sentinel `negInf32 = -1073741824` (`-2^30`), proving
   exactness of `addInt32`, `subNat32`, and branchless `maxI32` whenever finite magnitudes
   stay within `scoreLimit = 536870911` (`2^29 - 1`).
2. Provides formally certified substitution models (`SubModel32`):
   - `simpleSubModel`: parameterized `(matchScore, mismatchPenalty)`
   - `blosum62SubModel`: full 24x24 NCBI `BLOSUM62` matrix (`"ARNDCQEGHILKMFPSTWYVBZX*"`),
     matching `parasail.blosum62` byte-for-byte with unchecked O(1) lookup
   - `mkCustomSubModel?`: arbitrary 256x256 `Int32` lookup table validated at the FFI boundary
-/

/-- Fixed-width `-∞` sentinel `-2^30 = -1073741824`. Every finite value in `[-1073741822, 1073741822]`
    lies strictly above `negInf32` and strictly inside `Int32` (`[-2^31, 2^31 - 1]`). -/
@[inline]
def negInf32 : Int32 := -1073741824

/-- Per-cell finite score magnitude ceiling `2^29 - 1 = 536,870,911`. -/
@[inline]
def scoreLimit : Nat := 536870911

@[inline]
def maxI32 (a b : Int32) : Int32 :=
  if a ≥ b then a else b

@[inline]
def addInt32 (x delta : Int32) : Int32 :=
  if x == negInf32 then negInf32 else x + delta

@[inline]
def subNat32 (x pen : Int32) : Int32 :=
  if x == negInf32 then negInf32 else x - pen

/-- Mathematical encoding of `ScoreVal` into `Int32`. -/
def encodeScoreVal : ScoreVal → Int32
  | .negInf => negInf32
  | .val v  => Int32.ofInt v

/-- Predicate asserting a `ScoreVal` is either `.negInf` or `.val v` with `|v| ≤ bound`. -/
def ScoreValBounded (bound : Nat) : ScoreVal → Prop
  | .negInf => True
  | .val v  => v.natAbs ≤ bound

/-! ## Exact `Int32` Non-Overflow & Sentinel Separation Theorems -/

theorem negInf32_toInt : negInf32.toInt = -1073741824 := rfl

theorem i32_ofInt_toInt (v : Int) (h1 : -1073741823 ≤ v) (h2 : v ≤ 1073741823) :
    (Int32.ofInt v).toInt = v := by
  rw [Int32.toInt_ofInt]
  have hs : (Int32.size : Int) = 4294967296 := rfl
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem i32_add_toInt (a b : Int32)
    (h1 : -1073741823 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt ≤ 1073741823) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem i32_sub_toInt (a b : Int32)
    (h1 : -1073741823 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt ≤ 1073741823) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub]
  exact Int.bmod_eq_of_le (by omega) (by omega)

theorem i32_eq_of_toInt_eq {a b : Int32} (h : a.toInt = b.toInt) : a = b := by
  have h1 := Int32.ofInt_toInt (x := a)
  have h2 := Int32.ofInt_toInt (x := b)
  rw [← h1, ← h2, h]

theorem ofInt_ne_negInf32 (v : Int) (hv : v.natAbs ≤ 1073741822) :
    (Int32.ofInt v == negInf32) = false := by
  apply beq_false_of_ne
  intro heq
  have ht := congrArg Int32.toInt heq
  rw [i32_ofInt_toInt v (by omega) (by omega), negInf32_toInt] at ht
  omega

theorem ofInt_gt_negInf32 (v : Int) (hv : v.natAbs ≤ 1073741822) :
    negInf32 < Int32.ofInt v := by
  rw [Int32.lt_iff_toInt_lt, negInf32_toInt, i32_ofInt_toInt v (by omega) (by omega)]
  omega

/-- Injectivity of `encodeScoreVal` on bounded `ScoreVal`s. -/
theorem encodeScoreVal_inj {sv₁ sv₂ : ScoreVal}
    (hb₁ : ScoreValBounded 1073741822 sv₁)
    (hb₂ : ScoreValBounded 1073741822 sv₂)
    (heq : encodeScoreVal sv₁ = encodeScoreVal sv₂) : sv₁ = sv₂ := by
  cases sv₁ with
  | negInf =>
    cases sv₂ with
    | negInf => rfl
    | val v₂ =>
      simp only [ScoreValBounded] at hb₂
      simp only [encodeScoreVal] at heq
      have hne := ofInt_ne_negInf32 v₂ hb₂
      rw [← heq] at hne
      simp at hne
  | val v₁ =>
    simp only [ScoreValBounded] at hb₁
    cases sv₂ with
    | negInf =>
      simp only [encodeScoreVal] at heq
      have hne := ofInt_ne_negInf32 v₁ hb₁
      rw [heq] at hne
      simp at hne
    | val v₂ =>
      simp only [ScoreValBounded] at hb₂
      simp only [encodeScoreVal] at heq
      have ht := congrArg Int32.toInt heq
      rw [i32_ofInt_toInt v₁ (by omega) (by omega),
          i32_ofInt_toInt v₂ (by omega) (by omega)] at ht
      rw [ht]

/-- Exact simulation of `ScoreVal.addInt` by `addInt32`. -/
theorem addInt32_encode (sv : ScoreVal) (delta : Int32)
    (hb : ScoreValBounded scoreLimit sv)
    (hd : delta.toInt.natAbs ≤ scoreLimit) :
    addInt32 (encodeScoreVal sv) delta = encodeScoreVal (sv.addInt delta.toInt) := by
  have hlim : scoreLimit = 536870911 := rfl
  cases sv with
  | negInf =>
    simp [addInt32, encodeScoreVal, ScoreVal.addInt]
  | val v =>
    simp only [ScoreValBounded] at hb
    unfold addInt32 encodeScoreVal ScoreVal.addInt
    rw [ofInt_ne_negInf32 v (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply i32_eq_of_toInt_eq
    have hv_toInt := i32_ofInt_toInt v (by omega) (by omega)
    rw [i32_add_toInt _ _ (by omega) (by omega), hv_toInt,
        i32_ofInt_toInt (v + delta.toInt) (by omega) (by omega)]

/-- Exact simulation of `ScoreVal.subNat` by `subNat32`. -/
theorem subNat32_encode (sv : ScoreVal) (p : Nat) (pen32 : Int32)
    (hpen : pen32.toInt = Int.ofNat p)
    (hb : ScoreValBounded scoreLimit sv)
    (hp : p ≤ scoreLimit) :
    subNat32 (encodeScoreVal sv) pen32 = encodeScoreVal (sv.subNat p) := by
  have hlim : scoreLimit = 536870911 := rfl
  simp only [Int.ofNat_eq_natCast] at hpen
  cases sv with
  | negInf =>
    simp [subNat32, encodeScoreVal, ScoreVal.subNat]
  | val v =>
    simp only [ScoreValBounded] at hb
    unfold subNat32 encodeScoreVal ScoreVal.subNat
    rw [ofInt_ne_negInf32 v (by omega)]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.ofNat_eq_natCast]
    apply i32_eq_of_toInt_eq
    have hv_toInt := i32_ofInt_toInt v (by omega) (by omega)
    rw [i32_sub_toInt _ _ (by omega) (by omega), hv_toInt, hpen,
        i32_ofInt_toInt (v - ↑p) (by omega) (by omega)]

/-- Exact simulation of `ScoreVal.max` by branchless `maxI32` (holds up to `2 * scoreLimit`). -/
theorem maxI32_encode (sv₁ sv₂ : ScoreVal)
    (hb₁ : ScoreValBounded 1073741822 sv₁)
    (hb₂ : ScoreValBounded 1073741822 sv₂) :
    maxI32 (encodeScoreVal sv₁) (encodeScoreVal sv₂) = encodeScoreVal (ScoreVal.max sv₁ sv₂) := by
  cases sv₁ with
  | negInf =>
    cases sv₂ with
    | negInf => simp [maxI32, encodeScoreVal, ScoreVal.max]
    | val v₂ =>
      simp only [ScoreValBounded] at hb₂
      unfold maxI32 encodeScoreVal ScoreVal.max
      have hlt := ofInt_gt_negInf32 v₂ hb₂
      have hnge : ¬(negInf32 ≥ Int32.ofInt v₂) := by
        rw [ge_iff_le, Int32.le_iff_toInt_le]
        rw [Int32.lt_iff_toInt_lt] at hlt
        omega
      simp [hnge]
  | val v₁ =>
    simp only [ScoreValBounded] at hb₁
    cases sv₂ with
    | negInf =>
      unfold maxI32 encodeScoreVal ScoreVal.max
      have hlt := ofInt_gt_negInf32 v₁ hb₁
      have hge : Int32.ofInt v₁ ≥ negInf32 := by
        rw [ge_iff_le, Int32.le_iff_toInt_le]
        rw [Int32.lt_iff_toInt_lt] at hlt
        omega
      simp [hge]
    | val v₂ =>
      simp only [ScoreValBounded] at hb₂
      unfold maxI32 encodeScoreVal ScoreVal.max
      have h1 := i32_ofInt_toInt v₁ (by omega) (by omega)
      have h2 := i32_ofInt_toInt v₂ (by omega) (by omega)
      by_cases hcmp : v₁ ≥ v₂
      · have hge32 : Int32.ofInt v₁ ≥ Int32.ofInt v₂ := by
          rw [ge_iff_le, Int32.le_iff_toInt_le, h1, h2]; omega
        simp [hcmp, hge32]
      · have hnge32 : ¬(Int32.ofInt v₁ ≥ Int32.ofInt v₂) := by
          rw [ge_iff_le, Int32.le_iff_toInt_le, h1, h2]; omega
        simp [hcmp, hnge32]

/-! ## Certified `Int32` Substitution Models (`SubModel32`) -/

/-- Certified `Int32` substitution model carrying an erased compile-time magnitude bound `maxAbs`. -/
structure SubModel32 where
  sub32  : UInt8 → UInt8 → Int32
  maxAbs : Nat
  hBound : ∀ a b : UInt8, (sub32 a b).toInt.natAbs ≤ maxAbs

namespace SubModel32

/-- Mathematical `Int` substitution function induced by `m : SubModel32`. -/
@[inline]
def toSubFn (m : SubModel32) (a b : UInt8) : Int :=
  (m.sub32 a b).toInt

end SubModel32

/-- Construct a simple match/mismatch `SubModel32` from `matchScore` and `mismatchPenalty ≥ 0`.
    Note: `negMismatch32 = -(mismatchPenalty : Int32)` matches `AffineScoring.subFn`. -/
def simpleSubModel (matchScore negMismatchScore : Int32) : SubModel32 where
  sub32  := fun a b => if a == b then matchScore else negMismatchScore
  maxAbs := max matchScore.toInt.natAbs negMismatchScore.toInt.natAbs
  hBound := by
    intro a b
    by_cases hab : a == b
    · simp [hab]; omega
    · simp [hab]; omega

theorem simpleSubModel_eq_affineScoring (cfg : AffineScoring)
    (hm1 : -1073741823 ≤ cfg.matchScore) (hm2 : cfg.matchScore ≤ 1073741823)
    (hx : cfg.mismatchPenalty ≤ 1073741823) :
    (simpleSubModel (Int32.ofInt cfg.matchScore)
                    (Int32.ofInt (-(Int.ofNat cfg.mismatchPenalty)))).toSubFn =
      cfg.subFn := by
  funext a b
  unfold SubModel32.toSubFn simpleSubModel AffineScoring.subFn
  dsimp only
  simp only [Int.ofNat_eq_natCast] at *
  by_cases hab : a == b
  · simp only [hab, ↓reduceIte]
    exact i32_ofInt_toInt cfg.matchScore hm1 hm2
  · simp only [hab, Bool.false_eq_true, ↓reduceIte]
    exact i32_ofInt_toInt (-↑cfg.mismatchPenalty) (by omega) (by omega)

/-! ### Built-In NCBI `BLOSUM62` 24x24 Substitution Matrix -/

/-- Map any ASCII byte `b` to its `BLOSUM62` residue index in `0 .. 23`
    (`"ARNDCQEGHILKMFPSTWYVBZX*"`, case-insensitive, matching `parasail.blosum62.mapper`). -/
@[inline]
def blosum62Index (b : UInt8) : Fin 24 :=
  let upper : UInt8 := if 97 ≤ b && b ≤ 122 then b - 32 else b
  if upper == 65 then ⟨0,  by decide⟩ -- 'A'
  else if upper == 82 then ⟨1,  by decide⟩ -- 'R'
  else if upper == 78 then ⟨2,  by decide⟩ -- 'N'
  else if upper == 68 then ⟨3,  by decide⟩ -- 'D'
  else if upper == 67 then ⟨4,  by decide⟩ -- 'C'
  else if upper == 81 then ⟨5,  by decide⟩ -- 'Q'
  else if upper == 69 then ⟨6,  by decide⟩ -- 'E'
  else if upper == 71 then ⟨7,  by decide⟩ -- 'G'
  else if upper == 72 then ⟨8,  by decide⟩ -- 'H'
  else if upper == 73 then ⟨9,  by decide⟩ -- 'I'
  else if upper == 76 then ⟨10, by decide⟩ -- 'L'
  else if upper == 75 then ⟨11, by decide⟩ -- 'K'
  else if upper == 77 then ⟨12, by decide⟩ -- 'M'
  else if upper == 70 then ⟨13, by decide⟩ -- 'F'
  else if upper == 80 then ⟨14, by decide⟩ -- 'P'
  else if upper == 83 then ⟨15, by decide⟩ -- 'S'
  else if upper == 84 then ⟨16, by decide⟩ -- 'T'
  else if upper == 87 then ⟨17, by decide⟩ -- 'W'
  else if upper == 89 then ⟨18, by decide⟩ -- 'Y'
  else if upper == 86 then ⟨19, by decide⟩ -- 'V'
  else if upper == 66 then ⟨20, by decide⟩ -- 'B'
  else if upper == 90 then ⟨21, by decide⟩ -- 'Z'
  else if upper == 88 then ⟨22, by decide⟩ -- 'X'
  else ⟨23, by decide⟩                     -- '*' and unmapped bytes

def blosum62Rows : List (List Int32) := [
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
  [-4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4, -4,  1]
]

/-- 24x24 `Array (Array Int32)` table for O(1) unchecked `BLOSUM62` lookup. -/
def blosum62Table : Array (Array Int32) :=
  (blosum62Rows.map List.toArray).toArray

private theorem blosum62Rows_len : blosum62Rows.length = 24 := by decide

private theorem i32_small_abs {x : Int32}
    (h : (-11 ≤ x && x ≤ 11) = true) : x.toInt.natAbs ≤ 11 := by
  simp only [Bool.and_eq_true, decide_eq_true_eq, Int32.le_iff_toInt_le] at h
  have h1 : (-11 : Int32).toInt = -11 := rfl
  have h2 : (11 : Int32).toInt = 11 := rfl
  rw [h1] at h; rw [h2] at h
  omega

private theorem blosum62Rows_inner_len (r : Fin 24) :
    (blosum62Rows[r.val]'(by rw [blosum62Rows_len]; exact r.isLt)).length = 24 := by
  have hall : blosum62Rows.all (fun row => row.length == 24) = true := by decide
  have hmem := List.getElem_mem (by rw [blosum62Rows_len]; exact r.isLt : r.val < blosum62Rows.length)
  exact beq_iff_eq.mp (List.all_eq_true.mp hall _ hmem)

private theorem blosum62Rows_entry_bound (r c : Fin 24) :
    ((blosum62Rows[r.val]'(by rw [blosum62Rows_len]; exact r.isLt))[c.val]'(by
      rw [blosum62Rows_inner_len r]; exact c.isLt)).toInt.natAbs ≤ 11 := by
  have hall : blosum62Rows.all (fun row => row.all (fun x => -11 ≤ x && x ≤ 11)) = true := by
    decide
  have hmem_r := List.getElem_mem (by rw [blosum62Rows_len]; exact r.isLt : r.val < blosum62Rows.length)
  have hrow_all := List.all_eq_true.mp hall _ hmem_r
  have hmem_c := List.getElem_mem (by rw [blosum62Rows_inner_len r]; exact c.isLt :
    c.val < (blosum62Rows[r.val]'(by rw [blosum62Rows_len]; exact r.isLt)).length)
  exact i32_small_abs (List.all_eq_true.mp hrow_all _ hmem_c)

private theorem blosum62Table_size : blosum62Table.size = 24 := by
  simp [blosum62Table, blosum62Rows_len]

private theorem blosum62Table_row_size (r : Fin 24) :
    (blosum62Table[r.val]'(by rw [blosum62Table_size]; exact r.isLt)).size = 24 := by
  simp [blosum62Table, blosum62Rows_inner_len r]

@[inline]
def blosum62Sub32 (a b : UInt8) : Int32 :=
  let r := blosum62Index a
  let c := blosum62Index b
  let row := blosum62Table[r.val]'(by rw [blosum62Table_size]; exact r.isLt)
  row[c.val]'(by rw [blosum62Table_row_size r]; exact c.isLt)

/-- Certified built-in NCBI `BLOSUM62` substitution model (`maxAbs = 11`). -/
def blosum62SubModel : SubModel32 where
  sub32  := blosum62Sub32
  maxAbs := 11
  hBound := by
    intro a b
    unfold blosum62Sub32
    let r := blosum62Index a
    let c := blosum62Index b
    have heq : (blosum62Table[r.val]'(by rw [blosum62Table_size]; exact r.isLt))[c.val]'(by
        rw [blosum62Table_row_size r]; exact c.isLt) =
      (blosum62Rows[r.val]'(by rw [blosum62Rows_len]; exact r.isLt))[c.val]'(by
        rw [blosum62Rows_inner_len r]; exact c.isLt) := by
      simp [blosum62Table]
    rw [heq]
    exact blosum62Rows_entry_bound r c

/-! ### Custom 256x256 User Substitution Matrix (`mkCustomSubModel?`) -/

private def scanMaxAbsLoop (arr : @& Array Int32) (i acc : Nat) : Nat :=
  if h : i < arr.size then
    scanMaxAbsLoop arr (i + 1) (max acc (arr[i]'h).toInt.natAbs)
  else
    acc
termination_by arr.size - i

private theorem scanMaxAbsLoop_ge_acc (arr : Array Int32) (i acc : Nat) :
    acc ≤ scanMaxAbsLoop arr i acc := by
  unfold scanMaxAbsLoop
  split
  · rename_i h
    have h1 : acc ≤ max acc (arr[i]'h).toInt.natAbs := by omega
    have h2 := scanMaxAbsLoop_ge_acc arr (i + 1) (max acc (arr[i]'h).toInt.natAbs)
    omega
  · exact Nat.le_refl _
termination_by arr.size - i

private theorem scanMaxAbsLoop_ge_elem (arr : Array Int32) (i acc k : Nat)
    (hk1 : i ≤ k) (hk2 : k < arr.size) :
    (arr[k]'hk2).toInt.natAbs ≤ scanMaxAbsLoop arr i acc := by
  unfold scanMaxAbsLoop
  split
  · rename_i h
    by_cases hik : k = i
    · subst hik
      have h1 : (arr[k]'h).toInt.natAbs ≤ max acc (arr[k]'h).toInt.natAbs := by omega
      have h2 := scanMaxAbsLoop_ge_acc arr (k + 1) (max acc (arr[k]'h).toInt.natAbs)
      omega
    · exact scanMaxAbsLoop_ge_elem arr (i + 1) (max acc (arr[i]'h).toInt.natAbs) k (by omega) hk2
  · omega
termination_by arr.size - i

/-- Validate a flat 256x256 (`65536`-entry) `Int32` table and wrap it as a certified `SubModel32`
    with unchecked `a * 256 + b` indexing and tight runtime-computed `maxAbs`. -/
def mkCustomSubModel? (mat : Array Int32) : Option SubModel32 :=
  if hsize : mat.size = 65536 then
    let maxA := scanMaxAbsLoop mat 0 0
    some {
      sub32 := fun a b =>
        have ha : a.toNat < 256 := UInt8.toNat_lt a
        have hb : b.toNat < 256 := UInt8.toNat_lt b
        mat[a.toNat * 256 + b.toNat]'(by omega)
      maxAbs := maxA
      hBound := fun a b => by
        have ha : a.toNat < 256 := UInt8.toNat_lt a
        have hb : b.toNat < 256 := UInt8.toNat_lt b
        exact scanMaxAbsLoop_ge_elem mat 0 0 (a.toNat * 256 + b.toNat) (Nat.zero_le _) (by omega)
    }
  else
    none

end LeanAlign.ExecDP
