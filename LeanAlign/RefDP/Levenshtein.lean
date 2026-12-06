import LeanAlign.Spec

namespace LeanAlign.RefDP

open LeanAlign.Kernel
open LeanAlign.Spec

/-!
# Layer 2: Pure Functional Reference Dynamic Programming (`RefDP`)

Implements row-by-row Wagner-Fischer dynamic programming over pure `List` structures
without array index arithmetic or fixed-width integer overflow, and establishes the
**First Refinement Proof**: `IsOptimalEditDistance qs ts (refEditDistList qs ts)`.
-/

/-- Initial DP row `[0, 1, ..., m]` representing `d([], ts.take j) = j`. -/
def initRow (m : Nat) : List Nat :=
  List.range (m + 1)

/-- Structural inner scan producing `curRow[1..m]` from `prevRow = diag :: prevTail`. -/
def stepRowAux (qByte : UInt8) : List UInt8 → Nat → List Nat → Nat → List Nat
  | tByte :: tsRest, diag, up :: prevRest, left =>
    let sub := if qByte == tByte then 0 else 1
    let nextVal := min (diag + sub) (min (up + 1) (left + 1))
    nextVal :: stepRowAux qByte tsRest up prevRest nextVal
  | _, _, _, _ => []

/-- Advance DP row by one query byte `qByte` against target list `ts`. -/
def stepRow (qByte : UInt8) (ts : List UInt8) : List Nat → List Nat
  | [] => []
  | prev0 :: prevTail =>
    let cur0 := prev0 + 1
    cur0 :: stepRowAux qByte ts prev0 prevTail cur0

/-- Fold `stepRow` across all query bytes in `qs`. -/
def dpFinalRow (qs ts : List UInt8) : List Nat :=
  qs.foldl (fun row qByte => stepRow qByte ts row) (initRow ts.length)

/-- Reference pure-functional Levenshtein edit distance. -/
def refEditDistList (qs ts : List UInt8) : Nat :=
  (dpFinalRow qs ts).getLastD 0

/-! ## Structural & Cell Recurrence Lemmas -/

@[simp]
theorem initRow_length (m : Nat) : (initRow m).length = m + 1 := by
  simp [initRow]

@[simp]
theorem initRow_getElem (m j : Nat) (hj : j < m + 1) :
    (initRow m)[j]'(by simp [initRow]; exact hj) = j := by
  simp [initRow]

theorem stepRowAux_length (qByte : UInt8) (ts : List UInt8) (diag : Nat)
    (prevTail : List Nat) (left : Nat) (hlen : prevTail.length = ts.length) :
    (stepRowAux qByte ts diag prevTail left).length = ts.length := by
  induction ts generalizing diag prevTail left with
  | nil =>
    cases prevTail <;> simp [stepRowAux]
  | cons tByte tsRest ih =>
    cases prevTail with
    | nil => simp at hlen
    | cons up prevRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [stepRowAux, ih up prevRest _ hlen]

theorem stepRow_length (qByte : UInt8) (ts : List UInt8) (prevRow : List Nat)
    (hlen : prevRow.length = ts.length + 1) :
    (stepRow qByte ts prevRow).length = ts.length + 1 := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp [stepRow, stepRowAux_length qByte ts prev0 prevTail (prev0 + 1) hlen]

theorem stepRow_getElem_zero (qByte : UInt8) (ts : List UInt8) (prevRow : List Nat)
    (hlen : prevRow.length = ts.length + 1) :
    (stepRow qByte ts prevRow)[0]'(by rw [stepRow_length _ _ _ hlen]; omega) =
      prevRow[0]'(by omega) + 1 := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail => rfl

private theorem stepRowAux_recurrence (qByte : UInt8) (ts : List UInt8)
    (diag : Nat) (prevTail : List Nat) (left : Nat)
    (hlen : prevTail.length = ts.length)
    (k : Nat) (hk : k < ts.length) :
    let prev := diag :: prevTail
    let cur := left :: stepRowAux qByte ts diag prevTail left
    have hcur_len : cur.length = ts.length + 1 := by
      simp [cur, stepRowAux_length qByte ts diag prevTail left hlen]
    cur[k + 1]'(by omega) =
      min (prev[k]'(by simp [prev]; omega) + (if qByte == ts[k]'hk then 0 else 1))
          (min (prev[k + 1]'(by simp [prev]; omega) + 1)
               (cur[k]'(by omega) + 1)) := by
  induction ts generalizing diag prevTail left k with
  | nil => simp at hk
  | cons tByte tsRest ih =>
    cases prevTail with
    | nil => simp at hlen
    | cons up prevRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases k with
      | zero =>
        rfl
      | succ k' =>
        have hk' : k' < tsRest.length := by simp at hk; omega
        simpa [stepRowAux] using
          ih up prevRest
            (min (diag + if qByte == tByte then 0 else 1) (min (up + 1) (left + 1)))
            hlen k' hk'

theorem stepRow_getElem_succ (qByte : UInt8) (ts : List UInt8) (prevRow : List Nat)
    (hlen : prevRow.length = ts.length + 1)
    (j : Nat) (hj : j < ts.length) :
    let curRow := stepRow qByte ts prevRow
    have hcur : curRow.length = ts.length + 1 := stepRow_length qByte ts prevRow hlen
    curRow[j + 1]'(by omega) =
      min (prevRow[j]'(by omega) + (if qByte == ts[j]'hj then 0 else 1))
          (min (prevRow[j + 1]'(by omega) + 1)
               (curRow[j]'(by omega) + 1)) := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simpa [stepRow] using stepRowAux_recurrence qByte ts prev0 prevTail (prev0 + 1) hlen j hj

/-! ## First Refinement Proof: `RefDP` Satisfies `Spec.IsOptimalEditDistance` -/

/-- Row-level invariant asserting `row[j]` is the optimal edit distance between `qsPrefix` and `ts.take j`. -/
structure RowOptimal (qsPrefix ts : List UInt8) (row : List Nat) : Prop where
  hlen : row.length = ts.length + 1
  hopt : ∀ j (hj : j ≤ ts.length),
    IsOptimalEditDistance qsPrefix (ts.take j) (row[j]'(by omega))

theorem initRow_optimal (ts : List UInt8) : RowOptimal [] ts (initRow ts.length) := by
  refine ⟨initRow_length ts.length, ?_⟩
  intro j hj
  rw [initRow_getElem ts.length j (by omega)]
  have htake_len : (ts.take j).length = j := List.length_take_of_le hj
  simpa [htake_len] using IsOptimalEditDistance.empty_left (ts.take j)

private theorem take_succ_eq_snoc (ts : List UInt8) (j : Nat) (hj : j < ts.length) :
    ts.take (j + 1) = ts.take j ++ [ts[j]'hj] := by
  induction ts generalizing j with
  | nil => simp at hj
  | cons t tsRest ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      have hj' : j' < tsRest.length := by simp at hj; omega
      change t :: tsRest.take (j' + 1) = (t :: tsRest.take j') ++ [tsRest[j']'hj']
      rw [ih j' hj']
      rfl

theorem stepRow_optimal {qsPrefix ts : List UInt8} {prevRow : List Nat}
    (qByte : UInt8) (hprev : RowOptimal qsPrefix ts prevRow) :
    RowOptimal (qsPrefix ++ [qByte]) ts (stepRow qByte ts prevRow) := by
  rcases hprev with ⟨hlen, hopt⟩
  have hcur_len : (stepRow qByte ts prevRow).length = ts.length + 1 :=
    stepRow_length qByte ts prevRow hlen
  refine ⟨hcur_len, ?_⟩
  intro j hj
  induction j with
  | zero =>
    have h0_opt := hopt 0 (Nat.zero_le _)
    simp only [List.take_zero] at h0_opt
    have h0_eq : prevRow[0]'(by omega) = qsPrefix.length :=
      IsOptimalEditDistance.unique h0_opt (IsOptimalEditDistance.empty_right qsPrefix)
    rw [stepRow_getElem_zero qByte ts prevRow hlen, h0_eq]
    have happ_len : (qsPrefix ++ [qByte]).length = qsPrefix.length + 1 := by simp
    simpa [List.take_zero, happ_len] using IsOptimalEditDistance.empty_right (qsPrefix ++ [qByte])
  | succ k ih =>
    have hk_lt : k < ts.length := by omega
    have hDiag := hopt k (by omega)
    have hUp   := hopt (k + 1) hj
    rw [take_succ_eq_snoc ts k hk_lt] at hUp
    have hLeft := ih (by omega)
    have hSnoc := IsOptimalEditDistance.snoc_step (x := qByte) (y := ts[k]'hk_lt) hDiag hUp hLeft
    rw [take_succ_eq_snoc ts k hk_lt]
    rw [stepRow_getElem_succ qByte ts prevRow hlen k hk_lt]
    exact hSnoc

private theorem foldl_stepRow_optimal (qsRem qsPrefix ts : List UInt8) (row : List Nat)
    (hrow : RowOptimal qsPrefix ts row) :
    RowOptimal (qsPrefix ++ qsRem) ts (qsRem.foldl (fun r q => stepRow q ts r) row) := by
  induction qsRem generalizing qsPrefix row with
  | nil =>
    simpa using hrow
  | cons q rest ih =>
    have hnext := stepRow_optimal q hrow
    have hrec := ih (qsPrefix ++ [q]) (stepRow q ts row) hnext
    simpa [List.append_assoc] using hrec

theorem dpFinalRow_optimal (qs ts : List UInt8) :
    RowOptimal qs ts (dpFinalRow qs ts) := by
  unfold dpFinalRow
  simpa using foldl_stepRow_optimal qs [] ts (initRow ts.length) (initRow_optimal ts)

/-- Every entry in a `RowOptimal` row is bounded by `qsPrefix.length + ts.length`. -/
theorem rowOptimal_entry_bound {qsPrefix ts : List UInt8} {row : List Nat}
    (hrow : RowOptimal qsPrefix ts row) (j : Nat) (hj : j ≤ ts.length) :
    row[j]'(by have := hrow.hlen; omega) ≤ qsPrefix.length + ts.length := by
  have hopt := hrow.hopt j hj
  have hle := IsOptimalEditDistance.le_length_add hopt
  have htake : (ts.take j).length ≤ ts.length := List.length_take_le' j ts
  omega

private theorem getLastD_eq_last_getElem (l : List Nat) (m : Nat) (hlen : l.length = m + 1) :
    l.getLastD 0 = l[m]'(by omega) := by
  induction l generalizing m with
  | nil => simp at hlen
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hm : m = 0 := by simp at hlen; omega
      subst hm
      rfl
    | cons y ys =>
      cases m with
      | zero => simp at hlen
      | succ m' =>
        have hlen' : (y :: ys).length = m' + 1 := by
          simp only [List.length_cons] at hlen ⊢
          omega
        exact ih m' hlen'

/-- **First Refinement Theorem**: `refEditDistList qs ts` satisfies the declarative specification
    `IsOptimalEditDistance qs ts` for all byte sequences `qs` and `ts`. -/
theorem refEditDistList_isOptimal (qs ts : List UInt8) :
    IsOptimalEditDistance qs ts (refEditDistList qs ts) := by
  unfold refEditDistList
  have hfinal := dpFinalRow_optimal qs ts
  rw [getLastD_eq_last_getElem (dpFinalRow qs ts) ts.length hfinal.hlen]
  have hopt := hfinal.hopt ts.length (Nat.le_refl _)
  simpa [List.take_length] using hopt

end LeanAlign.RefDP
