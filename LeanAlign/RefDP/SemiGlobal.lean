import LeanAlign.Spec
import LeanAlign.RefDP.Levenshtein

namespace LeanAlign.RefDP

open LeanAlign.Kernel
open LeanAlign.Spec

/-!
# Layer 2 Extension: Column-Major Reference DP (`NW` / `SHW` / `HW`) & First Refinement Proofs

Models column-by-column unit-cost DP directly matching Myers bit-parallel column sweeps:
- `initCol n = [0, 1, ..., n]`
- `stepCol qs tByte prevCol cur0`:
  - `cur0 = prevCol[0] + 1` (`hin = +1`): global/prefix (`NW` / `SHW`) column step
  - `cur0 = 0` (`hin = 0`): infix (`HW`) column step

Establishes the **First Refinement Proofs** for `NW` (column view), `SHW` (`refPrefixDistList`),
and `HW` (`refInfixDistList`), plus adjacent vertical-delta bounds `|col[i+1] - col[i]| ≤ 1`
required by the Myers bit-parallel representation!
-/

/-- Initial column `col_0 = [0, 1, ..., n]` representing `d(qs.take i, []) = i`. -/
def initCol (n : Nat) : List Nat :=
  List.range (n + 1)

/-- Structural inner vertical scan producing `curCol[1..n]` from `prevCol = diag :: prevTail`
    and top cell `up_cur = cur0`. -/
def stepColAux (tByte : UInt8) : List UInt8 → Nat → List Nat → Nat → List Nat
  | qByte :: qsRest, diag, left :: prevRest, upCur =>
    let sub := if qByte == tByte then 0 else 1
    let nextVal := min (diag + sub) (min (upCur + 1) (left + 1))
    nextVal :: stepColAux tByte qsRest left prevRest nextVal
  | _, _, _, _ => []

/-- Advance a vertical DP column of height `qs.length + 1` by one target byte `tByte`
    with explicit top cell `cur0` (`prev0 + 1` for `NW`/`SHW`, `0` for `HW`). -/
def stepCol (qs : List UInt8) (tByte : UInt8) (cur0 : Nat) : List Nat → List Nat
  | [] => []
  | prev0 :: prevTail =>
    cur0 :: stepColAux tByte qs prev0 prevTail cur0

/-- Reference column `j` for `NW` / `SHW` (`cur0 = prev[0] + 1`). -/
def refNWColAt (qs ts : List UInt8) (j : Nat) : List Nat :=
  (ts.take j).foldl (fun col tb => stepCol qs tb (col.headD 0 + 1) col) (initCol qs.length)

/-- Reference column `j` for `HW` (`cur0 = 0`). -/
def refHWColAt (qs ts : List UInt8) (j : Nat) : List Nat :=
  (ts.take j).foldl (fun col tb => stepCol qs tb 0 col) (initCol qs.length)

/-- Scan columns `0 .. ts.length` and return minimum bottom-row value `(bestDist, firstBestEnd)`. -/
def foldMinEndAux (qs : List UInt8) (stepZero : Bool) :
    List UInt8 → Nat → List Nat → Nat → Nat → Nat × Nat
  | [], _, _, bestD, bestEnd => (bestD, bestEnd)
  | tb :: tsRest, j, col, bestD, bestEnd =>
    let cur0 := if stepZero then 0 else col.headD 0 + 1
    let nextCol := stepCol qs tb cur0 col
    let cand := nextCol.getLastD 0
    if cand < bestD then
      foldMinEndAux qs stepZero tsRest (j + 1) nextCol cand (j + 1)
    else
      foldMinEndAux qs stepZero tsRest (j + 1) nextCol bestD bestEnd

/-- Pure functional reference `SHW` (prefix semi-global) `(distance, firstBestEnd)`. -/
def refPrefixScan (qs ts : List UInt8) : Nat × Nat :=
  let col0 := initCol qs.length
  foldMinEndAux qs false ts 0 col0 (col0.getLastD 0) 0

def refPrefixDistList (qs ts : List UInt8) : Nat :=
  (refPrefixScan qs ts).1

/-- Pure functional reference `HW` (infix semi-global) `(distance, firstBestEnd)`. -/
def refInfixScan (qs ts : List UInt8) : Nat × Nat :=
  let col0 := initCol qs.length
  foldMinEndAux qs true ts 0 col0 (col0.getLastD 0) 0

def refInfixDistList (qs ts : List UInt8) : Nat :=
  (refInfixScan qs ts).1

/-! ## Structural & Recurrence Lemmas for `stepCol` -/

@[simp]
theorem initCol_length (n : Nat) : (initCol n).length = n + 1 := by
  simp [initCol]

@[simp]
theorem initCol_getElem (n i : Nat) (hi : i < n + 1) :
    (initCol n)[i]'(by simp [initCol]; exact hi) = i := by
  simp [initCol]

theorem stepColAux_length (tByte : UInt8) (qs : List UInt8) (diag : Nat)
    (prevTail : List Nat) (upCur : Nat) (hlen : prevTail.length = qs.length) :
    (stepColAux tByte qs diag prevTail upCur).length = qs.length := by
  induction qs generalizing diag prevTail upCur with
  | nil => cases prevTail <;> simp [stepColAux]
  | cons qByte qsRest ih =>
    cases prevTail with
    | nil => simp at hlen
    | cons left prevRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [stepColAux, ih left prevRest _ hlen]

theorem stepCol_length (qs : List UInt8) (tByte : UInt8) (cur0 : Nat) (prevCol : List Nat)
    (hlen : prevCol.length = qs.length + 1) :
    (stepCol qs tByte cur0 prevCol).length = qs.length + 1 := by
  cases prevCol with
  | nil => simp at hlen
  | cons prev0 prevTail =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp [stepCol, stepColAux_length tByte qs prev0 prevTail cur0 hlen]

theorem stepCol_getElem_zero (qs : List UInt8) (tByte : UInt8) (cur0 : Nat) (prevCol : List Nat)
    (hlen : prevCol.length = qs.length + 1) :
    (stepCol qs tByte cur0 prevCol)[0]'(by rw [stepCol_length _ _ _ _ hlen]; omega) = cur0 := by
  cases prevCol with
  | nil => simp at hlen
  | cons _ _ => rfl

private theorem stepColAux_recurrence (tByte : UInt8) (qs : List UInt8)
    (diag : Nat) (prevTail : List Nat) (upCur : Nat)
    (hlen : prevTail.length = qs.length)
    (i : Nat) (hi : i < qs.length) :
    let prev := diag :: prevTail
    let cur  := upCur :: stepColAux tByte qs diag prevTail upCur
    have hcur_len : cur.length = qs.length + 1 := by
      simp [cur, stepColAux_length tByte qs diag prevTail upCur hlen]
    cur[i + 1]'(by omega) =
      min (prev[i]'(by simp [prev]; omega) + (if qs[i]'hi == tByte then 0 else 1))
          (min (cur[i]'(by omega) + 1)
               (prev[i + 1]'(by simp [prev]; omega) + 1)) := by
  induction qs generalizing diag prevTail upCur i with
  | nil => simp at hi
  | cons qByte qsRest ih =>
    cases prevTail with
    | nil => simp at hlen
    | cons left prevRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases i with
      | zero => rfl
      | succ i' =>
        have hi' : i' < qsRest.length := by simp at hi; omega
        simpa [stepColAux] using
          ih left prevRest
            (min (diag + if qByte == tByte then 0 else 1) (min (upCur + 1) (left + 1)))
            hlen i' hi'

theorem stepCol_getElem_succ (qs : List UInt8) (tByte : UInt8) (cur0 : Nat) (prevCol : List Nat)
    (hlen : prevCol.length = qs.length + 1)
    (i : Nat) (hi : i < qs.length) :
    let curCol := stepCol qs tByte cur0 prevCol
    have _hcur : curCol.length = qs.length + 1 := stepCol_length qs tByte cur0 prevCol hlen
    curCol[i + 1]'(by omega) =
      min (prevCol[i]'(by omega) + (if qs[i]'hi == tByte then 0 else 1))
          (min (curCol[i]'(by omega) + 1)
               (prevCol[i + 1]'(by omega) + 1)) := by
  cases prevCol with
  | nil => simp at hlen
  | cons prev0 prevTail =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simpa [stepCol] using stepColAux_recurrence tByte qs prev0 prevTail cur0 hlen i hi

private theorem list_take_succ_snoc {α : Type} (xs : List α) (k : Nat) (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
  induction xs generalizing k with
  | nil => simp at hk
  | cons x rest ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      have hk' : k' < rest.length := by simp at hk; omega
      change x :: rest.take (k' + 1) = (x :: rest.take k') ++ [rest[k']'hk']
      rw [ih k' hk']; rfl

private theorem getLastD_eq_idx_nat (l : List Nat) (n : Nat) (hlen : l.length = n + 1) :
    l.getLastD 0 = l[n]'(by omega) := by
  induction l generalizing n with
  | nil => simp at hlen
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hn : n = 0 := by simp at hlen; omega
      subst hn; rfl
    | cons y ys =>
      cases n with
      | zero => simp at hlen
      | succ n' => exact ih n' (by simp only [List.length_cons] at hlen ⊢; omega)

/-! ## Column Invariants & First Refinement Proofs (`NW` / `SHW` / `HW`) -/

/-- Column invariant for `NW` and `SHW`: `col[i]` is optimal edit distance `d(qs.take i, tsPref)`. -/
structure NWColOptimal (qs tsPref : List UInt8) (col : List Nat) : Prop where
  hlen : col.length = qs.length + 1
  hopt : ∀ i (_hi : i ≤ qs.length),
    IsOptimalEditDistance (qs.take i) tsPref (col[i]'(by omega))

/-- Column invariant for `HW`: `col[i]` is optimal suffix edit distance `IsOptimalSuffixEdit (qs.take i) tsPref`. -/
structure HWColOptimal (qs tsPref : List UInt8) (col : List Nat) : Prop where
  hlen : col.length = qs.length + 1
  hopt : ∀ i (_hi : i ≤ qs.length),
    IsOptimalSuffixEdit (qs.take i) tsPref (col[i]'(by omega))

theorem initCol_nw_optimal (qs : List UInt8) : NWColOptimal qs [] (initCol qs.length) := by
  refine ⟨initCol_length qs.length, ?_⟩
  intro i hi
  rw [initCol_getElem qs.length i (by omega)]
  have htl : (qs.take i).length = i := List.length_take_of_le hi
  simpa [htl] using IsOptimalEditDistance.empty_right (qs.take i)

theorem initCol_hw_optimal (qs : List UInt8) : HWColOptimal qs [] (initCol qs.length) := by
  refine ⟨initCol_length qs.length, ?_⟩
  intro i hi
  rw [initCol_getElem qs.length i (by omega)]
  have htl : (qs.take i).length = i := List.length_take_of_le hi
  simpa [htl] using IsOptimalSuffixEdit.empty_target (qs.take i)

theorem stepCol_nw_optimal {qs tsPref : List UInt8} {prevCol : List Nat}
    (tByte : UInt8) (hprev : NWColOptimal qs tsPref prevCol) :
    NWColOptimal qs (tsPref ++ [tByte]) (stepCol qs tByte (prevCol.headD 0 + 1) prevCol) := by
  rcases hprev with ⟨hlen, hopt⟩
  have hcur_len := stepCol_length qs tByte (prevCol.headD 0 + 1) prevCol hlen
  refine ⟨hcur_len, ?_⟩
  intro i hi
  induction i with
  | zero =>
    have hhead : prevCol.headD 0 = prevCol[0]'(by omega) := by
      cases prevCol with
      | nil => simp at hlen
      | cons x _ => rfl
    have h0 := hopt 0 (Nat.zero_le _)
    simp only [List.take_zero] at h0
    have h0_eq : prevCol[0]'(by omega) = tsPref.length :=
      IsOptimalEditDistance.unique h0 (IsOptimalEditDistance.empty_left tsPref)
    rw [stepCol_getElem_zero qs tByte _ prevCol hlen, hhead, h0_eq]
    have happ_l : (tsPref ++ [tByte]).length = tsPref.length + 1 := by simp
    simpa [List.take_zero, happ_l] using IsOptimalEditDistance.empty_left (tsPref ++ [tByte])
  | succ k ih =>
    have hk_lt : k < qs.length := by omega
    have hDiag := hopt k (by omega)
    have hLeft := hopt (k + 1) hi
    rw [list_take_succ_snoc qs k hk_lt] at hLeft
    have hUp := ih (by omega)
    have hSnoc := IsOptimalEditDistance.snoc_step (x := qs[k]'hk_lt) (y := tByte) hDiag hUp hLeft
    rw [list_take_succ_snoc qs k hk_lt, stepCol_getElem_succ qs tByte _ prevCol hlen k hk_lt]
    exact hSnoc

theorem stepCol_hw_optimal {qs tsPref : List UInt8} {prevCol : List Nat}
    (tByte : UInt8) (hprev : HWColOptimal qs tsPref prevCol) :
    HWColOptimal qs (tsPref ++ [tByte]) (stepCol qs tByte 0 prevCol) := by
  rcases hprev with ⟨hlen, hopt⟩
  have hcur_len := stepCol_length qs tByte 0 prevCol hlen
  refine ⟨hcur_len, ?_⟩
  intro i hi
  induction i with
  | zero =>
    rw [stepCol_getElem_zero qs tByte 0 prevCol hlen]
    simpa [List.take_zero] using IsOptimalSuffixEdit.empty_query (tsPref ++ [tByte])
  | succ k ih =>
    have hk_lt : k < qs.length := by omega
    have hDiag := hopt k (by omega)
    have hLeft := hopt (k + 1) hi
    rw [list_take_succ_snoc qs k hk_lt] at hLeft
    have hUp := ih (by omega)
    have hSnoc := IsOptimalSuffixEdit.snoc_step (x := qs[k]'hk_lt) (y := tByte) hDiag hUp hLeft
    rw [list_take_succ_snoc qs k hk_lt, stepCol_getElem_succ qs tByte 0 prevCol hlen k hk_lt]
    exact hSnoc

theorem refNWColAt_optimal (qs ts : List UInt8) (j : Nat) :
    NWColOptimal qs (ts.take j) (refNWColAt qs ts j) := by
  unfold refNWColAt
  have hloop : ∀ (rem pref : List UInt8) (col : List Nat),
      NWColOptimal qs pref col →
      NWColOptimal qs (pref ++ rem)
        (rem.foldl (fun c tb => stepCol qs tb (c.headD 0 + 1) c) col) := by
    intro rem
    induction rem with
    | nil => intro pref col hc; simpa using hc
    | cons tb rest ih =>
      intro pref col hc
      simpa [List.append_assoc] using ih (pref ++ [tb]) _ (stepCol_nw_optimal tb hc)
  simpa using hloop (ts.take j) [] (initCol qs.length) (initCol_nw_optimal qs)

theorem refHWColAt_optimal (qs ts : List UInt8) (j : Nat) :
    HWColOptimal qs (ts.take j) (refHWColAt qs ts j) := by
  unfold refHWColAt
  have hloop : ∀ (rem pref : List UInt8) (col : List Nat),
      HWColOptimal qs pref col →
      HWColOptimal qs (pref ++ rem)
        (rem.foldl (fun c tb => stepCol qs tb 0 c) col) := by
    intro rem
    induction rem with
    | nil => intro pref col hc; simpa using hc
    | cons tb rest ih =>
      intro pref col hc
      simpa [List.append_assoc] using ih (pref ++ [tb]) _ (stepCol_hw_optimal tb hc)
  simpa using hloop (ts.take j) [] (initCol qs.length) (initCol_hw_optimal qs)

theorem refNWColAt_zero (qs ts : List UInt8) :
    refNWColAt qs ts 0 = initCol qs.length := rfl

theorem refHWColAt_zero (qs ts : List UInt8) :
    refHWColAt qs ts 0 = initCol qs.length := rfl

theorem refNWColAt_succ (qs ts : List UInt8) (j : Nat) (hj : j < ts.length) :
    refNWColAt qs ts (j + 1) =
      stepCol qs (ts[j]'hj) ((refNWColAt qs ts j).headD 0 + 1) (refNWColAt qs ts j) := by
  unfold refNWColAt
  rw [list_take_succ_snoc ts j hj, List.foldl_append]
  rfl

theorem refHWColAt_succ (qs ts : List UInt8) (j : Nat) (hj : j < ts.length) :
    refHWColAt qs ts (j + 1) =
      stepCol qs (ts[j]'hj) 0 (refHWColAt qs ts j) := by
  unfold refHWColAt
  rw [list_take_succ_snoc ts j hj, List.foldl_append]
  rfl

/-- Adjacent vertical delta bound `|col[i+1] - col[i]| ≤ 1` for every `NW`/`SHW` column! -/
theorem nwCol_vertical_delta_bound {qs tsPref : List UInt8} {col : List Nat}
    (hcol : NWColOptimal qs tsPref col) (i : Nat) (hi : i < qs.length) :
    let v0 := col[i]'(by have := hcol.hlen; omega)
    let v1 := col[i + 1]'(by have := hcol.hlen; omega)
    v1 ≤ v0 + 1 ∧ v0 ≤ v1 + 1 := by
  intro v0 v1
  have h0 := hcol.hopt i (by omega)
  have h1 := hcol.hopt (i + 1) (by omega)
  rw [list_take_succ_snoc qs i hi] at h1
  have hsingle_ins : IsOptimalEditDistance (qs.take i) (qs.take i ++ [qs[i]'hi]) 1 := by
    have hv : ValidGlobalTrace (qs.take i ++ []) (qs.take i ++ [qs[i]'hi])
        (List.replicate (qs.take i).length .eq ++ [.del]) :=
      (ValidGlobalTrace.refl (qs.take i)).append (.del .nil)
    simp only [List.append_nil] at hv
    refine ⟨⟨_, hv, by simp [traceEditCost_append, traceEditCost, EditOp.editCost]⟩, ?_⟩
    intro tr hv'
    by_cases hc0 : traceEditCost tr = 0
    · have heq := hv'.zero_cost_eq hc0
      have hlen := congrArg List.length heq
      simp only [List.length_append, List.length_singleton] at hlen
      omega
    · omega
  have ht1 := IsOptimalEditDistance.triangle hsingle_ins.symm h0 h1
  have ht2 := IsOptimalEditDistance.triangle hsingle_ins h1 h0
  omega

/-- Adjacent vertical delta bound `|col[i+1] - col[i]| ≤ 1` for every `HW` column! -/
theorem hwCol_vertical_delta_bound {qs tsPref : List UInt8} {col : List Nat}
    (hcol : HWColOptimal qs tsPref col) (i : Nat) (hi : i < qs.length) :
    let v0 := col[i]'(by have := hcol.hlen; omega)
    let v1 := col[i + 1]'(by have := hcol.hlen; omega)
    v1 ≤ v0 + 1 ∧ v0 ≤ v1 + 1 := by
  intro v0 v1
  rcases hcol.hopt i (by omega) with ⟨⟨s0, tr0, hs0, hv0, hc0⟩, hmin0⟩
  have h1_full := hcol.hopt (i + 1) (by omega)
  rw [list_take_succ_snoc qs i hi] at h1_full
  rcases h1_full with ⟨⟨s1, tr1, hs1, hv1, hc1⟩, hmin1⟩
  refine ⟨?_, ?_⟩
  · -- Extending `tr0` by `.ins` yields a valid suffix alignment for `qs.take i ++ [qs[i]]` of cost `v0 + 1`
    have hv_ins : ValidGlobalTrace (qs.take i ++ [qs[i]'hi]) ((tsPref.drop s0) ++ []) (tr0 ++ [.ins]) :=
      hv0.append (.ins .nil)
    simp only [List.append_nil] at hv_ins
    have hle := hmin1 s0 (tr0 ++ [.ins]) hs0 hv_ins
    simp [traceEditCost_append, traceEditCost, EditOp.editCost, hc0] at hle
    omega
  · -- Dropping the last byte of `qs.take i ++ [qs[i]]` via `.del` composition gives cost `≤ v1 + 1`
    have hv_del : ValidGlobalTrace (qs.take i ++ []) (qs.take i ++ [qs[i]'hi])
        (List.replicate (qs.take i).length .eq ++ [.del]) :=
      (ValidGlobalTrace.refl (qs.take i)).append (.del .nil)
    simp only [List.append_nil] at hv_del
    rcases ValidGlobalTrace.compose hv_del hv1 with ⟨trComp, hvComp, hcComp⟩
    have hle := hmin0 s1 trComp hs1 hvComp
    simp [traceEditCost_append, traceEditCost, EditOp.editCost, hc1] at hcComp
    omega

/-- **First Refinement Theorem (`SHW` Prefix Semi-Global)**:
    `refPrefixScan qs ts` returns `(d, bestEnd)` where `d` satisfies `IsOptimalPrefixDistance qs ts d`
    and `bestEnd` is the first index `0 ≤ bestEnd ≤ ts.length` attaining `d`. -/
theorem refPrefixScan_isOptimal (qs ts : List UInt8) :
    let (d, bestEnd) := refPrefixScan qs ts
    IsOptimalPrefixEnd qs ts d bestEnd ∧
    (∀ k, k < bestEnd → ∀ (_hk : k ≤ ts.length) (tr : Trace),
      ValidGlobalTrace qs (ts.take k) tr → d < traceEditCost tr) := by
  have hloop : ∀ (rem : List UInt8) (j : Nat) (hj_le : j ≤ ts.length) (hj : ts.drop j = rem)
      (col : List Nat) (hcol : col = refNWColAt qs ts j)
      (bestD bestEnd : Nat)
      (hend_le : bestEnd ≤ j)
      (hbest_eq : ((refNWColAt qs ts bestEnd)[qs.length]'(by
        rw [(refNWColAt_optimal qs ts bestEnd).hlen]; omega)) = bestD)
      (hle_prev : ∀ k (_hk : k ≤ j),
        bestD ≤ (refNWColAt qs ts k)[qs.length]'(by
          rw [(refNWColAt_optimal qs ts k).hlen]; omega))
      (hlt_before : ∀ k (_hk : k < bestEnd),
        bestD < (refNWColAt qs ts k)[qs.length]'(by
          rw [(refNWColAt_optimal qs ts k).hlen]; omega)),
      let (dF, eF) := foldMinEndAux qs false rem j col bestD bestEnd
      eF ≤ ts.length ∧
      ((refNWColAt qs ts eF)[qs.length]'(by rw [(refNWColAt_optimal qs ts eF).hlen]; omega)) = dF ∧
      (∀ k (_hk : k ≤ ts.length),
        dF ≤ (refNWColAt qs ts k)[qs.length]'(by rw [(refNWColAt_optimal qs ts k).hlen]; omega)) ∧
      (∀ k (_hk : k < eF),
        dF < (refNWColAt qs ts k)[qs.length]'(by rw [(refNWColAt_optimal qs ts k).hlen]; omega)) := by
    intro rem
    induction rem with
    | nil =>
      intro j hj_le hj col _ bestD bestEnd hend_le hbest_eq hle_prev hlt_before
      have hj_ge : ts.length ≤ j := List.drop_eq_nil_iff.mp hj
      have hjeq : j = ts.length := by omega
      subst j
      exact ⟨hend_le, hbest_eq, hle_prev, hlt_before⟩
    | cons tb rest ih =>
      intro j _hj_le hj col hcol bestD bestEnd hend_le hbest_eq hle_prev hlt_before
      have hj_lt : j < ts.length := by
        by_cases h : j < ts.length
        · exact h
        · rw [List.drop_eq_nil_of_le (by omega)] at hj; cases hj
      have hhd : tb :: rest = ts[j]'hj_lt :: ts.drop (j + 1) := by
        rw [← hj]; exact List.drop_eq_getElem_cons hj_lt
      have htb_eq : tb = ts[j]'hj_lt := (List.cons.inj hhd).1
      have hrest : ts.drop (j + 1) = rest := (List.cons.inj hhd).2.symm
      unfold foldMinEndAux
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hnext_col : stepCol qs tb (col.headD 0 + 1) col = refNWColAt qs ts (j + 1) := by
        rw [hcol, htb_eq, ← refNWColAt_succ qs ts j hj_lt]
      have hcand_eq : (stepCol qs tb (col.headD 0 + 1) col).getLastD 0 =
          (refNWColAt qs ts (j + 1))[qs.length]'(by
            rw [(refNWColAt_optimal qs ts (j + 1)).hlen]; omega) := by
        rw [hnext_col]
        exact getLastD_eq_idx_nat _ qs.length (refNWColAt_optimal qs ts (j + 1)).hlen
      by_cases hlt : (stepCol qs tb (col.headD 0 + 1) col).getLastD 0 < bestD
      · simp only [hlt, ↓reduceIte]
        exact ih (j + 1) (by omega) hrest _ hnext_col _ (j + 1) (Nat.le_refl _) hcand_eq.symm
          (fun k hk => by
            by_cases hkj : k = j + 1
            · subst k; exact Nat.le_of_eq hcand_eq
            · have hprev := hle_prev k (by omega)
              omega)
          (fun k hk => by
            have hprev := hle_prev k (by omega)
            omega)
      · simp only [hlt, ↓reduceIte]
        exact ih (j + 1) (by omega) hrest _ hnext_col bestD bestEnd (by omega) hbest_eq
          (fun k hk => by
            by_cases hkj : k = j + 1
            · subst k; rw [hcand_eq] at hlt; omega
            · exact hle_prev k (by omega))
          hlt_before
  unfold refPrefixScan
  have h0_last : (initCol qs.length).getLastD 0 =
      (refNWColAt qs ts 0)[qs.length]'(by rw [(refNWColAt_optimal qs ts 0).hlen]; omega) :=
    getLastD_eq_idx_nat (initCol qs.length) qs.length (initCol_length qs.length)
  have hmain := hloop ts 0 (Nat.zero_le _) (by simp) (initCol qs.length) rfl
    ((initCol qs.length).getLastD 0) 0 (Nat.le_refl 0) h0_last.symm
    (fun k hk => by cases k with | zero => exact Nat.le_of_eq h0_last | succ _ => omega)
    (fun _ hk => by omega)
  rcases hRes : foldMinEndAux qs false ts 0 (initCol qs.length) ((initCol qs.length).getLastD 0) 0 with
    ⟨dF, eF⟩
  rw [hRes] at hmain
  rcases hmain with ⟨heF_le, hdF_eq, hle_all, hlt_before⟩
  have htakeQ : qs.take qs.length = qs := List.take_length
  have hopt_eF : IsOptimalEditDistance qs (ts.take eF) dF := by
    have h := (refNWColAt_optimal qs ts eF).hopt qs.length (Nat.le_refl _)
    rw [htakeQ, hdF_eq] at h
    exact h
  have hPre : IsOptimalPrefixDistance qs ts dF := by
    rcases hopt_eF with ⟨⟨tr, hv, rfl⟩, _⟩
    refine ⟨⟨eF, tr, ⟨heF_le, hv⟩, rfl⟩, ?_⟩
    intro tEnd' tr' hv'
    have hopt_k := (refNWColAt_optimal qs ts tEnd').hopt qs.length (Nat.le_refl _)
    rw [htakeQ] at hopt_k
    have h1 := hle_all tEnd' hv'.htBound
    have h2 := hopt_k.2 tr' hv'.hGlobal
    omega
  refine ⟨⟨hPre, heF_le, hopt_eF⟩, ?_⟩
  intro k hk_lt hk_le tr hv
  have hopt_k := (refNWColAt_optimal qs ts k).hopt qs.length (Nat.le_refl _)
  rw [htakeQ] at hopt_k
  have h1 := hlt_before k hk_lt
  have h2 := hopt_k.2 tr hv
  omega

theorem refPrefixDistList_isOptimal (qs ts : List UInt8) :
    IsOptimalPrefixDistance qs ts (refPrefixDistList qs ts) :=
  (refPrefixScan_isOptimal qs ts).1.1

/-- **First Refinement Theorem (`HW` Infix Semi-Global)**:
    `refInfixScan qs ts` returns `(d, bestEnd)` where `d` satisfies `IsOptimalInfixDistance qs ts d`
    and `bestEnd` is the first index `0 ≤ bestEnd ≤ ts.length` attaining `d`. -/
theorem refInfixScan_isOptimal (qs ts : List UInt8) :
    let (d, bestEnd) := refInfixScan qs ts
    IsOptimalInfixEnd qs ts d bestEnd ∧
    (∀ k, k < bestEnd → ∀ (_hk : k ≤ ts.length) (s : Nat) (_hs : s ≤ k) (tr : Trace),
      ValidGlobalTrace qs (subslice ts s k) tr → d < traceEditCost tr) := by
  have hloop : ∀ (rem : List UInt8) (j : Nat) (hj_le : j ≤ ts.length) (hj : ts.drop j = rem)
      (col : List Nat) (hcol : col = refHWColAt qs ts j)
      (bestD bestEnd : Nat)
      (hend_le : bestEnd ≤ j)
      (hbest_eq : ((refHWColAt qs ts bestEnd)[qs.length]'(by
        rw [(refHWColAt_optimal qs ts bestEnd).hlen]; omega)) = bestD)
      (hle_prev : ∀ k (_hk : k ≤ j),
        bestD ≤ (refHWColAt qs ts k)[qs.length]'(by
          rw [(refHWColAt_optimal qs ts k).hlen]; omega))
      (hlt_before : ∀ k (_hk : k < bestEnd),
        bestD < (refHWColAt qs ts k)[qs.length]'(by
          rw [(refHWColAt_optimal qs ts k).hlen]; omega)),
      let (dF, eF) := foldMinEndAux qs true rem j col bestD bestEnd
      eF ≤ ts.length ∧
      ((refHWColAt qs ts eF)[qs.length]'(by rw [(refHWColAt_optimal qs ts eF).hlen]; omega)) = dF ∧
      (∀ k (_hk : k ≤ ts.length),
        dF ≤ (refHWColAt qs ts k)[qs.length]'(by rw [(refHWColAt_optimal qs ts k).hlen]; omega)) ∧
      (∀ k (_hk : k < eF),
        dF < (refHWColAt qs ts k)[qs.length]'(by rw [(refHWColAt_optimal qs ts k).hlen]; omega)) := by
    intro rem
    induction rem with
    | nil =>
      intro j hj_le hj col _ bestD bestEnd hend_le hbest_eq hle_prev hlt_before
      have hj_ge : ts.length ≤ j := List.drop_eq_nil_iff.mp hj
      have hjeq : j = ts.length := by omega
      subst j
      exact ⟨hend_le, hbest_eq, hle_prev, hlt_before⟩
    | cons tb rest ih =>
      intro j _hj_le hj col hcol bestD bestEnd hend_le hbest_eq hle_prev hlt_before
      have hj_lt : j < ts.length := by
        by_cases h : j < ts.length
        · exact h
        · rw [List.drop_eq_nil_of_le (by omega)] at hj; cases hj
      have hhd : tb :: rest = ts[j]'hj_lt :: ts.drop (j + 1) := by
        rw [← hj]; exact List.drop_eq_getElem_cons hj_lt
      have htb_eq : tb = ts[j]'hj_lt := (List.cons.inj hhd).1
      have hrest : ts.drop (j + 1) = rest := (List.cons.inj hhd).2.symm
      unfold foldMinEndAux
      simp only [↓reduceIte]
      have hnext_col : stepCol qs tb 0 col = refHWColAt qs ts (j + 1) := by
        rw [hcol, htb_eq, ← refHWColAt_succ qs ts j hj_lt]
      have hcand_eq : (stepCol qs tb 0 col).getLastD 0 =
          (refHWColAt qs ts (j + 1))[qs.length]'(by
            rw [(refHWColAt_optimal qs ts (j + 1)).hlen]; omega) := by
        rw [hnext_col]
        exact getLastD_eq_idx_nat _ qs.length (refHWColAt_optimal qs ts (j + 1)).hlen
      by_cases hlt : (stepCol qs tb 0 col).getLastD 0 < bestD
      · simp only [hlt, ↓reduceIte]
        exact ih (j + 1) (by omega) hrest _ hnext_col _ (j + 1) (Nat.le_refl _) hcand_eq.symm
          (fun k hk => by
            by_cases hkj : k = j + 1
            · subst k; exact Nat.le_of_eq hcand_eq
            · have hprev := hle_prev k (by omega)
              omega)
          (fun k hk => by
            have hprev := hle_prev k (by omega)
            omega)
      · simp only [hlt, ↓reduceIte]
        exact ih (j + 1) (by omega) hrest _ hnext_col bestD bestEnd (by omega) hbest_eq
          (fun k hk => by
            by_cases hkj : k = j + 1
            · subst k; rw [hcand_eq] at hlt; omega
            · exact hle_prev k (by omega))
          hlt_before
  unfold refInfixScan
  have h0_last : (initCol qs.length).getLastD 0 =
      (refHWColAt qs ts 0)[qs.length]'(by rw [(refHWColAt_optimal qs ts 0).hlen]; omega) :=
    getLastD_eq_idx_nat (initCol qs.length) qs.length (initCol_length qs.length)
  have hmain := hloop ts 0 (Nat.zero_le _) (by simp) (initCol qs.length) rfl
    ((initCol qs.length).getLastD 0) 0 (Nat.le_refl 0) h0_last.symm
    (fun k hk => by cases k with | zero => exact Nat.le_of_eq h0_last | succ _ => omega)
    (fun _ hk => by omega)
  rcases hRes : foldMinEndAux qs true ts 0 (initCol qs.length) ((initCol qs.length).getLastD 0) 0 with
    ⟨dF, eF⟩
  rw [hRes] at hmain
  rcases hmain with ⟨heF_le, hdF_eq, hle_all, hlt_before⟩
  have htakeQ : qs.take qs.length = qs := List.take_length
  have hopt_eF : IsOptimalSuffixEdit qs (ts.take eF) dF := by
    have h := (refHWColAt_optimal qs ts eF).hopt qs.length (Nat.le_refl _)
    rw [htakeQ, hdF_eq] at h
    exact h
  have hInf : IsOptimalInfixDistance qs ts dF := by
    rcases hopt_eF with ⟨⟨s, tr, hs_le, hv, rfl⟩, _⟩
    have hlen_take : (ts.take eF).length = eF := List.length_take_of_le heF_le
    rw [hlen_take] at hs_le
    refine ⟨⟨s, eF, tr, ⟨hs_le, heF_le, by rw [subslice_eq_take_drop ts s eF hs_le]; exact hv⟩, rfl⟩, ?_⟩
    intro tStart' tEnd' tr' hv'
    have hopt_k := (refHWColAt_optimal qs ts tEnd').hopt qs.length (Nat.le_refl _)
    rw [htakeQ] at hopt_k
    have h1 := hle_all tEnd' hv'.htBound
    have hg := hv'.hGlobal
    rw [subslice_eq_take_drop ts tStart' tEnd' hv'.htOrder] at hg
    have htl' : (ts.take tEnd').length = tEnd' := List.length_take_of_le hv'.htBound
    have h2 := hopt_k.2 tStart' tr' (by rw [htl']; exact hv'.htOrder) hg
    omega
  refine ⟨⟨hInf, heF_le, hopt_eF⟩, ?_⟩
  intro k hk_lt hk_le s hs tr hv
  have hopt_k := (refHWColAt_optimal qs ts k).hopt qs.length (Nat.le_refl _)
  rw [htakeQ] at hopt_k
  have h1 := hlt_before k hk_lt
  rw [subslice_eq_take_drop ts s k hs] at hv
  have htl' : (ts.take k).length = k := List.length_take_of_le hk_le
  have h2 := hopt_k.2 s tr (by rw [htl']; exact hs) hv
  omega

theorem refInfixDistList_isOptimal (qs ts : List UInt8) :
    IsOptimalInfixDistance qs ts (refInfixDistList qs ts) :=
  (refInfixScan_isOptimal qs ts).1.1

/-- Equivalence of column-major `refNWColAt` and row-major `refEditDistList` for global `NW`. -/
theorem refNWColAt_last_eq_refEditDist (qs ts : List UInt8) :
    ((refNWColAt qs ts ts.length)[qs.length]'(by
      rw [(refNWColAt_optimal qs ts ts.length).hlen]; omega)) =
    refEditDistList qs ts := by
  have hcol := (refNWColAt_optimal qs ts ts.length).hopt qs.length (Nat.le_refl _)
  simp only [List.take_length] at hcol
  exact IsOptimalEditDistance.unique hcol (refEditDistList_isOptimal qs ts)

end LeanAlign.RefDP
