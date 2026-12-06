import LeanAlign.ExecDP.Levenshtein

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP

/-!
# Layer 3: Verified CIGAR Traceback (`ExecDP` — Path Reconstruction)

Constructs the `(q.size + 1) × (t.size + 1)` `UInt32` DP table using `stepDPVec`,
reconstructs a canonical `Trace` in O(n + m) time via tail-recursive `tracebackLoop`
with compile-time bounds proofs, and proves directly:
1. `ValidGlobalTrace (bytesToList q) (bytesToList t) tr`
2. `traceEditCost tr = (execLevenshteinDist q t hBound).toNat`
3. Global optimality over all `ValidGlobalTrace` paths (by Layer 1 minimality).
-/

abbrev DPTable (n m : Nat) := { tab : Array (DPVec m) // tab.size = n + 1 }

/-- Populate rows `1 .. q.size` of the DP table from `initDPVec t.size`. -/
def buildTableLoop (q t : @& ByteArray) (i : Nat) (cur : DPVec t.size)
    (acc : Array (DPVec t.size)) : Array (DPVec t.size) :=
  if hi : i < q.size then
    let nextDP := stepDPVec (q[i]'hi) t cur
    buildTableLoop q t (i + 1) nextDP (acc.push nextDP)
  else
    acc
termination_by q.size - i

private theorem buildTableLoop_size (q t : ByteArray) (i : Nat) (hi : i ≤ q.size)
    (cur : DPVec t.size) (acc : Array (DPVec t.size)) (hacc : acc.size = i + 1) :
    (buildTableLoop q t i cur acc).size = q.size + 1 := by
  unfold buildTableLoop
  split
  · rename_i hi_lt
    exact buildTableLoop_size q t (i + 1) (by omega)
      (stepDPVec (q[i]'hi_lt) t cur) (acc.push _) (by simp [hacc])
  · omega
termination_by q.size - i

/-- Build the full `(q.size + 1) × (t.size + 1)` `UInt32` DP matrix. -/
def buildDPTable (q t : @& ByteArray) : DPTable q.size t.size :=
  let row0 := initDPVec t.size
  ⟨buildTableLoop q t 0 row0 #[row0],
   buildTableLoop_size q t 0 (Nat.zero_le _) row0 #[row0] rfl⟩

/-- Tail-recursive O(n + m) traceback from `(i, j)` to `(0, 0)` with compile-time bounds proofs. -/
def tracebackLoop (q t : @& ByteArray)
    (tab : @& DPTable q.size t.size)
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size)
    (acc : Trace) : Trace :=
  match i, j with
  | 0, 0 => acc
  | 0, j' + 1 =>
    tracebackLoop q t tab 0 hi j' (by omega) (.del :: acc)
  | i' + 1, 0 =>
    tracebackLoop q t tab i' (by omega) 0 hj (.ins :: acc)
  | i' + 1, j' + 1 =>
    let qByte := q[i']'(by omega)
    let tByte := t[j']'(by omega)
    let rowCur  := tab.val[i' + 1]'(by have := tab.property; omega)
    let rowPrev := tab.val[i']'(by have := tab.property; omega)
    let cur  := rowCur.val[j' + 1]'(by have := rowCur.property; omega)
    let diag := rowPrev.val[j']'(by have := rowPrev.property; omega)
    let up   := rowPrev.val[j' + 1]'(by have := rowPrev.property; omega)
    let sub : UInt32 := if qByte == tByte then 0 else 1
    if cur == diag + sub then
      let op := if qByte == tByte then EditOp.eq else EditOp.diff
      tracebackLoop q t tab i' (by omega) j' (by omega) (op :: acc)
    else if cur == up + 1 then
      tracebackLoop q t tab i' (by omega) (j' + 1) hj (.ins :: acc)
    else
      tracebackLoop q t tab (i' + 1) hi j' (by omega) (.del :: acc)
termination_by i + j

/-- Compute optimal edit distance and verified atomic `Trace` simultaneously. -/
def execLevenshteinTrace (q t : @& ByteArray)
    (_hBound : q.size + t.size < UInt32.size) : UInt32 × Trace :=
  let tab := buildDPTable q t
  let lastRow := tab.val[q.size]'(by have := tab.property; omega)
  let dist := lastRow.val[t.size]'(by have := lastRow.property; omega)
  let tr := tracebackLoop q t tab q.size (Nat.le_refl _) t.size (Nat.le_refl _) []
  (dist, tr)

/-- Compute optimal edit distance and RLE-compressed Extended (`false`) or Classic `'M'` (`true`) CIGAR. -/
def execLevenshteinAlign (q t : @& ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (classicCigar : Bool := false) : UInt32 × String :=
  let (dist, tr) := execLevenshteinTrace q t hBound
  (dist, traceToCigar tr classicCigar)

/-! ## DP Table Correspondence & Traceback Soundness/Optimality Proofs -/

private theorem buildTableLoop_matches (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (i : Nat) (hi : i ≤ q.size)
    (cur : DPVec t.size) (hcur : DPVecMatches t.size cur (refRowAt q t i))
    (acc : Array (DPVec t.size)) (hacc : acc.size = i + 1)
    (hrows : ∀ r (hr : r ≤ i),
      DPVecMatches t.size (acc[r]'(by omega)) (refRowAt q t r))
    (r : Nat) (hr : r ≤ q.size) :
    DPVecMatches t.size
      ((buildTableLoop q t i cur acc)[r]'(by rw [buildTableLoop_size q t i hi cur acc hacc]; omega))
      (refRowAt q t r) := by
  unfold buildTableLoop
  split
  · rename_i hi_lt
    let nextDP := stepDPVec (q[i]'hi_lt) t cur
    have hopt_i := refRowAt_optimal q t i
    have hlen_take : ((bytesToList q).take i).length = i :=
      List.length_take_of_le (by rw [bytesToList_length]; omega)
    have hnext : DPVecMatches t.size nextDP (refRowAt q t (i + 1)) := by
      rw [refRowAt_succ q t i hi_lt]
      exact stepDPVec_matches_ref (q[i]'hi_lt) t ((bytesToList q).take i)
        (refRowAt q t i) hopt_i (by rw [hlen_take]; omega) cur hcur
    apply buildTableLoop_matches q t hBound (i + 1) (by omega) nextDP hnext
      (acc.push nextDP) (by simp [hacc])
    · intro k hk
      by_cases hki : k = i + 1
      · subst hki
        have hpush : (acc.push nextDP)[i + 1]'(by simp [hacc]) = nextDP := by
          simpa [hacc] using (Array.getElem_push_eq (xs := acc) (x := nextDP))
        rw [hpush]
        exact hnext
      · have hk_le : k ≤ i := by omega
        have hpush : (acc.push nextDP)[k]'(by simp [hacc]; omega) = acc[k]'(by omega) :=
          Array.getElem_push_lt (xs := acc) (x := nextDP) (i := k) (by omega)
        rw [hpush]
        exact hrows k hk_le
    · exact hr
  · rename_i hi_nlt
    have hieq : i = q.size := by omega
    subst hieq
    exact hrows r hr
termination_by q.size - i

theorem buildDPTable_matches (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (r : Nat) (hr : r ≤ q.size) :
    DPVecMatches t.size
      ((buildDPTable q t).val[r]'(by have := (buildDPTable q t).property; omega))
      (refRowAt q t r) := by
  unfold buildDPTable
  let row0 := initDPVec t.size
  have h0 : DPVecMatches t.size row0 (refRowAt q t 0) := by
    rw [refRowAt_zero]
    exact initDPVec_matches t.size (by omega)
  apply buildTableLoop_matches q t hBound 0 (Nat.zero_le _) row0 h0 #[row0] rfl
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact h0
  · exact hr

private theorem tab_cell_zero_row (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (j : Nat) (hj : j ≤ t.size) :
    (((buildDPTable q t).val[0]'(by have := (buildDPTable q t).property; omega)).val[j]'(by
      have := ((buildDPTable q t).val[0]'(by have := (buildDPTable q t).property; omega)).property
      omega)).toNat = j := by
  rcases buildDPTable_matches q t hBound 0 (Nat.zero_le _) with ⟨hlen, hget⟩
  rw [hget j hj]
  simp [refRowAt_zero, initRow]

private theorem tab_cell_zero_col (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (i : Nat) (hi : i ≤ q.size) :
    (((buildDPTable q t).val[i]'(by have := (buildDPTable q t).property; omega)).val[0]'(by
      have := ((buildDPTable q t).val[i]'(by have := (buildDPTable q t).property; omega)).property
      omega)).toNat = i := by
  rcases buildDPTable_matches q t hBound i hi with ⟨hlen, hget⟩
  rw [hget 0 (Nat.zero_le _)]
  have hopt := (refRowAt_optimal q t i).hopt 0 (Nat.zero_le _)
  simp only [List.take_zero] at hopt
  have htake_len : ((bytesToList q).take i).length = i :=
    List.length_take_of_le (by rw [bytesToList_length]; exact hi)
  have hempty := IsOptimalEditDistance.empty_right ((bytesToList q).take i)
  rw [htake_len] at hempty
  exact IsOptimalEditDistance.unique hopt hempty

private theorem tab_cell_recurrence (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (i : Nat) (hi : i < q.size) (j : Nat) (hj : j < t.size) :
    let tab := buildDPTable q t
    let rowCur  := tab.val[i + 1]'(by have := tab.property; omega)
    let rowPrev := tab.val[i]'(by have := tab.property; omega)
    let cur  := rowCur.val[j + 1]'(by have := rowCur.property; omega)
    let diag := rowPrev.val[j]'(by have := rowPrev.property; omega)
    let up   := rowPrev.val[j + 1]'(by have := rowPrev.property; omega)
    let left := rowCur.val[j]'(by have := rowCur.property; omega)
    let subNat := if q[i]'hi == t[j]'hj then 0 else 1
    cur.toNat = min (diag.toNat + subNat) (min (up.toNat + 1) (left.toNat + 1)) ∧
      diag.toNat + subNat < UInt32.size ∧
      up.toNat + 1 < UInt32.size := by
  dsimp only
  rcases buildDPTable_matches q t hBound i (by omega) with ⟨hlenPrev, hgetPrev⟩
  rcases buildDPTable_matches q t hBound (i + 1) (by omega) with ⟨hlenCur, hgetCur⟩
  have hts_len : (bytesToList t).length = t.size := bytesToList_length t
  have hcur_eq  := hgetCur (j + 1) (by omega)
  have hdiag_eq := hgetPrev j (by omega)
  have hup_eq   := hgetPrev (j + 1) (by omega)
  have hleft_eq := hgetCur j (by omega)
  have hoptPrev := refRowAt_optimal q t i
  have hlen_take : ((bytesToList q).take i).length = i :=
    List.length_take_of_le (by rw [bytesToList_length]; omega)
  have hdiag_bd : (refRowAt q t i)[j]'(by omega) ≤ i + t.size := by
    have hb := rowOptimal_entry_bound hoptPrev j (by rw [hts_len]; omega)
    simpa [hlen_take, hts_len] using hb
  have hup_bd : (refRowAt q t i)[j + 1]'(by omega) ≤ i + t.size := by
    have hb := rowOptimal_entry_bound hoptPrev (j + 1) (by rw [hts_len]; omega)
    simpa [hlen_take, hts_len] using hb
  have hrec : (refRowAt q t (i + 1))[j + 1]'(by omega) =
      min ((refRowAt q t i)[j]'(by omega) + (if q[i]'hi == (bytesToList t)[j]'(by rw [hts_len]; exact hj) then 0 else 1))
          (min ((refRowAt q t i)[j + 1]'(by omega) + 1)
               ((refRowAt q t (i + 1))[j]'(by omega) + 1)) := by
    have hsucc := refRowAt_succ q t i hi
    have hstep := stepRow_getElem_succ (q[i]'hi) (bytesToList t) (refRowAt q t i)
      hoptPrev.hlen j (by rw [hts_len]; exact hj)
    simpa [hsucc] using hstep
  rw [getElem_bytesToList t j hj] at hrec
  refine ⟨?_, ?_, ?_⟩
  · rw [hcur_eq, hdiag_eq, hup_eq, hleft_eq, hrec]
  · rw [hdiag_eq]
    by_cases heq : q[i]'hi == t[j]'hj <;> simp [heq] <;> omega
  · rw [hup_eq]; omega

private theorem tracebackLoop_invariant (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size)
    (acc : Trace) (targetCost : Nat)
    (hvalid : ValidGlobalTrace ((bytesToList q).drop i) ((bytesToList t).drop j) acc)
    (hcost :
      (((buildDPTable q t).val[i]'(by have := (buildDPTable q t).property; omega)).val[j]'(by
        have := ((buildDPTable q t).val[i]'(by have := (buildDPTable q t).property; omega)).property
        omega)).toNat + traceEditCost acc = targetCost) :
    ValidGlobalTrace (bytesToList q) (bytesToList t)
      (tracebackLoop q t (buildDPTable q t) i hi j hj acc) ∧
    traceEditCost (tracebackLoop q t (buildDPTable q t) i hi j hj acc) = targetCost := by
  match i, j with
  | 0, 0 =>
    unfold tracebackLoop
    simp only [List.drop_zero] at hvalid
    have h00 := tab_cell_zero_row q t hBound 0 (Nat.zero_le _)
    exact ⟨hvalid, by omega⟩
  | 0, j' + 1 =>
    unfold tracebackLoop
    have htl : j' < (bytesToList t).length := by rw [bytesToList_length]; omega
    have hdrop_t : (bytesToList t).drop j' = (bytesToList t)[j']'htl :: (bytesToList t).drop (j' + 1) :=
      List.drop_eq_getElem_cons htl
    have hvalid' : ValidGlobalTrace ((bytesToList q).drop 0) ((bytesToList t).drop j') (.del :: acc) := by
      rw [hdrop_t]
      exact ValidGlobalTrace.del hvalid
    have hc_cur := tab_cell_zero_row q t hBound (j' + 1) hj
    have hc_prev := tab_cell_zero_row q t hBound j' (by omega)
    apply tracebackLoop_invariant q t hBound 0 hi j' (by omega) (.del :: acc) targetCost hvalid'
    simp only [traceEditCost, EditOp.editCost]
    omega
  | i' + 1, 0 =>
    unfold tracebackLoop
    have hql : i' < (bytesToList q).length := by rw [bytesToList_length]; omega
    have hdrop_q : (bytesToList q).drop i' = (bytesToList q)[i']'hql :: (bytesToList q).drop (i' + 1) :=
      List.drop_eq_getElem_cons hql
    have hvalid' : ValidGlobalTrace ((bytesToList q).drop i') ((bytesToList t).drop 0) (.ins :: acc) := by
      rw [hdrop_q]
      exact ValidGlobalTrace.ins hvalid
    have hc_cur := tab_cell_zero_col q t hBound (i' + 1) hi
    have hc_prev := tab_cell_zero_col q t hBound i' (by omega)
    apply tracebackLoop_invariant q t hBound i' (by omega) 0 hj (.ins :: acc) targetCost hvalid'
    simp only [traceEditCost, EditOp.editCost]
    omega
  | i' + 1, j' + 1 =>
    unfold tracebackLoop
    dsimp only
    have hql : i' < (bytesToList q).length := by rw [bytesToList_length]; omega
    have htl : j' < (bytesToList t).length := by rw [bytesToList_length]; omega
    have hdrop_q : (bytesToList q).drop i' = q[i']'(by omega) :: (bytesToList q).drop (i' + 1) := by
      rw [List.drop_eq_getElem_cons hql, getElem_bytesToList q i' (by omega)]
    have hdrop_t : (bytesToList t).drop j' = t[j']'(by omega) :: (bytesToList t).drop (j' + 1) := by
      rw [List.drop_eq_getElem_cons htl, getElem_bytesToList t j' (by omega)]
    have hcell := tab_cell_recurrence q t hBound i' (by omega) j' (by omega)
    dsimp only at hcell
    rcases hcell with ⟨hrec, hdiag_lt, hup_lt⟩
    let tab := buildDPTable q t
    let rowCur  := tab.val[i' + 1]'(by have := tab.property; omega)
    let rowPrev := tab.val[i']'(by have := tab.property; omega)
    let cur  := rowCur.val[j' + 1]'(by have := rowCur.property; omega)
    let diag := rowPrev.val[j']'(by have := rowPrev.property; omega)
    let up   := rowPrev.val[j' + 1]'(by have := rowPrev.property; omega)
    let left := rowCur.val[j']'(by have := rowCur.property; omega)
    let qByte := q[i']'(by omega)
    let tByte := t[j']'(by omega)
    let sub : UInt32 := if qByte == tByte then 0 else 1
    have hsub_nat : sub.toNat = (if qByte == tByte then 0 else 1) := by
      by_cases heq : qByte == tByte <;> simp [sub, heq]
    have hdiag_add_nat : (diag + sub).toNat = diag.toNat + sub.toNat :=
      u32_toNat_add diag sub (by rw [hsub_nat]; exact hdiag_lt)
    have hup_add_nat : (up + 1).toNat = up.toNat + 1 :=
      u32_toNat_add up 1 (by change up.toNat + 1 < UInt32.size; exact hup_lt)
    change
      (ValidGlobalTrace (bytesToList q) (bytesToList t)
        (if cur == diag + sub then
           tracebackLoop q t tab i' (by omega) j' (by omega)
             ((if qByte == tByte then EditOp.eq else EditOp.diff) :: acc)
         else if cur == up + 1 then
           tracebackLoop q t tab i' (by omega) (j' + 1) hj (.ins :: acc)
         else
           tracebackLoop q t tab (i' + 1) hi j' (by omega) (.del :: acc)) ∧
       traceEditCost
        (if cur == diag + sub then
           tracebackLoop q t tab i' (by omega) j' (by omega)
             ((if qByte == tByte then EditOp.eq else EditOp.diff) :: acc)
         else if cur == up + 1 then
           tracebackLoop q t tab i' (by omega) (j' + 1) hj (.ins :: acc)
         else
           tracebackLoop q t tab (i' + 1) hi j' (by omega) (.del :: acc)) = targetCost)
    by_cases hcond1 : cur == diag + sub
    · simp only [hcond1, ↓reduceIte]
      have hcur_diag : cur.toNat = diag.toNat + sub.toNat := by
        have heq_u32 : cur = diag + sub := beq_iff_eq.mp hcond1
        rw [heq_u32, hdiag_add_nat]
      by_cases hqt : qByte = tByte
      · have hqt_b : (qByte == tByte) = true := by simp [hqt]
        simp only [hqt_b, ↓reduceIte]
        have hvalid' : ValidGlobalTrace ((bytesToList q).drop i') ((bytesToList t).drop j') (.eq :: acc) := by
          rw [hdrop_q, hdrop_t]
          exact ValidGlobalTrace.eq hqt hvalid
        apply tracebackLoop_invariant q t hBound i' (by omega) j' (by omega) (.eq :: acc) targetCost hvalid'
        have hsub0 : sub.toNat = 0 := by simp [hsub_nat, hqt]
        simp only [traceEditCost, EditOp.editCost]
        change diag.toNat + (0 + traceEditCost acc) = targetCost
        change cur.toNat + traceEditCost acc = targetCost at hcost
        omega
      · have hqt_b : (qByte == tByte) = false := beq_false_of_ne hqt
        simp only [hqt_b, Bool.false_eq_true, ↓reduceIte]
        have hvalid' : ValidGlobalTrace ((bytesToList q).drop i') ((bytesToList t).drop j') (.diff :: acc) := by
          rw [hdrop_q, hdrop_t]
          exact ValidGlobalTrace.diff hqt hvalid
        apply tracebackLoop_invariant q t hBound i' (by omega) j' (by omega) (.diff :: acc) targetCost hvalid'
        have hsub1 : sub.toNat = 1 := by simp [hsub_nat, hqt_b]
        simp only [traceEditCost, EditOp.editCost]
        change diag.toNat + (1 + traceEditCost acc) = targetCost
        change cur.toNat + traceEditCost acc = targetCost at hcost
        omega
    · simp only [hcond1, Bool.false_eq_true, ↓reduceIte]
      have hcur_ne_diag : cur.toNat ≠ diag.toNat + sub.toNat := by
        intro heq_nat
        have heq_u32 : cur = diag + sub := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
          change cur.toNat = (diag + sub).toNat
          rw [hdiag_add_nat]; exact heq_nat))
        exact absurd (beq_iff_eq.mpr heq_u32) hcond1
      by_cases hcond2 : cur == up + 1
      · simp only [hcond2, ↓reduceIte]
        have hcur_up : cur.toNat = up.toNat + 1 := by
          have heq_u32 : cur = up + 1 := beq_iff_eq.mp hcond2
          rw [heq_u32, hup_add_nat]
        have hvalid' : ValidGlobalTrace ((bytesToList q).drop i') ((bytesToList t).drop (j' + 1)) (.ins :: acc) := by
          rw [hdrop_q]
          exact ValidGlobalTrace.ins hvalid
        apply tracebackLoop_invariant q t hBound i' (by omega) (j' + 1) hj (.ins :: acc) targetCost hvalid'
        simp only [traceEditCost, EditOp.editCost]
        change up.toNat + (1 + traceEditCost acc) = targetCost
        change cur.toNat + traceEditCost acc = targetCost at hcost
        omega
      · simp only [hcond2, Bool.false_eq_true, ↓reduceIte]
        have hcur_ne_up : cur.toNat ≠ up.toNat + 1 := by
          intro heq_nat
          have heq_u32 : cur = up + 1 := UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (by
            change cur.toNat = (up + 1).toNat
            rw [hup_add_nat]; exact heq_nat))
          exact absurd (beq_iff_eq.mpr heq_u32) hcond2
        have hcur_left : cur.toNat = left.toNat + 1 := by
          change cur.toNat = min (diag.toNat + (if qByte == tByte then 0 else 1))
            (min (up.toNat + 1) (left.toNat + 1)) at hrec
          rw [← hsub_nat] at hrec
          omega
        have hvalid' : ValidGlobalTrace ((bytesToList q).drop (i' + 1)) ((bytesToList t).drop j') (.del :: acc) := by
          rw [hdrop_t]
          exact ValidGlobalTrace.del hvalid
        apply tracebackLoop_invariant q t hBound (i' + 1) hi j' (by omega) (.del :: acc) targetCost hvalid'
        simp only [traceEditCost, EditOp.editCost]
        change left.toNat + (1 + traceEditCost acc) = targetCost
        change cur.toNat + traceEditCost acc = targetCost at hcost
        omega
termination_by i + j

/-- Distance returned by `execLevenshteinTrace` equals the score-only `execLevenshteinDist`. -/
theorem execLevenshteinTrace_dist_eq (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    (execLevenshteinTrace q t hBound).1 = execLevenshteinDist q t hBound := by
  apply UInt32.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  change (execLevenshteinTrace q t hBound).1.toNat = (execLevenshteinDist q t hBound).toNat
  rw [execLevenshteinDist_eq_ref q t hBound]
  unfold execLevenshteinTrace refEditDistList
  rcases buildDPTable_matches q t hBound q.size (Nat.le_refl _) with ⟨hlen, hget⟩
  dsimp only
  rw [hget t.size (Nat.le_refl _), ← refRowAt_full q t]
  have hlast : ∀ (l : List Nat) (m : Nat) (hl : l.length = m + 1),
      l[m]'(by omega) = l.getLastD 0 := by
    intro l
    induction l with
    | nil => intro _ hl; simp at hl
    | cons x xs ih =>
      intro m hl
      cases xs with
      | nil =>
        have hm : m = 0 := by simpa using hl
        subst hm
        rfl
      | cons y ys =>
        cases m with
        | zero => simp at hl
        | succ m' =>
          exact ih m' (by simp only [List.length_cons] at hl ⊢; omega)
  exact hlast (refRowAt q t q.size) t.size hlen

/-- **Traceback Soundness & Exact Cost Theorem**:
    The path `tr` reconstructed by `execLevenshteinTrace` is a valid global alignment of `q` and `t`
    whose edit cost equals `(execLevenshteinDist q t hBound).toNat`. -/
theorem execLevenshteinTrace_sound_and_exact (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    ValidGlobalTrace (bytesToList q) (bytesToList t) (execLevenshteinTrace q t hBound).2 ∧
      traceEditCost (execLevenshteinTrace q t hBound).2 = (execLevenshteinDist q t hBound).toNat := by
  have hdist := execLevenshteinTrace_dist_eq q t hBound
  rw [← hdist]
  unfold execLevenshteinTrace
  dsimp only
  apply tracebackLoop_invariant q t hBound q.size (Nat.le_refl _) t.size (Nat.le_refl _) []
  · have hq_drop : (bytesToList q).drop q.size = [] := by
      rw [← bytesToList_length q]; exact List.drop_length
    have ht_drop : (bytesToList t).drop t.size = [] := by
      rw [← bytesToList_length t]; exact List.drop_length
    rw [hq_drop, ht_drop]
    exact ValidGlobalTrace.nil
  · simp [traceEditCost]

/-- **Traceback Global Optimality Theorem**:
    Combining `execLevenshteinTrace_sound_and_exact` with `execLevenshteinDist_isOptimal` proves
    that no valid global alignment of `q` and `t` can achieve strictly lower edit cost. -/
theorem execLevenshteinTrace_optimal (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (tr' : Trace) (hv' : ValidGlobalTrace (bytesToList q) (bytesToList t) tr') :
    traceEditCost (execLevenshteinTrace q t hBound).2 ≤ traceEditCost tr' := by
  rcases execLevenshteinTrace_sound_and_exact q t hBound with ⟨_, hcost⟩
  rcases execLevenshteinDist_isOptimal q t hBound with ⟨_, hmin⟩
  rw [hcost]
  exact hmin tr' hv'

end LeanAlign.ExecDP
