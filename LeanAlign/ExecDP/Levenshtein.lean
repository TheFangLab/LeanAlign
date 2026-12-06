import LeanAlign.RefDP

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP

/-!
# Layer 3: High-Performance In-Place Execution Layer (`ExecDP` — Distance Kernel)

Operates on borrowed `@& ByteArray` inputs and fixed-width `UInt32` arithmetic under
the explicit non-overflow precondition `q.size + t.size < UInt32.size`.
Score-only distance uses a **single 1D rolling `Array UInt32`** threaded linearly to
enable Functional-But-In-Place (FBIP) destructive array updates and compile-time
proof-erased unchecked indexing (`dp.val[j]'h`, `t[j]'h`).

Establishes the **Second Refinement Proof** (`execLevenshteinDist == refEditDistList`),
composing with Layer 2 to certify `IsOptimalEditDistance` end-to-end.
-/

/-- Canonical view of a `ByteArray` as a mathematical `List UInt8`. -/
def bytesToList (b : ByteArray) : List UInt8 :=
  b.data.toList

@[simp]
theorem bytesToList_length (b : ByteArray) :
    (bytesToList b).length = b.size := by
  simp [bytesToList, ByteArray.size_data]

@[simp]
theorem getElem_bytesToList (b : ByteArray) (i : Nat) (h : i < b.size) :
    (bytesToList b)[i]'(by rw [bytesToList_length]; exact h) = b[i]'h := by
  cases b
  rfl

/-- Fixed-size DP row vector of length `m + 1` (proof field erased at runtime). -/
abbrev DPVec (m : Nat) := { a : Array UInt32 // a.size = m + 1 }

@[inline]
def minU32 (a b : UInt32) : UInt32 :=
  if a ≤ b then a else b

/-- Allocate initial DP row `#[0, 1, ..., m]` in `UInt32`. -/
def initDPVec (m : Nat) : DPVec m :=
  ⟨Array.ofFn (fun (j : Fin (m + 1)) => UInt32.ofNat j.val), by simp⟩

/-- Inner column scan updating the single 1D rolling `Array UInt32` in-place via FBIP. -/
def updateRowInner (qByte : UInt8) (t : @& ByteArray)
    (j : Nat) (diag left : UInt32) (dp : DPVec t.size) : DPVec t.size :=
  if hj : j < t.size then
    let tByte := t[j]'hj
    have hjp1 : j + 1 < dp.val.size := by have := dp.property; omega
    let up := dp.val[j + 1]'hjp1
    let sub : UInt32 := if qByte == tByte then 0 else 1
    let nextVal := minU32 (diag + sub) (minU32 (up + 1) (left + 1))
    let dp' : DPVec t.size := ⟨dp.val.set (j + 1) nextVal hjp1, by simp [dp.property]⟩
    updateRowInner qByte t (j + 1) up nextVal dp'
  else
    dp
termination_by t.size - j

/-- Advance the rolling 1D `UInt32` DP row by one query byte `qByte`. -/
@[inline]
def stepDPVec (qByte : UInt8) (t : @& ByteArray) (dp : DPVec t.size) : DPVec t.size :=
  have h0 : 0 < dp.val.size := by have := dp.property; omega
  let prev0 := dp.val[0]'h0
  let cur0 := prev0 + 1
  let dp0 : DPVec t.size := ⟨dp.val.set 0 cur0 h0, by simp [dp.property]⟩
  updateRowInner qByte t 0 prev0 cur0 dp0

/-- Outer row loop over borrowed `q` threading the single rolling `DPVec t.size`. -/
def outerDPLoop (q t : @& ByteArray) (i : Nat) (dp : DPVec t.size) : DPVec t.size :=
  if hi : i < q.size then
    let qByte := q[i]'hi
    outerDPLoop q t (i + 1) (stepDPVec qByte t dp)
  else
    dp
termination_by q.size - i

/-- Score-only Levenshtein edit distance using a single rolling `Array UInt32` (O(m) space). -/
def execLevenshteinDist (q t : @& ByteArray) (_hBound : q.size + t.size < UInt32.size) : UInt32 :=
  let finalDP := outerDPLoop q t 0 (initDPVec t.size)
  have hlast : t.size < finalDP.val.size := by have := finalDP.property; omega
  finalDP.val[t.size]'hlast

/-! ## Arithmetic Non-Overflow Helpers -/

theorem u32_toNat_add (a b : UInt32) (h : a.toNat + b.toNat < UInt32.size) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [UInt32.toNat_add]
  exact Nat.mod_eq_of_lt h

theorem u32_toNat_ofNat (n : Nat) (h : n < UInt32.size) :
    (UInt32.ofNat n).toNat = n := by
  change (BitVec.ofNat 32 n).toNat = n
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt h

theorem minU32_toNat (a b : UInt32) :
    (minU32 a b).toNat = min a.toNat b.toNat := by
  unfold minU32
  by_cases h : a ≤ b
  · have hn : a.toNat ≤ b.toNat := UInt32.le_iff_toNat_le.mp h
    simp [h]; omega
  · have hn : ¬(a.toNat ≤ b.toNat) := fun hle => h (UInt32.le_iff_toNat_le.mpr hle)
    simp [h]; omega

/-! ## Second Refinement Proof: `ExecDP == RefDP` -/

/-- Mathematical relation stating `dp : DPVec m` bitwise-represents `row : List Nat`. -/
def DPVecMatches (m : Nat) (dp : DPVec m) (row : List Nat) : Prop :=
  ∃ hlen : row.length = m + 1,
    ∀ k (hk : k ≤ m),
      (dp.val[k]'(by have := dp.property; omega)).toNat = row[k]'(by omega)

theorem initDPVec_matches (m : Nat) (hm : m < UInt32.size) :
    DPVecMatches m (initDPVec m) (initRow m) := by
  refine ⟨initRow_length m, ?_⟩
  intro k hk
  simp [initDPVec, initRow, u32_toNat_ofNat k (by omega)]

private theorem updateRowInner_invariant
    (qByte : UInt8) (t : ByteArray) (qsPrefix : List UInt8)
    (prevRow : List Nat) (hprevOpt : RowOptimal qsPrefix (bytesToList t) prevRow)
    (hBound : (qsPrefix.length + 1) + t.size < UInt32.size)
    (j : Nat) (hj : j ≤ t.size)
    (diag left : UInt32) (dp : DPVec t.size)
    (hdiag : diag.toNat = prevRow[j]'(by have := hprevOpt.hlen; have := bytesToList_length t; omega))
    (hleft : left.toNat = (stepRow qByte (bytesToList t) prevRow)[j]'(by
      rw [stepRow_length _ _ _ hprevOpt.hlen]; have := bytesToList_length t; omega))
    (hprefix : ∀ k (hk : k ≤ j),
      (dp.val[k]'(by have := dp.property; omega)).toNat =
        (stepRow qByte (bytesToList t) prevRow)[k]'(by
          rw [stepRow_length _ _ _ hprevOpt.hlen]; have := bytesToList_length t; omega))
    (hsuffix : ∀ k (_hk1 : j < k) (hk2 : k ≤ t.size),
      (dp.val[k]'(by have := dp.property; omega)).toNat =
        prevRow[k]'(by have := hprevOpt.hlen; have := bytesToList_length t; omega)) :
    DPVecMatches t.size (updateRowInner qByte t j diag left dp)
      (stepRow qByte (bytesToList t) prevRow) := by
  have hts_len : (bytesToList t).length = t.size := bytesToList_length t
  have hcurOpt : RowOptimal (qsPrefix ++ [qByte]) (bytesToList t)
      (stepRow qByte (bytesToList t) prevRow) := stepRow_optimal qByte hprevOpt
  unfold updateRowInner
  split
  · rename_i hj_lt
    have hjp1_le : j + 1 ≤ t.size := by omega
    have hjp1_dp : j + 1 < dp.val.size := by have := dp.property; omega
    let up := dp.val[j + 1]'hjp1_dp
    have hup_nat : up.toNat = prevRow[j + 1]'(by have := hprevOpt.hlen; omega) :=
      hsuffix (j + 1) (by omega) hjp1_le
    -- Non-overflow bounds from RowOptimal upper bounds
    have hdiag_bound : prevRow[j]'(by have := hprevOpt.hlen; omega) ≤ qsPrefix.length + t.size := by
      simpa [hts_len] using rowOptimal_entry_bound hprevOpt j (by rw [hts_len]; omega)
    have hup_bound : prevRow[j + 1]'(by have := hprevOpt.hlen; omega) ≤ qsPrefix.length + t.size := by
      simpa [hts_len] using rowOptimal_entry_bound hprevOpt (j + 1) (by rw [hts_len]; exact hjp1_le)
    have hleft_bound : (stepRow qByte (bytesToList t) prevRow)[j]'(by
        have := hcurOpt.hlen; omega) ≤ (qsPrefix.length + 1) + j := by
      have hopt_j := hcurOpt.hopt j (by rw [hts_len]; omega)
      have hle_j := IsOptimalEditDistance.le_length_add hopt_j
      have htake_eq : ((bytesToList t).take j).length = j :=
        List.length_take_of_le (by rw [hts_len]; omega)
      simp only [List.length_append, List.length_singleton, htake_eq] at hle_j
      exact hle_j
    let sub : UInt32 := if qByte == t[j]'hj_lt then 0 else 1
    have hsub_nat : sub.toNat = (if qByte == (bytesToList t)[j]'(by rw [hts_len]; exact hj_lt) then 0 else 1) := by
      rw [getElem_bytesToList t j hj_lt]
      by_cases heq : qByte == t[j]'hj_lt <;> simp [sub, heq]
    have hsub_le : sub.toNat ≤ 1 := by
      by_cases heq : qByte == t[j]'hj_lt <;> simp [sub, heq]
    have h_add_diag : (diag + sub).toNat = diag.toNat + sub.toNat :=
      u32_toNat_add diag sub (by omega)
    have h_add_up : (up + 1).toNat = up.toNat + 1 :=
      u32_toNat_add up 1 (by change up.toNat + 1 < UInt32.size; omega)
    have h_add_left : (left + 1).toNat = left.toNat + 1 :=
      u32_toNat_add left 1 (by change left.toNat + 1 < UInt32.size; omega)
    let nextVal := minU32 (diag + sub) (minU32 (up + 1) (left + 1))
    have hnext_nat : nextVal.toNat =
        (stepRow qByte (bytesToList t) prevRow)[j + 1]'(by have := hcurOpt.hlen; omega) := by
      simp only [nextVal, minU32_toNat, h_add_diag, h_add_up, h_add_left, hdiag, hup_nat, hleft, hsub_nat]
      symm
      exact stepRow_getElem_succ qByte (bytesToList t) prevRow hprevOpt.hlen j (by rw [hts_len]; exact hj_lt)
    let dp' : DPVec t.size := ⟨dp.val.set (j + 1) nextVal hjp1_dp, by simp [dp.property]⟩
    apply updateRowInner_invariant qByte t qsPrefix prevRow hprevOpt hBound (j + 1) hjp1_le up nextVal dp'
    · exact hup_nat
    · exact hnext_nat
    · intro k hk
      by_cases hkj : k = j + 1
      · subst hkj
        simpa [dp', Array.getElem_set_self] using hnext_nat
      · have hk_le_j : k ≤ j := by omega
        have hget : dp'.val[k]'(by have := dp'.property; omega) =
            dp.val[k]'(by have := dp.property; omega) := by
          simp only [dp', Array.getElem_set]
          split
          · omega
          · rfl
        rw [hget]
        exact hprefix k hk_le_j
    · intro k hk1 hk2
      have hget : dp'.val[k]'(by have := dp'.property; omega) =
          dp.val[k]'(by have := dp.property; omega) := by
        simp only [dp', Array.getElem_set]
        split
        · omega
        · rfl
      rw [hget]
      exact hsuffix k (by omega) hk2
  · rename_i hj_nlt
    have hjeq : j = t.size := by omega
    subst hjeq
    refine ⟨hcurOpt.hlen, ?_⟩
    intro k hk
    exact hprefix k hk
termination_by t.size - j

theorem stepDPVec_matches_ref
    (qByte : UInt8) (t : ByteArray) (qsPrefix : List UInt8)
    (prevRow : List Nat) (hprevOpt : RowOptimal qsPrefix (bytesToList t) prevRow)
    (hBound : (qsPrefix.length + 1) + t.size < UInt32.size)
    (dp : DPVec t.size) (hmatch : DPVecMatches t.size dp prevRow) :
    DPVecMatches t.size (stepDPVec qByte t dp) (stepRow qByte (bytesToList t) prevRow) := by
  rcases hmatch with ⟨hlen, hget⟩
  have hts_len : (bytesToList t).length = t.size := bytesToList_length t
  unfold stepDPVec
  have h0_dp : 0 < dp.val.size := by have := dp.property; omega
  let prev0 := dp.val[0]'h0_dp
  have hprev0 : prev0.toNat = prevRow[0]'(by omega) := hget 0 (Nat.zero_le _)
  have hprev0_bound : prevRow[0]'(by omega) ≤ qsPrefix.length + t.size := by
    simpa [hts_len] using rowOptimal_entry_bound hprevOpt 0 (Nat.zero_le _)
  let cur0 := prev0 + 1
  have hcur0 : cur0.toNat = (stepRow qByte (bytesToList t) prevRow)[0]'(by
      rw [stepRow_length _ _ _ hprevOpt.hlen]; omega) := by
    have hadd : cur0.toNat = prev0.toNat + 1 :=
      u32_toNat_add prev0 1 (by change prev0.toNat + 1 < UInt32.size; omega)
    rw [hadd, hprev0, stepRow_getElem_zero qByte (bytesToList t) prevRow hprevOpt.hlen]
  let dp0 : DPVec t.size := ⟨dp.val.set 0 cur0 h0_dp, by simp [dp.property]⟩
  apply updateRowInner_invariant qByte t qsPrefix prevRow hprevOpt hBound 0 (Nat.zero_le _) prev0 cur0 dp0
  · exact hprev0
  · exact hcur0
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simpa [dp0, Array.getElem_set_self] using hcur0
  · intro k hk1 hk2
    have hne : dp0.val[k]'(by have := dp0.property; omega) =
        dp.val[k]'(by have := dp.property; omega) := by
      simp only [dp0, Array.getElem_set]
      split
      · omega
      · rfl
    rw [hne]
    exact hget k hk2

/-- Reference DP row after consuming the first `i` bytes of `q`. -/
def refRowAt (q t : ByteArray) (i : Nat) : List Nat :=
  ((bytesToList q).take i).foldl (fun r qb => stepRow qb (bytesToList t) r) (initRow t.size)

theorem refRowAt_zero (q t : ByteArray) :
    refRowAt q t 0 = initRow t.size := by
  simp [refRowAt]

theorem refRowAt_succ (q t : ByteArray) (i : Nat) (hi : i < q.size) :
    refRowAt q t (i + 1) = stepRow (q[i]'hi) (bytesToList t) (refRowAt q t i) := by
  unfold refRowAt
  have hql : i < (bytesToList q).length := by rw [bytesToList_length]; exact hi
  have htake : (bytesToList q).take (i + 1) = (bytesToList q).take i ++ [(bytesToList q)[i]'hql] := by
    rw [List.take_add_one]
    simp [List.getElem?_eq_getElem hql]
  rw [htake, List.foldl_append]
  simp [getElem_bytesToList q i hi]

theorem refRowAt_optimal (q t : ByteArray) (i : Nat) :
    RowOptimal ((bytesToList q).take i) (bytesToList t) (refRowAt q t i) := by
  unfold refRowAt
  have hinit : RowOptimal [] (bytesToList t) (initRow (bytesToList t).length) :=
    initRow_optimal (bytesToList t)
  rw [bytesToList_length] at hinit
  have hfold : ∀ (rem pref : List UInt8) (row : List Nat),
      RowOptimal pref (bytesToList t) row →
      RowOptimal (pref ++ rem) (bytesToList t)
        (rem.foldl (fun r qb => stepRow qb (bytesToList t) r) row) := by
    intro rem
    induction rem with
    | nil => intro pref row hr; simpa using hr
    | cons x xs ih =>
      intro pref row hr
      simpa [List.append_assoc] using ih (pref ++ [x]) (stepRow x (bytesToList t) row) (stepRow_optimal x hr)
  simpa using hfold ((bytesToList q).take i) [] (initRow t.size) hinit

theorem refRowAt_full (q t : ByteArray) :
    refRowAt q t q.size = dpFinalRow (bytesToList q) (bytesToList t) := by
  unfold refRowAt dpFinalRow
  have htake : (bytesToList q).take q.size = bytesToList q := by
    rw [← bytesToList_length q]
    exact List.take_length
  rw [htake, bytesToList_length]

private theorem outerDPLoop_matches (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size)
    (i : Nat) (hi : i ≤ q.size)
    (dp : DPVec t.size) (hmatch : DPVecMatches t.size dp (refRowAt q t i)) :
    DPVecMatches t.size (outerDPLoop q t i dp) (dpFinalRow (bytesToList q) (bytesToList t)) := by
  unfold outerDPLoop
  split
  · rename_i hi_lt
    have hopt_i := refRowAt_optimal q t i
    have hlen_take : ((bytesToList q).take i).length = i :=
      List.length_take_of_le (by rw [bytesToList_length]; omega)
    have hstep := stepDPVec_matches_ref (q[i]'hi_lt) t ((bytesToList q).take i)
      (refRowAt q t i) hopt_i (by rw [hlen_take]; omega) dp hmatch
    rw [← refRowAt_succ q t i hi_lt] at hstep
    exact outerDPLoop_matches q t hBound (i + 1) (by omega) (stepDPVec (q[i]'hi_lt) t dp) hstep
  · rename_i hi_nlt
    have hieq : i = q.size := by omega
    subst hieq
    rw [← refRowAt_full q t]
    exact hmatch
termination_by q.size - i

private theorem getLastD_eq_idx (l : List Nat) (m : Nat) (hlen : l.length = m + 1) :
    l.getLastD 0 = l[m]'(by omega) := by
  induction l generalizing m with
  | nil => simp at hlen
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hm : m = 0 := by simp at hlen; omega
      subst hm; rfl
    | cons y ys =>
      cases m with
      | zero => simp at hlen
      | succ m' =>
        have hlen' : (y :: ys).length = m' + 1 := by
          simp only [List.length_cons] at hlen ⊢; omega
        exact ih m' hlen'

/-- **Second Refinement Theorem**: The in-place `UInt32` rolling-array kernel produces the
    exact same result as the pure `List` reference DP `refEditDistList`. -/
theorem execLevenshteinDist_eq_ref (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    (execLevenshteinDist q t hBound).toNat =
      refEditDistList (bytesToList q) (bytesToList t) := by
  unfold execLevenshteinDist refEditDistList
  have hinit : DPVecMatches t.size (initDPVec t.size) (refRowAt q t 0) := by
    rw [refRowAt_zero]
    exact initDPVec_matches t.size (by omega)
  have hfinal := outerDPLoop_matches q t hBound 0 (Nat.zero_le _) (initDPVec t.size) hinit
  rcases hfinal with ⟨hlen, hget⟩
  have hlast := hget t.size (Nat.le_refl _)
  have hlen_t : (bytesToList t).length = t.size := bytesToList_length t
  rw [getLastD_eq_idx (dpFinalRow (bytesToList q) (bytesToList t)) t.size (by simpa [hlen_t] using hlen)]
  exact hlast

/-- **End-to-End Distance Optimality Theorem**: Composing the First and Second Refinements
    certifies that `execLevenshteinDist` computes the declarative optimal edit distance. -/
theorem execLevenshteinDist_isOptimal (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    IsOptimalEditDistance (bytesToList q) (bytesToList t)
      (execLevenshteinDist q t hBound).toNat := by
  rw [execLevenshteinDist_eq_ref q t hBound]
  exact refEditDistList_isOptimal (bytesToList q) (bytesToList t)

end LeanAlign.ExecDP
