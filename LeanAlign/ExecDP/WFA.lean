import LeanAlign.RefDP
import LeanAlign.ExecDP.Gotoh
import LeanAlign.ExecDP.GotohTraceback
import LeanAlign.ExecDP.GotohSimd
import LeanAlign.ExecDP.MyersBanded
import LeanAlign.Primitives.Simd

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP
open LeanAlign.Primitives
open LeanAlign.Primitives.Simd

/-!
# Layer 3: Exact Gap-Affine Wavefront Alignment (`WFA`) & Linear-Space `BiWFA`

Connects Primitives 11 and 12 (`Simd.wfaScoreSlice` and `Simd.wfaBiSplitSlice`) to the Layer 2
Eizenga / Marco-Sola duality and wavefront first-arrival optimality theorems in `LeanAlign.RefDP.WFA`:
1. **`wfaScoreSlice_certified` & `execWFAGlobalScore_isOptimal`**:
   Proves that `Simd.wfaScoreSlice` computes the exact minimum wavefront penalty `wfaGridH`
   whenever `(raw &&& simdOverflowFlag) == 0`, yielding exact `IsOptimalAffineGlobal` via
   `refWFAGlobalScore_isOptimal` (with lossless fallback to `execGotohGlobalScoreSimd`).
2. **`execBiWFAAlign` & `execBiWFAAlign_certified`**:
   Implements $O(s)$-workspace recursive Bidirectional WFA (`wfaBiSplitSlice`) with 3x3
   `(stIn, tc)` boundary-state-aware micro-Gotoh base cases (`ql + tl ≤ 64`) and a zero-allocation
   $O(n + m)$ streaming FSM verifier (`streamAffineScoreLoop`), proving `ValidGlobalTrace`,
   exact `traceAffineScore`, and `IsOptimalAffineGlobal`.
-/

/-! ## 1. Exact Wavefront Extension & Upper-Bound Lemmas -/

private theorem wfExtendLoop_le_max (qs ts : List UInt8) (k : Int) (j : Nat) :
    wfExtendLoop qs ts k j ≤ max j ts.length := by
  induction hrem : ts.length - j generalizing j with
  | zero =>
    have hnj : ¬(j < ts.length) := by omega
    unfold wfExtendLoop; dsimp only
    by_cases hnn : 0 ≤ Int.ofNat j - k
    · simp only [hnn, ↓reduceIte]
      by_cases hi : (Int.ofNat j - k).toNat < qs.length
      · simp only [hi, hnj, ↓reduceDIte]; omega
      · simp only [hi, ↓reduceDIte]; omega
    · simp only [hnn, ↓reduceIte]; omega
  | succ rem ih =>
    unfold wfExtendLoop; dsimp only
    by_cases hnn : 0 ≤ Int.ofNat j - k
    · simp only [hnn, ↓reduceIte]
      by_cases hi : (Int.ofNat j - k).toNat < qs.length
      · simp only [hi, ↓reduceDIte]
        by_cases hj : j < ts.length
        · simp only [hj, ↓reduceDIte]
          by_cases hq : (qs[(Int.ofNat j - k).toNat]'hi == ts[j]'hj) = true
          · simp only [hq, ↓reduceIte]
            have hrec := ih (j + 1) (by omega)
            omega
          · have hqf : (qs[(Int.ofNat j - k).toNat]'hi == ts[j]'hj) = false :=
              Bool.eq_false_iff.mpr hq
            simp only [hqf, Bool.false_eq_true, ↓reduceIte]; omega
        · simp only [hj, ↓reduceDIte]; omega
      · simp only [hi, ↓reduceDIte]; omega
    · simp only [hnn, ↓reduceIte]; omega

theorem wfSliceExtendFwd_eq_ref (q : ByteArray) (qStart n : Nat)
    (t : ByteArray) (tStart m : Nat)
    (hqBnd : qStart + n ≤ q.size) (htBnd : tStart + m ≤ t.size)
    (k : Int) (j : Nat) :
    wfSliceExtendFwd q qStart n t tStart m k j =
      wfExtendLoop (subsliceBytes q qStart n) (subsliceBytes t tStart m) k j := by
  let qs := subsliceBytes q qStart n
  let ts := subsliceBytes t tStart m
  have hqs_len : qs.length = n := subsliceBytes_length q qStart n hqBnd
  have hts_len : ts.length = m := subsliceBytes_length t tStart m htBnd
  show wfSliceExtendFwd q qStart n t tStart m k j = wfExtendLoop qs ts k j
  induction hrem : m - j generalizing j with
  | zero =>
    have hnj : ¬(j < m) := by omega
    have hnj_ts : ¬(j < ts.length) := by omega
    unfold wfSliceExtendFwd wfExtendLoop; dsimp only
    by_cases hnn : 0 ≤ Int.ofNat j - k
    · simp only [hnn, ↓reduceIte]
      by_cases hi : (Int.ofNat j - k).toNat < n
      · have hi_qs : (Int.ofNat j - k).toNat < qs.length := by omega
        simp only [hi, hnj, ↓reduceIte, hi_qs, hnj_ts, ↓reduceDIte]
      · have hni_qs : ¬((Int.ofNat j - k).toNat < qs.length) := by omega
        simp only [hi, ↓reduceIte, hni_qs, ↓reduceDIte]
    · simp only [hnn, ↓reduceIte]
  | succ rem ih =>
    have hj : j < m := by omega
    have hj_ts : j < ts.length := by omega
    unfold wfSliceExtendFwd wfExtendLoop; dsimp only
    by_cases hnn : 0 ≤ Int.ofNat j - k
    · simp only [hnn, ↓reduceIte]
      by_cases hi : (Int.ofNat j - k).toNat < n
      · have hi_qs : (Int.ofNat j - k).toNat < qs.length := by omega
        have hqi : qStart + (Int.ofNat j - k).toNat < q.size := by omega
        have htj : tStart + j < t.size := by omega
        simp only [hi, hj, hqi, htj, ↓reduceIte, ↓reduceDIte, hi_qs, hj_ts]
        have hqb : q[qStart + (Int.ofNat j - k).toNat]'hqi = qs[(Int.ofNat j - k).toNat]'hi_qs :=
          (subsliceBytes_getElem q qStart n (Int.ofNat j - k).toNat hqBnd hi).symm
        have htb : t[tStart + j]'htj = ts[j]'hj_ts :=
          (subsliceBytes_getElem t tStart m j htBnd hj).symm
        simp only [hqb, htb]
        by_cases hmatch : (qs[(Int.ofNat j - k).toNat]'hi_qs == ts[j]'hj_ts) = true
        · simp only [hmatch, ↓reduceIte]
          exact ih (j + 1) (by omega)
        · have hmf : (qs[(Int.ofNat j - k).toNat]'hi_qs == ts[j]'hj_ts) = false :=
            Bool.eq_false_iff.mpr hmatch
          simp only [hmf, Bool.false_eq_true, ↓reduceIte]
      · have hni_qs : ¬((Int.ofNat j - k).toNat < qs.length) := by omega
        simp only [hi, ↓reduceIte, hni_qs, ↓reduceDIte]
    · simp only [hnn, ↓reduceIte]

private theorem wfMax_eq_some_or {a b : WfOff} {j : Nat} (h : WfOff.max a b = some j) :
    a = some j ∨ b = some j := by
  cases a with
  | none => exact Or.inr h
  | some ja =>
    cases b with
    | none => exact Or.inl h
    | some jb =>
      simp only [WfOff.max, Option.some.injEq] at h
      by_cases hab : ja ≤ jb
      · right; congr 1; omega
      · left; congr 1; omega

/-- Every offset `j` reached at score `s` satisfies `j ≤ ts.length + s`. -/
theorem wfStateAt_upper_bound (qs ts : List UInt8) (tx to te : Nat)
    (htx : 1 ≤ tx) (hte : 1 ≤ te) :
    ∀ (s : Nat) (k : Int),
      (∀ j, (wfStateAt qs ts tx to te htx hte s k).1 = some j → j ≤ ts.length + s) ∧
      (∀ j, (wfStateAt qs ts tx to te htx hte s k).2.1 = some j → j ≤ ts.length + s) ∧
      (∀ j, (wfStateAt qs ts tx to te htx hte s k).2.2 = some j → j ≤ ts.length + s) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro k
    cases s with
    | zero =>
      rw [wfStateAt_zero]
      by_cases hk0 : (k == 0) = true
      · simp only [hk0, ↓reduceIte]
        refine ⟨?_, ?_, ?_⟩
        · intro j hj
          injection hj with hjeq; subst j
          have hle := wfExtendLoop_le_max qs ts 0 0
          omega
        · intro _ h; cases h
        · intro _ h; cases h
      · simp [hk0]
    | succ s' =>
      rw [wfStateAt_succ]
      unfold wfStepAt
      dsimp only
      have hI : ∀ j,
          (let iOpen := if s' + 1 ≥ to + te then (wfStateAt qs ts tx to te htx hte (s' + 1 - (to + te)) (k + 1)).1 else none
           let iExt := if s' + 1 ≥ te then (wfStateAt qs ts tx to te htx hte (s' + 1 - te) (k + 1)).2.1 else none
           match WfOff.max iOpen iExt with
           | none => none
           | some jr => if 1 ≤ Int.ofNat jr - k then some jr else none) = some j →
          j ≤ ts.length + (s' + 1) := by
        dsimp only
        generalize hraw : WfOff.max _ _ = iv_raw
        cases iv_raw with
        | none => intro _ h; cases h
        | some jr =>
          intro j h
          by_cases hc : 1 ≤ Int.ofNat jr - k
          · simp only [hc, ↓reduceIte, Option.some.injEq] at h
            subst jr
            rcases wfMax_eq_some_or hraw with hOpen | hExt
            · by_cases hgeO : s' + 1 ≥ to + te
              · simp only [hgeO, ↓reduceIte] at hOpen
                have := (ih (s' + 1 - (to + te)) (by omega) (k + 1)).1 j hOpen; omega
              · simp only [hgeO, ↓reduceIte] at hOpen; cases hOpen
            · by_cases hgeE : s' + 1 ≥ te
              · simp only [hgeE, ↓reduceIte] at hExt
                have := (ih (s' + 1 - te) (by omega) (k + 1)).2.1 j hExt; omega
              · simp only [hgeE, ↓reduceIte] at hExt; cases hExt
          · simp only [hc, ↓reduceIte] at h; cases h
      have hD : ∀ j,
          (let dOpen := if s' + 1 ≥ to + te then WfOff.inc (wfStateAt qs ts tx to te htx hte (s' + 1 - (to + te)) (k - 1)).1 else none
           let dExt := if s' + 1 ≥ te then WfOff.inc (wfStateAt qs ts tx to te htx hte (s' + 1 - te) (k - 1)).2.2 else none
           match WfOff.max dOpen dExt with
           | none => none
           | some jr => if 0 ≤ Int.ofNat jr - k ∧ 1 ≤ jr then some jr else none) = some j →
          j ≤ ts.length + (s' + 1) := by
        dsimp only
        generalize hraw : WfOff.max _ _ = dv_raw
        cases dv_raw with
        | none => intro _ h; cases h
        | some jr =>
          intro j h
          by_cases hc : 0 ≤ Int.ofNat jr - k ∧ 1 ≤ jr
          · simp only [hc, and_self, ↓reduceIte, Option.some.injEq] at h
            subst jr
            rcases wfMax_eq_some_or hraw with hOpen | hExt
            · by_cases hgeO : s' + 1 ≥ to + te
              · simp only [hgeO, ↓reduceIte] at hOpen
                cases hm : (wfStateAt qs ts tx to te htx hte (s' + 1 - (to + te)) (k - 1)).1 with
                | none => rw [hm] at hOpen; cases hOpen
                | some jp =>
                  rw [hm] at hOpen; injection hOpen with hjp
                  have := (ih (s' + 1 - (to + te)) (by omega) (k - 1)).1 jp hm; omega
              · simp only [hgeO, ↓reduceIte] at hOpen; cases hOpen
            · by_cases hgeE : s' + 1 ≥ te
              · simp only [hgeE, ↓reduceIte] at hExt
                cases hd : (wfStateAt qs ts tx to te htx hte (s' + 1 - te) (k - 1)).2.2 with
                | none => rw [hd] at hExt; cases hExt
                | some jp =>
                  rw [hd] at hExt; injection hExt with hjp
                  have := (ih (s' + 1 - te) (by omega) (k - 1)).2.2 jp hd; omega
              · simp only [hgeE, ↓reduceIte] at hExt; cases hExt
          · simp only [hc, ↓reduceIte] at h; cases h
      refine ⟨?_, hI, hD⟩
      intro j hM
      revert hM
      generalize hm0 : WfOff.max (if s' + 1 ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s' + 1 - tx) k).1 else none) _ = m0v
      cases m0v with
      | none => intro h; cases h
      | some j0 =>
        dsimp only
        by_cases hc : 0 ≤ Int.ofNat j0 - k
        · simp only [hc, ↓reduceIte, Option.some.injEq]
          intro hjeq; subst j
          have hj0_le : j0 ≤ ts.length + (s' + 1) := by
            rcases wfMax_eq_some_or hm0 with hSub | hID
            · by_cases hgeS : s' + 1 ≥ tx
              · simp only [hgeS, ↓reduceIte] at hSub
                cases hm : (wfStateAt qs ts tx to te htx hte (s' + 1 - tx) k).1 with
                | none => rw [hm] at hSub; cases hSub
                | some jp =>
                  rw [hm] at hSub; injection hSub with hjp
                  have := (ih (s' + 1 - tx) (by omega) k).1 jp hm; omega
              · simp only [hgeS, ↓reduceIte] at hSub; cases hSub
            · rcases wfMax_eq_some_or hID with hIv | hDv
              · exact hI j0 hIv
              · exact hD j0 hDv
          have hext := wfExtendLoop_le_max qs ts k j0
          omega
        · simp only [hc, ↓reduceIte]; intro h; cases h

/-! ## 2. Exact `Int32` Sentinel Representation of `WfBand` (`wfaScoreSlice_certified`) -/

private def I32Represents (v : Int32) (o : WfOff) : Prop :=
  match o with
  | none   => v.toInt < 0
  | some j => 0 ≤ v.toInt ∧ v.toInt = Int.ofNat j

private theorem wfNull32_toInt : wfNull32.toInt = -1073741824 := rfl

private theorem i32_lt_zero_iff (v : Int32) : v < 0 ↔ v.toInt < 0 := by
  rw [Int32.lt_iff_toInt_lt]; rfl

private theorem i32_ge_zero_iff (v : Int32) : (v ≥ 0) ↔ 0 ≤ v.toInt := by
  rw [ge_iff_le, Int32.le_iff_toInt_le]; rfl

private theorem i32Rep_null : I32Represents wfNull32 none := by
  simp [I32Represents, wfNull32_toInt]

private theorem i32Rep_ofNat (j : Nat) (hj : j < 1073741824) :
    I32Represents (Int32.ofInt (Int.ofNat j)) (some j) := by
  unfold I32Represents
  simp only [Int.ofNat_eq_natCast]
  have h := i32_ofInt_toInt (↑j) (by omega) (by omega)
  exact ⟨by omega, h⟩

private theorem i32Rep_max {v1 v2 : Int32} {o1 o2 : WfOff}
    (h1 : I32Represents v1 o1) (h2 : I32Represents v2 o2) :
    I32Represents (nwMaxI32 v1 v2) (WfOff.max o1 o2) := by
  unfold nwMaxI32
  have hge_iff : (v1 ≥ v2) ↔ v2.toInt ≤ v1.toInt := by
    rw [ge_iff_le, Int32.le_iff_toInt_le]
  cases o1 with
  | none =>
    cases o2 with
    | none =>
      simp only [I32Represents, WfOff.max] at h1 h2 ⊢
      split <;> omega
    | some j2 =>
      simp only [I32Represents, WfOff.max] at h1 h2 ⊢
      have hnge : ¬(v1 ≥ v2) := by rw [hge_iff]; omega
      simp [hnge, h2]
  | some j1 =>
    cases o2 with
    | none =>
      simp only [I32Represents, WfOff.max] at h1 h2 ⊢
      have hge : v1 ≥ v2 := by rw [hge_iff]; omega
      simp [hge, h1]
    | some j2 =>
      simp only [I32Represents, WfOff.max] at h1 h2 ⊢
      by_cases hcmp : v1 ≥ v2
      · simp only [hcmp, ↓reduceIte]
        rw [hge_iff] at hcmp
        exact ⟨h1.1, by simp only [Int.ofNat_eq_natCast] at *; omega⟩
      · simp only [hcmp, ↓reduceIte]
        rw [hge_iff] at hcmp
        exact ⟨h2.1, by simp only [Int.ofNat_eq_natCast] at *; omega⟩

private theorem i32Rep_inc {v : Int32} {o : WfOff}
    (h : I32Represents v o) (hbnd : ∀ j, o = some j → j + 1 < 1073741824) :
    I32Represents (wfInc32 v) (WfOff.inc o) := by
  unfold wfInc32
  cases o with
  | none =>
    simp only [I32Represents] at h
    have hlt : v < 0 := (i32_lt_zero_iff v).mpr h
    simp only [hlt, ↓reduceIte, WfOff.inc]
    exact i32Rep_null
  | some j =>
    simp only [I32Represents] at h
    have hnlt : ¬(v < 0) := by rw [i32_lt_zero_iff]; omega
    simp only [hnlt, ↓reduceIte, WfOff.inc, I32Represents]
    have hj1 := hbnd j rfl
    simp only [Int.ofNat_eq_natCast] at h ⊢
    have hadd := i32_add_toInt v 1 (by change -1073741823 ≤ v.toInt + 1; omega)
                                   (by change v.toInt + 1 ≤ 1073741823; omega)
    change 0 ≤ (v + 1).toInt ∧ (v + 1).toInt = ↑(j + 1)
    have h1_int : (1 : Int32).toInt = 1 := rfl
    rw [hadd, h1_int, h.2]
    omega

private def BandMatches (qs ts : List UInt8) (tx to te : Nat)
    (htx : 1 ≤ tx) (hte : 1 ≤ te) (s : Nat) (b : WfBand) : Prop :=
  ∀ k : Int,
    I32Represents (wfBandGetM b k) (wfStateAt qs ts tx to te htx hte s k).1 ∧
    I32Represents (wfBandGetI b k) (wfStateAt qs ts tx to te htx hte s k).2.1 ∧
    I32Represents (wfBandGetD b k) (wfStateAt qs ts tx to te htx hte s k).2.2

private theorem wfBandGet_out_of_range (b : WfBand) (k : Int) (hOut : ¬(b.lo ≤ k ∧ k ≤ b.hi)) :
    wfBandGetM b k = wfNull32 ∧ wfBandGetI b k = wfNull32 ∧ wfBandGetD b k = wfNull32 := by
  have hcond : (b.lo ≤ k && k ≤ b.hi) = false := by
    by_cases h1 : b.lo ≤ k
    · have h2 : ¬(k ≤ b.hi) := fun h2 => hOut ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]
  unfold wfBandGetM wfBandGetI wfBandGetD
  simp [hcond]

private theorem wfBandEmpty_get (k : Int) :
    wfBandGetM wfBandEmpty k = wfNull32 ∧
    wfBandGetI wfBandEmpty k = wfNull32 ∧
    wfBandGetD wfBandEmpty k = wfNull32 :=
  wfBandGet_out_of_range wfBandEmpty k (by simp [wfBandEmpty]; omega)

private theorem bandMatches_out_none {qs ts : List UInt8} {tx to te : Nat}
    {htx : 1 ≤ tx} {hte : 1 ≤ te} {s : Nat} {b : WfBand}
    (hBM : BandMatches qs ts tx to te htx hte s b)
    (k : Int) (hOut : ¬(b.lo ≤ k ∧ k ≤ b.hi)) :
    wfStateAt qs ts tx to te htx hte s k = (none, none, none) := by
  rcases hBM k with ⟨hM, hI, hD⟩
  rcases wfBandGet_out_of_range b k hOut with ⟨eM, eI, eD⟩
  rw [eM] at hM; rw [eI] at hI; rw [eD] at hD
  rcases hSt : wfStateAt qs ts tx to te htx hte s k with ⟨om, oi, od⟩
  rw [hSt] at hM hI hD; dsimp only at hM hI hD
  have hm_n : om = none := by
    cases om with
    | none => rfl
    | some _ => simp [I32Represents, wfNull32_toInt] at hM
  have hi_n : oi = none := by
    cases oi with
    | none => rfl
    | some _ => simp [I32Represents, wfNull32_toInt] at hI
  have hd_n : od = none := by
    cases od with
    | none => rfl
    | some _ => simp [I32Represents, wfNull32_toInt] at hD
  rw [hm_n, hi_n, hd_n]

private theorem wfBandBoundsUnion_covers (b1 b2 b3 : WfBand) (k : Int) :
    match wfBandBoundsUnion b1 b2 b3 with
    | none =>
      ¬(b1.lo ≤ k ∧ k ≤ b1.hi) ∧
      ¬(b2.lo ≤ k + 1 ∧ k + 1 ≤ b2.hi) ∧ ¬(b2.lo ≤ k - 1 ∧ k - 1 ≤ b2.hi) ∧
      ¬(b3.lo ≤ k + 1 ∧ k + 1 ≤ b3.hi) ∧ ¬(b3.lo ≤ k - 1 ∧ k - 1 ≤ b3.hi)
    | some (lo, hi) =>
      ¬(lo ≤ k ∧ k ≤ hi) →
      ¬(b1.lo ≤ k ∧ k ≤ b1.hi) ∧
      ¬(b2.lo ≤ k + 1 ∧ k + 1 ≤ b2.hi) ∧ ¬(b2.lo ≤ k - 1 ∧ k - 1 ≤ b2.hi) ∧
      ¬(b3.lo ≤ k + 1 ∧ k + 1 ≤ b3.hi) ∧ ¬(b3.lo ≤ k - 1 ∧ k - 1 ≤ b3.hi) := by
  unfold wfBandBoundsUnion
  by_cases c1 : b1.lo ≤ b1.hi <;> by_cases c2 : b2.lo ≤ b2.hi <;> by_cases c3 : b3.lo ≤ b3.hi <;>
    simp only [c1, c2, c3, ↓reduceIte]
  · intro hOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro hOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro hOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro hOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro hOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro hOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · intro hOut
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

private theorem wfTrimLoLoop_spec (mA iA dA : Array Int32) (idx span : Nat)
    (hmSz : mA.size = span) (hiSz : iA.size = span) (hdSz : dA.size = span)
    (hIdx : idx ≤ span)
    (hPrev : ∀ r (_hrSpan : r < span), r < idx →
      (mA[r]'(by omega)).toInt < 0 ∧ (iA[r]'(by omega)).toInt < 0 ∧ (dA[r]'(by omega)).toInt < 0) :
    let tLo := wfTrimLoLoop mA iA dA idx span
    tLo ≤ span ∧
    (∀ r (_hrSpan : r < span), r < tLo →
      (mA[r]'(by omega)).toInt < 0 ∧ (iA[r]'(by omega)).toInt < 0 ∧ (dA[r]'(by omega)).toInt < 0) ∧
    (∀ (htLo : tLo < span),
      ¬((mA[tLo]'(by omega)).toInt < 0 ∧ (iA[tLo]'(by omega)).toInt < 0 ∧ (dA[tLo]'(by omega)).toInt < 0)) := by
  induction hrem : span - idx generalizing idx with
  | zero =>
    have hieq : idx = span := by omega
    rw [hieq] at hPrev ⊢
    dsimp only
    unfold wfTrimLoLoop
    have hnlt : ¬(span < span) := by omega
    simp only [hnlt, ↓reduceIte]
    exact ⟨Nat.le_refl _, hPrev, fun hlt => False.elim hlt⟩
  | succ rem ih =>
    have hlt : idx < span := by omega
    have h1 : idx < mA.size := by omega
    have h2 : idx < iA.size := by omega
    have h3 : idx < dA.size := by omega
    dsimp only
    unfold wfTrimLoLoop
    simp only [hlt, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
    by_cases hall : ((mA[idx]'h1 < 0 && iA[idx]'h2 < 0) && dA[idx]'h3 < 0) = true
    · simp only [hall, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, i32_lt_zero_iff] at hall
      exact ih (idx + 1) (by omega) (fun r hrSpan hr => by
        by_cases hri : r < idx
        · exact hPrev r hrSpan hri
        · have hreq : r = idx := by omega
          subst r; exact ⟨hall.1.1, hall.1.2, hall.2⟩) (by omega)
    · have hallf : ((mA[idx]'h1 < 0 && iA[idx]'h2 < 0) && dA[idx]'h3 < 0) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [hallf, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by omega, hPrev, fun _ hAllNeg => hall ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq, i32_lt_zero_iff]
      exact ⟨⟨hAllNeg.1, hAllNeg.2.1⟩, hAllNeg.2.2⟩

private theorem wfTrimHiLoop_spec (mA iA dA : Array Int32) (span rem : Nat)
    (hmSz : mA.size = span) (hiSz : iA.size = span) (hdSz : dA.size = span)
    (hrem_le : rem ≤ span)
    (hAfter : ∀ r (_h1 : rem ≤ r) (_h2 : r < span),
      (mA[r]'(by omega)).toInt < 0 ∧ (iA[r]'(by omega)).toInt < 0 ∧ (dA[r]'(by omega)).toInt < 0) :
    let tHi := wfTrimHiLoop mA iA dA rem
    tHi ≤ rem ∧
    (∀ r (_h1 : tHi ≤ r) (_h2 : r < span),
      (mA[r]'(by omega)).toInt < 0 ∧ (iA[r]'(by omega)).toInt < 0 ∧ (dA[r]'(by omega)).toInt < 0) := by
  induction rem with
  | zero =>
    unfold wfTrimHiLoop
    exact ⟨Nat.le_refl _, hAfter⟩
  | succ r ih =>
    have h1 : r < mA.size := by omega
    have h2 : r < iA.size := by omega
    have h3 : r < dA.size := by omega
    unfold wfTrimHiLoop
    simp only [h1, h2, h3, ↓reduceDIte]
    by_cases hall : ((mA[r]'h1 < 0 && iA[r]'h2 < 0) && dA[r]'h3 < 0) = true
    · simp only [hall, ↓reduceIte]
      simp only [Bool.and_eq_true, decide_eq_true_eq, i32_lt_zero_iff] at hall
      rcases ih (by omega) (fun u hu1 hu2 => by
        by_cases hur : u = r
        · subst u; exact ⟨hall.1.1, hall.1.2, hall.2⟩
        · exact hAfter u (by omega) hu2) with ⟨hle, hAft⟩
      exact ⟨by omega, hAft⟩
    · have hallf : ((mA[r]'h1 < 0 && iA[r]'h2 < 0) && dA[r]'h3 < 0) = false :=
        Bool.eq_false_iff.mpr hall
      simp only [hallf, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Nat.le_refl _, hAfter⟩

private theorem wfStepBand_matches (q : ByteArray) (qStart n : Nat)
    (t : ByteArray) (tStart m : Nat)
    (hqBnd : qStart + n ≤ q.size) (htBnd : tStart + m ≤ t.size)
    (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te)
    (s' : Nat) (hBound30 : m + (s' + 1) < 1073741824)
    (hist : Array WfBand) (hHistSz : hist.size = s' + 1)
    (hHist : ∀ r (hr : r < s' + 1),
      BandMatches (subsliceBytes q qStart n) (subsliceBytes t tStart m)
        tx to te htx hte r (hist[r]'(by omega))) :
    BandMatches (subsliceBytes q qStart n) (subsliceBytes t tStart m)
      tx to te htx hte (s' + 1)
      (wfStepBand q qStart n t tStart m false false tx to te (s' + 1) hist) := by
  let qs := subsliceBytes q qStart n
  let ts := subsliceBytes t tStart m
  have hts_len : ts.length = m := subsliceBytes_length t tStart m htBnd
  let sc := s' + 1
  unfold wfStepBand
  let bSub := if sc ≥ tx then (if h : sc - tx < hist.size then hist[sc - tx]'h else wfBandEmpty) else wfBandEmpty
  let bOE  := if sc ≥ to + te then (if h : sc - (to + te) < hist.size then hist[sc - (to + te)]'h else wfBandEmpty) else wfBandEmpty
  let bE   := if sc ≥ te then (if h : sc - te < hist.size then hist[sc - te]'h else wfBandEmpty) else wfBandEmpty
  -- Helper characterization of each cell `k` computed from `(bSub, bOE, bE)`
  have hCellAt : ∀ k : Int,
      let iOpen32 := wfBandGetM bOE (k + 1)
      let iExt32  := wfBandGetI bE (k + 1)
      let iv32    := nwMaxI32 iOpen32 iExt32
      let dOpen32 := wfInc32 (wfBandGetM bOE (k - 1))
      let dExt32  := wfInc32 (wfBandGetD bE (k - 1))
      let dv32    := nwMaxI32 dOpen32 dExt32
      let mSub32  := wfInc32 (wfBandGetM bSub k)
      let m0_32   := nwMaxI32 mSub32 (nwMaxI32 iv32 dv32)
      let mv32 : Int32 :=
        if m0_32 ≥ 0 && 0 ≤ m0_32.toInt - k then
          Int32.ofInt (Int.ofNat (wfSliceExtendFwd q qStart n t tStart m k m0_32.toInt.toNat))
        else wfNull32
      I32Represents mv32 (wfStateAt qs ts tx to te htx hte sc k).1 ∧
      I32Represents iv32 (wfStateAt qs ts tx to te htx hte sc k).2.1 ∧
      I32Represents dv32 (wfStateAt qs ts tx to te htx hte sc k).2.2 := by
    intro k
    dsimp only
    -- 1. Prove representations of `iOpen32`, `iExt32`, `dOpen32`, `dExt32`, `mSub32`
    have hiOpenRep : I32Represents (wfBandGetM bOE (k + 1))
        (if sc ≥ to + te then (wfStateAt qs ts tx to te htx hte (sc - (to + te)) (k + 1)).1 else none) := by
      dsimp only [bOE]
      by_cases hge : sc ≥ to + te
      · have hlt : sc - (to + te) < hist.size := by dsimp only [sc]; omega
        simp only [hge, hlt, ↓reduceIte, ↓reduceDIte]
        exact (hHist (sc - (to + te)) (by dsimp only [sc]; omega) (k + 1)).1
      · simp only [hge, ↓reduceIte, (wfBandEmpty_get (k + 1)).1]; exact i32Rep_null
    have hiExtRep : I32Represents (wfBandGetI bE (k + 1))
        (if sc ≥ te then (wfStateAt qs ts tx to te htx hte (sc - te) (k + 1)).2.1 else none) := by
      dsimp only [bE]
      by_cases hge : sc ≥ te
      · have hlt : sc - te < hist.size := by dsimp only [sc]; omega
        simp only [hge, hlt, ↓reduceIte, ↓reduceDIte]
        exact (hHist (sc - te) (by dsimp only [sc]; omega) (k + 1)).2.1
      · simp only [hge, ↓reduceIte, (wfBandEmpty_get (k + 1)).2.1]; exact i32Rep_null
    have hdOpenBase : I32Represents (wfBandGetM bOE (k - 1))
        (if sc ≥ to + te then (wfStateAt qs ts tx to te htx hte (sc - (to + te)) (k - 1)).1 else none) := by
      dsimp only [bOE]
      by_cases hge : sc ≥ to + te
      · have hlt : sc - (to + te) < hist.size := by dsimp only [sc]; omega
        simp only [hge, hlt, ↓reduceIte, ↓reduceDIte]
        exact (hHist (sc - (to + te)) (by dsimp only [sc]; omega) (k - 1)).1
      · simp only [hge, ↓reduceIte, (wfBandEmpty_get (k - 1)).1]; exact i32Rep_null
    have hdOpenRep : I32Represents (wfInc32 (wfBandGetM bOE (k - 1)))
        (if sc ≥ to + te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sc - (to + te)) (k - 1)).1 else none) := by
      by_cases hge : sc ≥ to + te
      · simp only [hge, ↓reduceIte] at hdOpenBase ⊢
        refine i32Rep_inc hdOpenBase (fun jp hjp => ?_)
        have hub := (wfStateAt_upper_bound qs ts tx to te htx hte (sc - (to + te)) (k - 1)).1 jp hjp
        rw [hts_len] at hub; dsimp only [sc] at *; omega
      · simp only [hge, ↓reduceIte] at hdOpenBase ⊢
        simpa [WfOff.inc] using i32Rep_inc hdOpenBase (fun _ h => by cases h)
    have hdExtBase : I32Represents (wfBandGetD bE (k - 1))
        (if sc ≥ te then (wfStateAt qs ts tx to te htx hte (sc - te) (k - 1)).2.2 else none) := by
      dsimp only [bE]
      by_cases hge : sc ≥ te
      · have hlt : sc - te < hist.size := by dsimp only [sc]; omega
        simp only [hge, hlt, ↓reduceIte, ↓reduceDIte]
        exact (hHist (sc - te) (by dsimp only [sc]; omega) (k - 1)).2.2
      · simp only [hge, ↓reduceIte, (wfBandEmpty_get (k - 1)).2.2]; exact i32Rep_null
    have hdExtRep : I32Represents (wfInc32 (wfBandGetD bE (k - 1)))
        (if sc ≥ te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sc - te) (k - 1)).2.2 else none) := by
      by_cases hge : sc ≥ te
      · simp only [hge, ↓reduceIte] at hdExtBase ⊢
        refine i32Rep_inc hdExtBase (fun jp hjp => ?_)
        have hub := (wfStateAt_upper_bound qs ts tx to te htx hte (sc - te) (k - 1)).2.2 jp hjp
        rw [hts_len] at hub; dsimp only [sc] at *; omega
      · simp only [hge, ↓reduceIte] at hdExtBase ⊢
        simpa [WfOff.inc] using i32Rep_inc hdExtBase (fun _ h => by cases h)
    have hmSubBase : I32Represents (wfBandGetM bSub k)
        (if sc ≥ tx then (wfStateAt qs ts tx to te htx hte (sc - tx) k).1 else none) := by
      dsimp only [bSub]
      by_cases hge : sc ≥ tx
      · have hlt : sc - tx < hist.size := by dsimp only [sc]; omega
        simp only [hge, hlt, ↓reduceIte, ↓reduceDIte]
        exact (hHist (sc - tx) (by dsimp only [sc]; omega) k).1
      · simp only [hge, ↓reduceIte, (wfBandEmpty_get k).1]; exact i32Rep_null
    have hmSubRep : I32Represents (wfInc32 (wfBandGetM bSub k))
        (if sc ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (sc - tx) k).1 else none) := by
      by_cases hge : sc ≥ tx
      · simp only [hge, ↓reduceIte] at hmSubBase ⊢
        refine i32Rep_inc hmSubBase (fun jp hjp => ?_)
        have hub := (wfStateAt_upper_bound qs ts tx to te htx hte (sc - tx) k).1 jp hjp
        rw [hts_len] at hub; dsimp only [sc] at *; omega
      · simp only [hge, ↓reduceIte] at hmSubBase ⊢
        simpa [WfOff.inc] using i32Rep_inc hmSubBase (fun _ h => by cases h)
    -- 2. Establish `iv` and `dv` guard automaticity from `wfStateAt_sound`
    have hivRaw := i32Rep_max hiOpenRep hiExtRep
    have hdvRaw := i32Rep_max hdOpenRep hdExtRep
    have hI_eq : (wfStateAt qs ts tx to te htx hte sc k).2.1 =
        WfOff.max
          (if sc ≥ to + te then (wfStateAt qs ts tx to te htx hte (sc - (to + te)) (k + 1)).1 else none)
          (if sc ≥ te then (wfStateAt qs ts tx to te htx hte (sc - te) (k + 1)).2.1 else none) := by
      dsimp only [sc]; rw [wfStateAt_succ]; unfold wfStepAt; dsimp only
      generalize hraw : WfOff.max _ _ = iv_r
      cases iv_r with
      | none => rfl
      | some jr =>
        have hge1 : 1 ≤ Int.ofNat jr - k := by
          rcases wfMax_eq_some_or hraw with hO | hE
          · by_cases hgeO : s' + 1 ≥ to + te
            · simp only [hgeO, ↓reduceIte] at hO
              have hs := ((wfStateAt_sound qs ts tx to te htx hte (s' + 1 - (to + te)) (k + 1)).1 jr hO).1
              simp only [Int.ofNat_eq_natCast] at hs ⊢; omega
            · simp only [hgeO, ↓reduceIte] at hO; cases hO
          · by_cases hgeE : s' + 1 ≥ te
            · simp only [hgeE, ↓reduceIte] at hE
              have hs := ((wfStateAt_sound qs ts tx to te htx hte (s' + 1 - te) (k + 1)).2.1 jr hE).1
              simp only [Int.ofNat_eq_natCast] at hs ⊢; omega
            · simp only [hgeE, ↓reduceIte] at hE; cases hE
        simp only [hge1, ↓reduceIte]
    have hD_eq : (wfStateAt qs ts tx to te htx hte sc k).2.2 =
        WfOff.max
          (if sc ≥ to + te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sc - (to + te)) (k - 1)).1 else none)
          (if sc ≥ te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sc - te) (k - 1)).2.2 else none) := by
      dsimp only [sc]; rw [wfStateAt_succ]; unfold wfStepAt; dsimp only
      generalize hraw : WfOff.max _ _ = dv_r
      cases dv_r with
      | none => rfl
      | some jr =>
        have hcond : 0 ≤ Int.ofNat jr - k ∧ 1 ≤ jr := by
          rcases wfMax_eq_some_or hraw with hO | hE
          · by_cases hgeO : s' + 1 ≥ to + te
            · simp only [hgeO, ↓reduceIte] at hO
              cases hm : (wfStateAt qs ts tx to te htx hte (s' + 1 - (to + te)) (k - 1)).1 with
              | none => rw [hm] at hO; cases hO
              | some jp =>
                rw [hm] at hO; injection hO with hjp; subst jr
                have hs := ((wfStateAt_sound qs ts tx to te htx hte (s' + 1 - (to + te)) (k - 1)).1 jp hm).1
                simp only [Int.ofNat_eq_natCast] at hs ⊢; omega
            · simp only [hgeO, ↓reduceIte] at hO; cases hO
          · by_cases hgeE : s' + 1 ≥ te
            · simp only [hgeE, ↓reduceIte] at hE
              cases hd : (wfStateAt qs ts tx to te htx hte (s' + 1 - te) (k - 1)).2.2 with
              | none => rw [hd] at hE; cases hE
              | some jp =>
                rw [hd] at hE; injection hE with hjp; subst jr
                have hs := ((wfStateAt_sound qs ts tx to te htx hte (s' + 1 - te) (k - 1)).2.2 jp hd).1
                simp only [Int.ofNat_eq_natCast] at hs ⊢; omega
            · simp only [hgeE, ↓reduceIte] at hE; cases hE
        simp only [hcond, and_self, ↓reduceIte]
    rw [← hI_eq] at hivRaw
    rw [← hD_eq] at hdvRaw
    have hm0Rep := i32Rep_max hmSubRep (i32Rep_max hivRaw hdvRaw)
    -- 3. Establish `mv` representation
    refine ⟨?_, hivRaw, hdvRaw⟩
    generalize hm0_32_eq : nwMaxI32 (wfInc32 (wfBandGetM bSub k))
      (nwMaxI32 (nwMaxI32 (wfBandGetM bOE (k + 1)) (wfBandGetI bE (k + 1)))
                (nwMaxI32 (wfInc32 (wfBandGetM bOE (k - 1))) (wfInc32 (wfBandGetD bE (k - 1))))) = m0_32 at hm0Rep ⊢
    have hM_eq : (wfStateAt qs ts tx to te htx hte sc k).1 =
        (match WfOff.max (if sc ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (sc - tx) k).1 else none)
                 (WfOff.max (wfStateAt qs ts tx to te htx hte sc k).2.1
                            (wfStateAt qs ts tx to te htx hte sc k).2.2) with
         | none => none
         | some j0 => if 0 ≤ Int.ofNat j0 - k then some (wfExtendLoop qs ts k j0) else none) := by
      dsimp only [sc]
      rw [wfStateAt_succ_M]
      rfl
    rw [hM_eq]
    cases hm0_off : WfOff.max (if sc ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (sc - tx) k).1 else none)
                      (WfOff.max (wfStateAt qs ts tx to te htx hte sc k).2.1
                                 (wfStateAt qs ts tx to te htx hte sc k).2.2) with
    | none =>
      rw [hm0_off] at hm0Rep
      simp only [I32Represents] at hm0Rep
      have hcond : (m0_32 ≥ 0 && decide (0 ≤ m0_32.toInt - k)) = false := by
        simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, i32_ge_zero_iff]
        left; omega
      change I32Represents (if (m0_32 ≥ 0 && decide (0 ≤ m0_32.toInt - k)) = true then _ else wfNull32) none
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      exact i32Rep_null
    | some j0 =>
      rw [hm0_off] at hm0Rep
      simp only [I32Represents] at hm0Rep
      have htoNat : m0_32.toInt.toNat = j0 := by rw [hm0Rep.2]; rfl
      by_cases hnn : 0 ≤ Int.ofNat j0 - k
      · have hcond : (m0_32 ≥ 0 && decide (0 ≤ m0_32.toInt - k)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq, i32_ge_zero_iff]
          exact ⟨hm0Rep.1, by rw [hm0Rep.2]; exact hnn⟩
        change I32Represents
          (if (m0_32 ≥ 0 && decide (0 ≤ m0_32.toInt - k)) = true then
            Int32.ofInt (Int.ofNat (wfSliceExtendFwd q qStart n t tStart m k m0_32.toInt.toNat))
           else wfNull32)
          (if 0 ≤ Int.ofNat j0 - k then some (wfExtendLoop qs ts k j0) else none)
        simp only [hcond, hnn, ↓reduceIte]
        rw [htoNat, wfSliceExtendFwd_eq_ref q qStart n t tStart m hqBnd htBnd k j0]
        -- Bound `wfExtendLoop qs ts k j0 < 1073741824`
        have hj0_ub : j0 ≤ m + sc := by
          rcases wfMax_eq_some_or hm0_off with hSub | hID
          · by_cases hgeS : sc ≥ tx
            · simp only [hgeS, ↓reduceIte] at hSub
              cases hm : (wfStateAt qs ts tx to te htx hte (sc - tx) k).1 with
              | none => rw [hm] at hSub; cases hSub
              | some jp =>
                rw [hm] at hSub; injection hSub with hjp
                have hub := (wfStateAt_upper_bound qs ts tx to te htx hte (sc - tx) k).1 jp hm
                rw [hts_len] at hub; dsimp only [sc] at *; omega
            · simp only [hgeS, ↓reduceIte] at hSub; cases hSub
          · rcases wfMax_eq_some_or hID with hIv | hDv
            · have hub := (wfStateAt_upper_bound qs ts tx to te htx hte sc k).2.1 j0 hIv
              rw [hts_len] at hub; exact hub
            · have hub := (wfStateAt_upper_bound qs ts tx to te htx hte sc k).2.2 j0 hDv
              rw [hts_len] at hub; exact hub
        have hext_ub := wfExtendLoop_le_max qs ts k j0
        rw [hts_len] at hext_ub
        dsimp only [qs, ts, sc] at hext_ub hj0_ub ⊢
        exact i32Rep_ofNat _ (by omega)
      · have hcond : (m0_32 ≥ 0 && decide (0 ≤ m0_32.toInt - k)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
          right; rw [hm0Rep.2]; exact hnn
        change I32Represents
          (if (m0_32 ≥ 0 && decide (0 ≤ m0_32.toInt - k)) = true then _ else wfNull32)
          (if 0 ≤ Int.ofNat j0 - k then _ else none)
        simp only [hcond, Bool.false_eq_true, hnn, ↓reduceIte]
        exact i32Rep_null
  -- Helper proving `wfStateAt ... sc k = (none, none, none)` whenever `(bSub, bOE, bE)` are out of range!
  have hOutNone : ∀ k : Int,
      ¬(bSub.lo ≤ k ∧ k ≤ bSub.hi) →
      ¬(bOE.lo ≤ k + 1 ∧ k + 1 ≤ bOE.hi) → ¬(bOE.lo ≤ k - 1 ∧ k - 1 ≤ bOE.hi) →
      ¬(bE.lo ≤ k + 1 ∧ k + 1 ≤ bE.hi) → ¬(bE.lo ≤ k - 1 ∧ k - 1 ≤ bE.hi) →
      wfStateAt qs ts tx to te htx hte sc k = (none, none, none) := by
    intro k o1 o2 o3 o4 o5
    rcases hCellAt k with ⟨hM, hI, hD⟩
    have eSub := (wfBandGet_out_of_range bSub k o1).1
    have eOE1 := (wfBandGet_out_of_range bOE (k + 1) o2).1
    have eOE2 := (wfBandGet_out_of_range bOE (k - 1) o3).1
    have eE1  := (wfBandGet_out_of_range bE (k + 1) o4).2.1
    have eE2  := (wfBandGet_out_of_range bE (k - 1) o5).2.2
    rw [eSub, eOE1, eOE2, eE1, eE2] at hM
    rw [eOE1, eE1] at hI
    rw [eOE2, eE2] at hD
    have hnull_inc : wfInc32 wfNull32 = wfNull32 := by decide
    have hnull_max : nwMaxI32 wfNull32 wfNull32 = wfNull32 := by decide
    have hnull_ge : (wfNull32 ≥ 0) = false := by decide
    simp only [hnull_inc, hnull_max, hnull_ge, Bool.false_eq_true] at hM hI hD
    rcases hSt : wfStateAt qs ts tx to te htx hte sc k with ⟨om, oi, od⟩
    rw [hSt] at hM hI hD; dsimp only at hM hI hD
    have hm_n : om = none := by cases om <;> simp [I32Represents, wfNull32_toInt] at hM ⊢
    have hi_n : oi = none := by cases oi <;> simp [I32Represents, wfNull32_toInt] at hI ⊢
    have hd_n : od = none := by cases od <;> simp [I32Represents, wfNull32_toInt] at hD ⊢
    rw [hm_n, hi_n, hd_n]
  -- Now split on `wfBandBoundsUnion bSub bOE bE`
  have hCov := wfBandBoundsUnion_covers bSub bOE bE
  change BandMatches qs ts tx to te htx hte sc
    (match wfBandBoundsUnion bSub bOE bE with
     | none => wfBandEmpty
     | some (rawLo, rawHi) =>
       let lo := if false = true then max (-(Int.ofNat n)) rawLo else rawLo
       let hi := if false = true then min (Int.ofNat m) rawHi else rawHi
       if lo > hi then wfBandEmpty
       else
         let span := (hi - lo + 1).toNat
         wfBuildBandLoop q qStart n t tStart m false bSub bOE bE lo span 0
           (Array.mkEmpty span) (Array.mkEmpty span) (Array.mkEmpty span))
  cases hU : wfBandBoundsUnion bSub bOE bE with
  | none =>
    dsimp only
    intro k
    have hc := hCov k; rw [hU] at hc
    have hst := hOutNone k hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hc.2.2.2.2
    rw [hst]
    rcases wfBandEmpty_get k with ⟨eM, eI, eD⟩
    rw [eM, eI, eD]
    exact ⟨i32Rep_null, i32Rep_null, i32Rep_null⟩
  | some bounds =>
    rcases bounds with ⟨lo, hi⟩
    simp only [Bool.false_eq_true, ↓reduceIte, gt_iff_lt]
    by_cases hgt : hi < lo
    · simp only [hgt, ↓reduceIte]
      intro k
      have hc := hCov k; rw [hU] at hc
      have hout : ¬(lo ≤ k ∧ k ≤ hi) := by omega
      rcases hc hout with ⟨o1, o2, o3, o4, o5⟩
      rw [hOutNone k o1 o2 o3 o4 o5]
      rcases wfBandEmpty_get k with ⟨eM, eI, eD⟩
      rw [eM, eI, eD]
      exact ⟨i32Rep_null, i32Rep_null, i32Rep_null⟩
    · simp only [hgt, ↓reduceIte]
      let span := (hi - lo + 1).toNat
      have hspan_pos : 1 ≤ span := by dsimp only [span]; omega
      have hhi_eq : lo + Int.ofNat span - 1 = hi := by
        dsimp only [span]; simp only [Int.ofNat_eq_natCast]; omega
      -- Prove `wfBuildBandLoop` builds arrays matching `hCellAt (lo + idx)` for `0 ≤ idx < span`
      have hBuild : ∀ (rem idx : Nat) (_hidx : idx ≤ span) (_hrem : span - idx = rem)
          (mA iA dA : Array Int32)
          (hmSz : mA.size = idx) (hiSz : iA.size = idx) (hdSz : dA.size = idx)
          (hPrev : ∀ r (hr : r < idx),
            I32Represents (mA[r]'(by omega)) (wfStateAt qs ts tx to te htx hte sc (lo + Int.ofNat r)).1 ∧
            I32Represents (iA[r]'(by omega)) (wfStateAt qs ts tx to te htx hte sc (lo + Int.ofNat r)).2.1 ∧
            I32Represents (dA[r]'(by omega)) (wfStateAt qs ts tx to te htx hte sc (lo + Int.ofNat r)).2.2),
          BandMatches qs ts tx to te htx hte sc
            (wfBuildBandLoop q qStart n t tStart m false bSub bOE bE lo span idx mA iA dA) := by
        intro rem
        induction rem with
        | zero =>
          intro idx hidx hrem mA iA dA hmSz hiSz hdSz hPrev
          have hieq : idx = span := by omega
          cases hieq
          unfold wfBuildBandLoop
          have hnlt : ¬(span < span) := by omega
          simp only [hnlt, ↓reduceIte]
          rcases wfTrimLoLoop_spec mA iA dA 0 span hmSz hiSz hdSz (Nat.zero_le _) (fun _ _ hr => by omega) with
            ⟨htLo_le, htLo_neg, htLo_nonneg⟩
          let tLo := wfTrimLoLoop mA iA dA 0 span
          by_cases hAllEmpty : wfTrimLoLoop mA iA dA 0 span ≥ span
          · simp only [hAllEmpty, ↓reduceIte]
            intro k
            rcases wfBandEmpty_get k with ⟨eM, eI, eD⟩
            rw [eM, eI, eD]
            by_cases hin : lo ≤ k ∧ k ≤ hi
            · let r := (k - lo).toNat
              have hr_lt : r < span := by dsimp only [r, span]; omega
              have hk_r : lo + Int.ofNat r = k := by
                dsimp only [r]; simp only [Int.ofNat_eq_natCast]; omega
              rcases htLo_neg r hr_lt (by omega) with ⟨nm, ni, nd⟩
              rcases hPrev r hr_lt with ⟨rm, ri, rd⟩
              rw [hk_r] at rm ri rd
              rcases hSt : wfStateAt qs ts tx to te htx hte sc k with ⟨om, oi, od⟩
              rw [hSt] at rm ri rd; dsimp only at rm ri rd
              have em : om = none := by cases om <;> simp only [I32Represents] at rm <;> first | rfl | omega
              have ei : oi = none := by cases oi <;> simp only [I32Represents] at ri <;> first | rfl | omega
              have ed : od = none := by cases od <;> simp only [I32Represents] at rd <;> first | rfl | omega
              rw [em, ei, ed]
              exact ⟨i32Rep_null, i32Rep_null, i32Rep_null⟩
            · have hc := (hCov k)
              rw [hU] at hc
              rcases hc hin with ⟨o1, o2, o3, o4, o5⟩
              rw [hOutNone k o1 o2 o3 o4 o5]
              exact ⟨i32Rep_null, i32Rep_null, i32Rep_null⟩
          · simp only [hAllEmpty, ↓reduceIte]
            have htLo_lt : tLo < span := by omega
            rcases wfTrimHiLoop_spec mA iA dA span span hmSz hiSz hdSz (Nat.le_refl _) (fun _ h1 h2 => by omega) with
              ⟨htHi_le, htHi_neg⟩
            let tHi := wfTrimHiLoop mA iA dA span
            have htLo_lt_tHi : tLo < tHi := by
              by_cases hle : tHi ≤ tLo
              · exact False.elim (htLo_nonneg htLo_lt (htHi_neg tLo hle htLo_lt))
              · omega
            -- Unified characterization of trimmed band (whether full `[0..span]` or `extract tLo tHi`)
            have hTrimmed : BandMatches qs ts tx to te htx hte sc
                { lo := lo + Int.ofNat tLo
                  hi := lo + Int.ofNat tHi - 1
                  mArr := mA.extract tLo tHi
                  iArr := iA.extract tLo tHi
                  dArr := dA.extract tLo tHi } := by
              intro k
              by_cases hinSpan : lo ≤ k ∧ k ≤ hi
              · let r := (k - lo).toNat
                have hr_lt : r < span := by dsimp only [r, span]; omega
                have hk_r : lo + Int.ofNat r = k := by
                  dsimp only [r]; simp only [Int.ofNat_eq_natCast]; omega
                rcases hPrev r hr_lt with ⟨rm, ri, rd⟩
                rw [hk_r] at rm ri rd
                by_cases hinTrim : tLo ≤ r ∧ r < tHi
                · have hcond : (lo + Int.ofNat tLo ≤ k && k ≤ lo + Int.ofNat tHi - 1) = true := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq]
                    simp only [Int.ofNat_eq_natCast] at hk_r ⊢; omega
                  have hidx_eq : (k - (lo + Int.ofNat tLo)).toNat = r - tLo := by
                    simp only [Int.ofNat_eq_natCast] at hk_r ⊢; omega
                  have hmExSz : (mA.extract tLo tHi).size = tHi - tLo := by simp [hmSz]; omega
                  have hiExSz : (iA.extract tLo tHi).size = tHi - tLo := by simp [hiSz]; omega
                  have hdExSz : (dA.extract tLo tHi).size = tHi - tLo := by simp [hdSz]; omega
                  have hltM : (k - (lo + Int.ofNat tLo)).toNat < (mA.extract tLo tHi).size := by omega
                  have hltI : (k - (lo + Int.ofNat tLo)).toNat < (iA.extract tLo tHi).size := by omega
                  have hltD : (k - (lo + Int.ofNat tLo)).toNat < (dA.extract tLo tHi).size := by omega
                  unfold wfBandGetM wfBandGetI wfBandGetD
                  simp only [hcond, ↓reduceIte, hltM, hltI, hltD, ↓reduceDIte]
                  have hgM : (mA.extract tLo tHi)[(k - (lo + Int.ofNat tLo)).toNat]'hltM = mA[r]'(by omega) := by
                    rw [Array.getElem_extract]; congr 1; omega
                  have hgI : (iA.extract tLo tHi)[(k - (lo + Int.ofNat tLo)).toNat]'hltI = iA[r]'(by omega) := by
                    rw [Array.getElem_extract]; congr 1; omega
                  have hgD : (dA.extract tLo tHi)[(k - (lo + Int.ofNat tLo)).toNat]'hltD = dA[r]'(by omega) := by
                    rw [Array.getElem_extract]; congr 1; omega
                  rw [hgM, hgI, hgD]
                  exact ⟨rm, ri, rd⟩
                · -- Trimmed leading or trailing empty cell (`r < tLo` or `tHi ≤ r`)!
                  have hAllNeg : (mA[r]'(by omega)).toInt < 0 ∧ (iA[r]'(by omega)).toInt < 0 ∧ (dA[r]'(by omega)).toInt < 0 := by
                    by_cases hr_lo : r < tLo
                    · exact htLo_neg r hr_lt hr_lo
                    · exact htHi_neg r (by omega) hr_lt
                  have hOutTrim : ¬(lo + Int.ofNat tLo ≤ k ∧ k ≤ lo + Int.ofNat tHi - 1) := by
                    simp only [Int.ofNat_eq_natCast] at hk_r ⊢; omega
                  rcases wfBandGet_out_of_range
                    { lo := lo + Int.ofNat tLo, hi := lo + Int.ofNat tHi - 1,
                      mArr := mA.extract tLo tHi, iArr := iA.extract tLo tHi, dArr := dA.extract tLo tHi }
                    k hOutTrim with ⟨eM, eI, eD⟩
                  rw [eM, eI, eD]
                  rcases hSt : wfStateAt qs ts tx to te htx hte sc k with ⟨om, oi, od⟩
                  rw [hSt] at rm ri rd; dsimp only at rm ri rd
                  have em : om = none := by cases om <;> simp only [I32Represents] at rm <;> first | rfl | omega
                  have ei : oi = none := by cases oi <;> simp only [I32Represents] at ri <;> first | rfl | omega
                  have ed : od = none := by cases od <;> simp only [I32Represents] at rd <;> first | rfl | omega
                  rw [em, ei, ed]
                  exact ⟨i32Rep_null, i32Rep_null, i32Rep_null⟩
              · -- Outside `[lo .. hi]` (hence also outside `[lo + tLo .. lo + tHi - 1]`)
                have hOutTrim : ¬(lo + Int.ofNat tLo ≤ k ∧ k ≤ lo + Int.ofNat tHi - 1) := by
                  simp only [Int.ofNat_eq_natCast] at hhi_eq ⊢; omega
                rcases wfBandGet_out_of_range
                  { lo := lo + Int.ofNat tLo, hi := lo + Int.ofNat tHi - 1,
                    mArr := mA.extract tLo tHi, iArr := iA.extract tLo tHi, dArr := dA.extract tLo tHi }
                  k hOutTrim with ⟨eM, eI, eD⟩
                rw [eM, eI, eD]
                have hc := hCov k; rw [hU] at hc
                rcases hc hinSpan with ⟨o1, o2, o3, o4, o5⟩
                rw [hOutNone k o1 o2 o3 o4 o5]
                exact ⟨i32Rep_null, i32Rep_null, i32Rep_null⟩
            by_cases hFull : (wfTrimLoLoop mA iA dA 0 span == 0 && wfTrimHiLoop mA iA dA span == span) = true
            · simp only [hFull, ↓reduceIte]
              simp only [Bool.and_eq_true, beq_iff_eq] at hFull
              rcases hFull with ⟨ht0, htS⟩
              have hexM : mA.extract 0 span = mA := by simp [← hmSz]
              have hexI : iA.extract 0 span = iA := by simp [← hiSz]
              have hexD : dA.extract 0 span = dA := by simp [← hdSz]
              have hz0 : Int.ofNat 0 = (0 : Int) := rfl
              dsimp only [tLo, tHi] at hTrimmed
              rw [ht0, htS, hz0, hexM, hexI, hexD, Int.add_zero] at hTrimmed
              exact hTrimmed
            · have hFullF : (wfTrimLoLoop mA iA dA 0 span == 0 && wfTrimHiLoop mA iA dA span == span) = false :=
                Bool.eq_false_iff.mpr hFull
              simp only [hFullF, Bool.false_eq_true, ↓reduceIte]
              exact hTrimmed
        | succ rem' ih =>
          intro idx hidx hrem mA iA dA hmSz hiSz hdSz hPrev
          have hlt : idx < span := by omega
          unfold wfBuildBandLoop
          simp only [hlt, Bool.false_eq_true, ↓reduceIte]
          let k := lo + Int.ofNat idx
          have hCur := hCellAt k
          dsimp only at hCur
          refine ih (idx + 1) (by omega) (by omega) _ _ _
            (by simp [hmSz]) (by simp [hiSz]) (by simp [hdSz]) ?_
          intro r hr
          by_cases hri : r < idx
          · rw [Array.getElem_push_lt (by omega : r < mA.size),
                Array.getElem_push_lt (by omega : r < iA.size),
                Array.getElem_push_lt (by omega : r < dA.size)]
            exact hPrev r hri
          · have hreq : r = idx := by omega
            cases hreq
            simp only [← hmSz, Array.getElem_push_eq]
            simp only [hmSz, ← hiSz, Array.getElem_push_eq]
            simp only [hiSz, ← hdSz, Array.getElem_push_eq]
            rw [hdSz]
            exact hCur
      exact hBuild span 0 (Nat.zero_le _) (Nat.sub_zero span)
        (Array.mkEmpty span) (Array.mkEmpty span) (Array.mkEmpty span)
        rfl rfl rfl (fun _ hr => by omega)

/-- **Primitive 11 Certification Theorem (`wfaScoreSlice_certified`)**:
    Whenever `Simd.wfaScoreSlice` returns `raw` with `(raw &&& simdOverflowFlag) == 0`,
    `1 ≤ tx.toNat ∧ 1 ≤ te.toNat` AND `raw.toNat` equals the exact minimum WFA grid penalty
    `wfaGridH qs ts tx.toNat to.toNat te.toNat qs.length ts.length`! -/
theorem wfaScoreSlice_certified (q : ByteArray) (qStart n : Nat)
    (t : ByteArray) (tStart m : Nat)
    (tx to te maxSteps : UInt32)
    (hqBnd : qStart + n ≤ q.size) (htBnd : tStart + m ≤ t.size)
    (hSzU64 : q.size < UInt64.size ∧ t.size < UInt64.size) :
    let raw := Simd.wfaScoreSlice q (UInt64.ofNat qStart) (UInt64.ofNat n)
                                  t (UInt64.ofNat tStart) (UInt64.ofNat m)
                                  tx to te maxSteps
    let qs := subsliceBytes q qStart n
    let ts := subsliceBytes t tStart m
    (raw &&& simdOverflowFlag) == 0 →
      1 ≤ tx.toNat ∧ 1 ≤ te.toNat ∧
      raw.toNat = wfaGridH qs ts tx.toNat to.toNat te.toNat qs.length ts.length := by
  intro raw qs ts hNoOver
  have hqs_u : (UInt64.ofNat qStart).toNat = qStart := UInt64.toNat_ofNat_of_lt (by omega)
  have hql_u : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (by omega)
  have hts_u : (UInt64.ofNat tStart).toNat = tStart := UInt64.toNat_ofNat_of_lt (by omega)
  have htl_u : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt (by omega)
  have hqs_len : qs.length = n := subsliceBytes_length q qStart n hqBnd
  have hts_len : ts.length = m := subsliceBytes_length t tStart m htBnd
  have hraw_def : raw = (
      if tx == 0 || te == 0 || maxSteps.toNat ≥ 536870912 ||
         n ≥ 536870912 || m ≥ 536870912 then
        simdOverflowFlag
      else
        let kEnd : Int := Int.ofNat m - Int.ofNat n
        wfaScoreLoop q qStart n t tStart m tx.toNat to.toNat te.toNat maxSteps.toNat 0 kEnd #[]) := by
    dsimp only [raw]; unfold Simd.wfaScoreSlice wfaScoreSliceCore
    rw [hqs_u, hql_u, hts_u, htl_u]
    simp only [Nat.min_eq_left (by omega : qStart ≤ q.size),
               Nat.min_eq_left (by omega : n ≤ q.size - qStart),
               Nat.min_eq_left (by omega : tStart ≤ t.size),
               Nat.min_eq_left (by omega : m ≤ t.size - tStart)]
  have hover_flag : ((simdOverflowFlag &&& simdOverflowFlag) == 0) = false := by decide
  by_cases hGuard : (tx == 0 || te == 0 || decide (maxSteps.toNat ≥ 536870912) ||
                     decide (n ≥ 536870912) || decide (m ≥ 536870912)) = true
  · rw [hraw_def] at hNoOver
    simp only [hGuard, ↓reduceIte] at hNoOver
    rw [hover_flag] at hNoOver; cases hNoOver
  · have hGuardF : (tx == 0 || te == 0 || decide (maxSteps.toNat ≥ 536870912) ||
                    decide (n ≥ 536870912) || decide (m ≥ 536870912)) = false :=
      Bool.eq_false_iff.mpr hGuard
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hGuardF
    rcases hGuardF with ⟨⟨⟨⟨htx_ne, hte_ne⟩, hmax_lt⟩, hn_lt⟩, hm_lt⟩
    have htx_pos : 1 ≤ tx.toNat := by
      have : tx.toNat ≠ 0 := fun hz => htx_ne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
      omega
    have hte_pos : 1 ≤ te.toNat := by
      have : te.toNat ≠ 0 := fun hz => hte_ne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hz))
      omega
    refine ⟨htx_pos, hte_pos, ?_⟩
    rcases wfa_first_arrival_optimal qs ts tx.toNat to.toNat te.toNat htx_pos hte_pos with
      ⟨_, hBefore, ⟨jm, hAt, hjm_ge⟩⟩
    let sMin := wfaGridH qs ts tx.toNat to.toNat te.toNat qs.length ts.length
    let kEnd : Int := Int.ofNat m - Int.ofNat n
    have hkEnd_eq : Int.ofNat ts.length - Int.ofNat qs.length = kEnd := by
      rw [hts_len, hqs_len]
    rw [hkEnd_eq] at hBefore hAt
    -- Initial band `s = 0` matches `wfStateAt ... 0`
    have hInitBM : BandMatches qs ts tx.toNat to.toNat te.toNat htx_pos hte_pos 0
        { lo := 0, hi := 0
          mArr := #[Int32.ofInt (Int.ofNat (wfSliceExtendFwd q qStart n t tStart m 0 0))]
          iArr := #[wfNull32]
          dArr := #[wfNull32] } := by
      intro k
      rw [wfStateAt_zero, wfSliceExtendFwd_eq_ref q qStart n t tStart m hqBnd htBnd 0 0]
      change I32Represents
          (wfBandGetM { lo := 0, hi := 0, mArr := #[Int32.ofInt (Int.ofNat (wfExtendLoop qs ts 0 0))],
                        iArr := #[wfNull32], dArr := #[wfNull32] } k) _ ∧
        I32Represents
          (wfBandGetI { lo := 0, hi := 0, mArr := #[Int32.ofInt (Int.ofNat (wfExtendLoop qs ts 0 0))],
                        iArr := #[wfNull32], dArr := #[wfNull32] } k) _ ∧
        I32Represents
          (wfBandGetD { lo := 0, hi := 0, mArr := #[Int32.ofInt (Int.ofNat (wfExtendLoop qs ts 0 0))],
                        iArr := #[wfNull32], dArr := #[wfNull32] } k) _
      by_cases hk0 : k = 0
      · subst k
        have hcond : ((0 : Int) ≤ 0 && (0 : Int) ≤ 0) = true := by decide
        unfold wfBandGetM wfBandGetI wfBandGetD
        simp only [beq_self_eq_true, hcond, Int.sub_self, Int.toNat_zero, ↓reduceIte]
        have h1 : 0 < #[Int32.ofInt (Int.ofNat (wfExtendLoop qs ts 0 0))].size := by simp
        have h2 : 0 < #[wfNull32].size := by simp
        simp only [h1, h2, ↓reduceDIte, Array.getElem_singleton]
        have hub := wfExtendLoop_le_max qs ts 0 0
        rw [hts_len] at hub
        exact ⟨i32Rep_ofNat _ (by omega), i32Rep_null, i32Rep_null⟩
      · have hk0_b : (k == 0) = false := beq_false_of_ne hk0
        rcases wfBandGet_out_of_range
          { lo := 0, hi := 0
            mArr := #[Int32.ofInt (Int.ofNat (wfExtendLoop qs ts 0 0))]
            iArr := #[wfNull32], dArr := #[wfNull32] }
          k (by dsimp only; omega) with ⟨eM, eI, eD⟩
        rw [eM, eI, eD]
        simp only [hk0_b, Bool.false_eq_true, ↓reduceIte]
        exact ⟨i32Rep_null, i32Rep_null, i32Rep_null⟩
    -- Inductive invariant on `wfaScoreLoop`
    have hLoopSpec : ∀ (rem s : Nat) (_hs_le : s ≤ maxSteps.toNat) (_hrem : maxSteps.toNat - s = rem)
        (_hs_le_min : s ≤ sMin)
        (hist : Array WfBand) (hHistSz : hist.size = s)
        (hHist : ∀ r (hr : r < s),
          BandMatches qs ts tx.toNat to.toNat te.toNat htx_pos hte_pos r (hist[r]'(by omega))),
        (wfaScoreLoop q qStart n t tStart m tx.toNat to.toNat te.toNat maxSteps.toNat s kEnd hist &&& simdOverflowFlag) == 0 →
        (wfaScoreLoop q qStart n t tStart m tx.toNat to.toNat te.toNat maxSteps.toNat s kEnd hist).toNat = sMin := by
      intro rem
      induction rem with
      | zero =>
        intro s hs_le hrem hs_le_min hist hHistSz hHist hOutOk
        have hseq : s = maxSteps.toNat := by omega
        subst hseq
        let cur :=
          if maxSteps.toNat == 0 then
            { lo := 0, hi := 0
              mArr := #[Int32.ofInt (Int.ofNat (wfSliceExtendFwd q qStart n t tStart m 0 0))]
              iArr := #[wfNull32], dArr := #[wfNull32] : WfBand }
          else
            wfStepBand q qStart n t tStart m false false tx.toNat to.toNat te.toNat maxSteps.toNat hist
        have hCurBM : BandMatches qs ts tx.toNat to.toNat te.toNat htx_pos hte_pos maxSteps.toNat cur := by
          dsimp only [cur]
          cases hmS : maxSteps.toNat with
          | zero => simp only [beq_self_eq_true, ↓reduceIte]; exact hInitBM
          | succ s' =>
            have hnz : (s' + 1 == 0) = false := rfl
            simp only [hnz, Bool.false_eq_true, ↓reduceIte]
            exact wfStepBand_matches q qStart n t tStart m hqBnd htBnd
              tx.toNat to.toNat te.toNat htx_pos hte_pos s' (by omega)
              hist (by omega) (fun r hr => hHist r (by omega))
        have hnlt : ¬(maxSteps.toNat < maxSteps.toNat) := Nat.lt_irrefl _
        have hZeroUnf : wfaScoreLoop q qStart n t tStart m tx.toNat to.toNat te.toNat maxSteps.toNat maxSteps.toNat kEnd hist =
            (let mEnd := wfBandGetM cur kEnd
             if mEnd ≥ 0 && Int.ofNat m ≤ mEnd.toInt then maxSteps.toNat.toUInt64
             else simdOverflowFlag) := by
          conv => lhs; unfold wfaScoreLoop
          simp only [hnlt, ↓reduceIte]; rfl
        rw [hZeroUnf] at hOutOk ⊢
        dsimp only at hOutOk ⊢
        by_cases hHit : (wfBandGetM cur kEnd ≥ 0 && decide (Int.ofNat m ≤ (wfBandGetM cur kEnd).toInt)) = true
        · simp only [hHit, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, i32_ge_zero_iff] at hHit
          have hRepM := (hCurBM kEnd).1
          cases hmOff : (wfStateAt qs ts tx.toNat to.toNat te.toNat htx_pos hte_pos maxSteps.toNat kEnd).1 with
          | none =>
            rw [hmOff] at hRepM; simp only [I32Represents] at hRepM; omega
          | some j =>
            rw [hmOff] at hRepM; simp only [I32Represents] at hRepM
            have hj_ge : ts.length ≤ j := by rw [hts_len]; simp only [Int.ofNat_eq_natCast] at *; omega
            have hnot_lt : ¬(maxSteps.toNat < sMin) := fun hlt =>
              Nat.not_le.mpr (hBefore maxSteps.toNat hlt j hmOff) hj_ge
            have hs_eq : maxSteps.toNat = sMin := by omega
            have hu64 : maxSteps.toNat.toUInt64.toNat = maxSteps.toNat :=
              UInt64.toNat_ofNat_of_lt
                (Nat.lt_trans (by omega : maxSteps.toNat < 536870912) (by decide : 536870912 < UInt64.size))
            rw [hu64, hs_eq]
        · have hHitF : (wfBandGetM cur kEnd ≥ 0 && decide (Int.ofNat m ≤ (wfBandGetM cur kEnd).toInt)) = false :=
            Bool.eq_false_iff.mpr hHit
          simp only [hHitF, Bool.false_eq_true, ↓reduceIte] at hOutOk
          rw [hover_flag] at hOutOk; cases hOutOk
      | succ rem' ih =>
        intro s hs_le hrem hs_le_min hist hHistSz hHist hOutOk
        have hs_lt_max : s < maxSteps.toNat := by omega
        let cur :=
          if s == 0 then
            { lo := 0, hi := 0
              mArr := #[Int32.ofInt (Int.ofNat (wfSliceExtendFwd q qStart n t tStart m 0 0))]
              iArr := #[wfNull32], dArr := #[wfNull32] : WfBand }
          else
            wfStepBand q qStart n t tStart m false false tx.toNat to.toNat te.toNat s hist
        have hCurBM : BandMatches qs ts tx.toNat to.toNat te.toNat htx_pos hte_pos s cur := by
          dsimp only [cur]
          cases hs_c : s with
          | zero => simp only [beq_self_eq_true, ↓reduceIte]; exact hInitBM
          | succ s' =>
            have hnz : (s' + 1 == 0) = false := rfl
            simp only [hnz, Bool.false_eq_true, ↓reduceIte]
            exact wfStepBand_matches q qStart n t tStart m hqBnd htBnd
              tx.toNat to.toNat te.toNat htx_pos hte_pos s' (by omega)
              hist (by omega) (fun r hr => hHist r (by omega))
        have hStepUnf : wfaScoreLoop q qStart n t tStart m tx.toNat to.toNat te.toNat maxSteps.toNat s kEnd hist =
            (let mEnd := wfBandGetM cur kEnd
             if mEnd ≥ 0 && Int.ofNat m ≤ mEnd.toInt then s.toUInt64
             else wfaScoreLoop q qStart n t tStart m tx.toNat to.toNat te.toNat maxSteps.toNat (s + 1) kEnd (hist.push cur)) := by
          conv => lhs; unfold wfaScoreLoop
          simp only [hs_lt_max, ↓reduceIte]; rfl
        rw [hStepUnf] at hOutOk ⊢
        dsimp only at hOutOk ⊢
        by_cases hHit : (wfBandGetM cur kEnd ≥ 0 && decide (Int.ofNat m ≤ (wfBandGetM cur kEnd).toInt)) = true
        · simp only [hHit, ↓reduceIte]
          simp only [Bool.and_eq_true, decide_eq_true_eq, i32_ge_zero_iff] at hHit
          have hRepM := (hCurBM kEnd).1
          cases hmOff : (wfStateAt qs ts tx.toNat to.toNat te.toNat htx_pos hte_pos s kEnd).1 with
          | none =>
            rw [hmOff] at hRepM; simp only [I32Represents] at hRepM; omega
          | some j =>
            rw [hmOff] at hRepM; simp only [I32Represents] at hRepM
            have hj_ge : ts.length ≤ j := by rw [hts_len]; simp only [Int.ofNat_eq_natCast] at *; omega
            have hnot_lt : ¬(s < sMin) := fun hlt =>
              Nat.not_le.mpr (hBefore s hlt j hmOff) hj_ge
            have hs_eq : s = sMin := by omega
            have hu64 : s.toUInt64.toNat = s :=
              UInt64.toNat_ofNat_of_lt
                (Nat.lt_trans (by omega : s < 536870912) (by decide : 536870912 < UInt64.size))
            rw [hu64, hs_eq]
        · have hHitF : (wfBandGetM cur kEnd ≥ 0 && decide (Int.ofNat m ≤ (wfBandGetM cur kEnd).toInt)) = false :=
            Bool.eq_false_iff.mpr hHit
          simp only [hHitF, Bool.false_eq_true, ↓reduceIte] at hOutOk ⊢
          -- Prove `s < sMin` (if `s = sMin`, `hAt` contradicts `hHitF`!)
          have hs_lt_min : s < sMin := by
            by_cases hseq : s = sMin
            · have hRepM := (hCurBM kEnd).1
              rw [hseq] at hRepM
              dsimp only [sMin] at hRepM
              rw [hAt] at hRepM; simp only [I32Represents] at hRepM
              rw [hts_len] at hjm_ge
              have htrue : (wfBandGetM cur kEnd ≥ 0 && decide (Int.ofNat m ≤ (wfBandGetM cur kEnd).toInt)) = true := by
                simp only [Bool.and_eq_true, decide_eq_true_eq, i32_ge_zero_iff]
                simp only [Int.ofNat_eq_natCast] at hRepM ⊢; omega
              exact False.elim (hHit htrue)
            · omega
          exact ih (s + 1) (by omega) (by omega) (by omega) (hist.push cur) (by simp [hHistSz])
            (fun r hr => by
              by_cases hrs : r < s
              · have eg : (hist.push cur)[r]'(by simp [hHistSz]; omega) = hist[r]'(by omega) :=
                  Array.getElem_push_lt (by omega)
                rw [eg]; exact hHist r hrs
              · have hreq : r = s := by omega
                subst r
                have eg : (hist.push cur)[s]'(by simp [hHistSz]) = cur := by
                  simpa [hHistSz] using Array.getElem_push_eq (xs := hist) (x := cur)
                rw [eg]; exact hCurBM)
            hOutOk
    have hGuardRaw : (tx == 0 || te == 0 || decide (maxSteps.toNat ≥ 536870912) ||
                      decide (n ≥ 536870912) || decide (m ≥ 536870912)) = false :=
      Bool.eq_false_iff.mpr hGuard
    rw [hraw_def] at hNoOver ⊢
    simp only [hGuardRaw, Bool.false_eq_true, ↓reduceIte] at hNoOver ⊢
    exact hLoopSpec maxSteps.toNat 0 (Nat.zero_le _) (Nat.sub_zero _) (Nat.zero_le _)
      #[] rfl (fun _ hr => by omega) hNoOver

/-! ## 3. Certified Top-Level Exact WFA Score (`execWFAGlobalScore`) -/

/-- Exact Gap-Affine WFA Global (`NW`) score with lossless fallback to `execGotohGlobalScoreSimd`
    when `maxSteps` is exceeded (e.g. adaptive `AUTO` step cap on extreme divergence) or `M = 0` / `E = 0`. -/
def execWFAGlobalScore (M X O E : Nat) (sm : SubModel32) (subSpec : @& ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (_hSubEq : sm.toSubFn = uniformSubFn M X)
    (q t : @& ByteArray)
    (hSafe : SafeGotohBound sm O E q.size t.size)
    (maxSteps : UInt32) : Int32 :=
  let p := computeWFAParams M X O E
  if _hParam : 1 ≤ p.tx ∧ 1 ≤ p.te ∧
               p.tx < UInt32.size ∧ p.to < UInt32.size ∧ p.te < UInt32.size ∧
               q.size < 536870912 ∧ t.size < 536870912 then
    let raw := Simd.wfaScoreSlice q 0 (UInt64.ofNat q.size) t 0 (UInt64.ofNat t.size)
      (UInt32.ofNat p.tx) (UInt32.ofNat p.to) (UInt32.ofNat p.te) maxSteps
    if (raw &&& simdOverflowFlag) == 0 then
      let scInt : Int :=
        (Int.ofNat (M * (q.size + t.size)) - Int.ofNat (p.g * raw.toNat)) / 2
      if -1073741823 ≤ scInt && scInt ≤ 1073741823 then
        Int32.ofInt scInt
      else
        execGotohGlobalScoreSimd sm subSpec hSpec O E q t hSafe
    else
      execGotohGlobalScoreSimd sm subSpec hSpec O E q t hSafe
  else
    execGotohGlobalScoreSimd sm subSpec hSpec O E q t hSafe

/-- **End-to-End Exact WFA Global Score Optimality Theorem (`execWFAGlobalScore_isOptimal`)**. -/
theorem execWFAGlobalScore_isOptimal (M X O E : Nat) (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (hSubEq : sm.toSubFn = uniformSubFn M X)
    (q t : ByteArray)
    (hSafe : SafeGotohBound sm O E q.size t.size)
    (maxSteps : UInt32) :
    IsOptimalAffineGlobal sm.toSubFn O E (bytesToList q) (bytesToList t)
      (execWFAGlobalScore M X O E sm subSpec hSpec hSubEq q t hSafe maxSteps).toInt := by
  unfold execWFAGlobalScore
  dsimp only
  split
  · next hParam =>
    let p := computeWFAParams M X O E
    rcases hParam with ⟨htx1, hte1, htx32, hto32, hte32, hq29, ht29⟩
    let raw := Simd.wfaScoreSlice q 0 (UInt64.ofNat q.size) t 0 (UInt64.ofNat t.size)
      (UInt32.ofNat p.tx) (UInt32.ofNat p.to) (UInt32.ofNat p.te) maxSteps
    by_cases hNoOver : ((Simd.wfaScoreSlice q 0 (UInt64.ofNat q.size) t 0 (UInt64.ofNat t.size)
        (UInt32.ofNat (computeWFAParams M X O E).tx)
        (UInt32.ofNat (computeWFAParams M X O E).to)
        (UInt32.ofNat (computeWFAParams M X O E).te) maxSteps &&& simdOverflowFlag) == 0) = true
    · simp only [hNoOver, ↓reduceIte]
      have h29_64 : 536870912 < UInt64.size := by decide
      have h0_eq : (0 : UInt64) = UInt64.ofNat 0 := rfl
      have hCert := wfaScoreSlice_certified q 0 q.size t 0 t.size
        (UInt32.ofNat p.tx) (UInt32.ofNat p.to) (UInt32.ofNat p.te) maxSteps
        (by omega) (by omega) ⟨by omega, by omega⟩
      dsimp only at hCert
      rw [← h0_eq] at hCert
      rcases hCert hNoOver with ⟨_, _, hRawEq⟩
      have htx_u : (UInt32.ofNat p.tx).toNat = p.tx := UInt32.toNat_ofNat_of_lt htx32
      have hto_u : (UInt32.ofNat p.to).toNat = p.to := UInt32.toNat_ofNat_of_lt hto32
      have hte_u : (UInt32.ofNat p.te).toNat = p.te := UInt32.toNat_ofNat_of_lt hte32
      rw [htx_u, hto_u, hte_u, subsliceBytes_zero_full q, subsliceBytes_zero_full t,
          bytesToList_length q, bytesToList_length t] at hRawEq
      let scInt : Int := (Int.ofNat (M * (q.size + t.size)) - Int.ofNat (p.g * raw.toNat)) / 2
      by_cases hBnd : (-1073741823 ≤ scInt && scInt ≤ 1073741823) = true
      · change IsOptimalAffineGlobal _ _ _ _ _
          (if (-1073741823 ≤ scInt && scInt ≤ 1073741823) = true then Int32.ofInt scInt else _).toInt
        simp only [hBnd, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hBnd
        rw [i32_ofInt_toInt scInt hBnd.1 hBnd.2]
        have hRefEq : scInt = refWFAGlobalScore M X O E (bytesToList q) (bytesToList t) htx1 hte1 := by
          dsimp only [scInt, raw, p]
          unfold refWFAGlobalScore
          dsimp only
          rw [refWFAMinPenalty_eq_wfaGridH (bytesToList q) (bytesToList t) _ _ _ htx1 hte1]
          rw [bytesToList_length q, bytesToList_length t, ← hRawEq]
        rw [hRefEq, hSubEq]
        exact refWFAGlobalScore_isOptimal M X O E (bytesToList q) (bytesToList t) htx1 hte1
      · have hBndF : (-1073741823 ≤ scInt && scInt ≤ 1073741823) = false := Bool.eq_false_iff.mpr hBnd
        change IsOptimalAffineGlobal _ _ _ _ _
          (if (-1073741823 ≤ scInt && scInt ≤ 1073741823) = true then Int32.ofInt scInt else _).toInt
        simp only [hBndF, Bool.false_eq_true, ↓reduceIte]
        exact execGotohGlobalScoreSimd_isOptimal sm subSpec hSpec O E q t hSafe
    · have hNoOverF : ((Simd.wfaScoreSlice q 0 (UInt64.ofNat q.size) t 0 (UInt64.ofNat t.size)
          (UInt32.ofNat (computeWFAParams M X O E).tx)
          (UInt32.ofNat (computeWFAParams M X O E).to)
          (UInt32.ofNat (computeWFAParams M X O E).te) maxSteps &&& simdOverflowFlag) == 0) = false :=
        Bool.eq_false_iff.mpr hNoOver
      simp only [hNoOverF, Bool.false_eq_true, ↓reduceIte]
      exact execGotohGlobalScoreSimd_isOptimal sm subSpec hSpec O E q t hSafe
  · exact execGotohGlobalScoreSimd_isOptimal sm subSpec hSpec O E q t hSafe

/-! ## 4. Linear-Space Bidirectional WFA (`execBiWFAAlign`) & Streaming Verifier -/

/-- Zero-allocation $O(n + m)$ streaming verifier checking `ValidGlobalTrace` and computing
    exact `traceAffineScore` directly over `ByteArray` slices! -/
def streamAffineScoreLoop (q t : @& ByteArray) (qi ti : Nat)
    (mScore : Int) (xPen oPen ePen : Nat) (st : GapState) (acc : Int) : Trace → Option Int
  | [] =>
    if qi == q.size && ti == t.size then some acc else none
  | .eq :: rest =>
    if hq : qi < q.size then
      if ht : ti < t.size then
        if q[qi]'hq == t[ti]'ht then
          streamAffineScoreLoop q t (qi + 1) (ti + 1) mScore xPen oPen ePen .none (acc + mScore) rest
        else none
      else none
    else none
  | .diff :: rest =>
    if hq : qi < q.size then
      if ht : ti < t.size then
        if q[qi]'hq != t[ti]'ht then
          streamAffineScoreLoop q t (qi + 1) (ti + 1) mScore xPen oPen ePen .none (acc - Int.ofNat xPen) rest
        else none
      else none
    else none
  | .ins :: rest =>
    if _hq : qi < q.size then
      let pen := if st == .ins then ePen else oPen + ePen
      streamAffineScoreLoop q t (qi + 1) ti mScore xPen oPen ePen .ins (acc - Int.ofNat pen) rest
    else none
  | .del :: rest =>
    if _ht : ti < t.size then
      let pen := if st == .del then ePen else oPen + ePen
      streamAffineScoreLoop q t qi (ti + 1) mScore xPen oPen ePen .del (acc - Int.ofNat pen) rest
    else none
  | .soft :: _ => none

private theorem streamAffineScoreLoop_sound (q t : ByteArray) (qi ti : Nat)
    (M X O E : Nat) (st : GapState) (acc : Int) (tr : Trace) (sc : Int)
    (hqi : qi ≤ q.size) (hti : ti ≤ t.size)
    (hOk : streamAffineScoreLoop q t qi ti (Int.ofNat M) X O E st acc tr = some sc) :
    ValidGlobalTrace ((bytesToList q).drop qi) ((bytesToList t).drop ti) tr ∧
    acc + traceSubScore (uniformSubFn M X) ((bytesToList q).drop qi) ((bytesToList t).drop ti) tr -
      Int.ofNat (fsmGapPenaltyAux O E st tr) = sc := by
  induction tr generalizing qi ti st acc with
  | nil =>
    unfold streamAffineScoreLoop at hOk
    by_cases hEnd : (qi == q.size && ti == t.size) = true
    · simp only [hEnd, ↓reduceIte, Option.some.injEq] at hOk
      simp only [Bool.and_eq_true, beq_iff_eq] at hEnd
      rcases hEnd with ⟨rfl, rfl⟩
      have hdq : (bytesToList q).drop q.size = [] := by
        rw [← bytesToList_length q, List.drop_length]
      have hdt : (bytesToList t).drop t.size = [] := by
        rw [← bytesToList_length t, List.drop_length]
      rw [hdq, hdt]
      refine ⟨.nil, ?_⟩
      simp [traceSubScore, fsmGapPenaltyAux, hOk]
    · simp [hEnd] at hOk
  | cons op rest ih =>
    cases op with
    | eq =>
      unfold streamAffineScoreLoop at hOk
      by_cases hq : qi < q.size
      · simp only [hq, ↓reduceDIte] at hOk
        by_cases ht : ti < t.size
        · simp only [ht, ↓reduceDIte] at hOk
          by_cases hqt : (q[qi]'hq == t[ti]'ht) = true
          · simp only [hqt, ↓reduceIte] at hOk
            rcases ih (qi + 1) (ti + 1) .none (acc + Int.ofNat M) (by omega) (by omega) hOk with ⟨hvR, hscR⟩
            have hql : qi < (bytesToList q).length := by rw [bytesToList_length]; exact hq
            have htl : ti < (bytesToList t).length := by rw [bytesToList_length]; exact ht
            have hdq := List.drop_eq_getElem_cons hql
            have hdt := List.drop_eq_getElem_cons htl
            rw [getElem_bytesToList q qi hq] at hdq
            rw [getElem_bytesToList t ti ht] at hdt
            rw [hdq, hdt]
            refine ⟨.eq (beq_iff_eq.mp hqt) hvR, ?_⟩
            simp only [traceSubScore, uniformSubFn, hqt, ↓reduceIte,
                       fsmGapPenaltyAux, stepGapCost, opNextGapState, Int.ofNat_eq_natCast] at hscR ⊢
            omega
          · simp [hqt] at hOk
        · simp [ht] at hOk
      · simp [hq] at hOk
    | diff =>
      unfold streamAffineScoreLoop at hOk
      by_cases hq : qi < q.size
      · simp only [hq, ↓reduceDIte] at hOk
        by_cases ht : ti < t.size
        · simp only [ht, ↓reduceDIte] at hOk
          by_cases hqt : (q[qi]'hq != t[ti]'ht) = true
          · simp only [hqt, ↓reduceIte] at hOk
            rcases ih (qi + 1) (ti + 1) .none (acc - Int.ofNat X) (by omega) (by omega) hOk with ⟨hvR, hscR⟩
            have hql : qi < (bytesToList q).length := by rw [bytesToList_length]; exact hq
            have htl : ti < (bytesToList t).length := by rw [bytesToList_length]; exact ht
            have hdq := List.drop_eq_getElem_cons hql
            have hdt := List.drop_eq_getElem_cons htl
            rw [getElem_bytesToList q qi hq] at hdq
            rw [getElem_bytesToList t ti ht] at hdt
            have hne : q[qi]'hq ≠ t[ti]'ht := by
              intro heq; simp [bne, heq] at hqt
            rw [hdq, hdt]
            refine ⟨.diff hne hvR, ?_⟩
            simp only [traceSubScore, uniformSubFn, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte,
                       fsmGapPenaltyAux, stepGapCost, opNextGapState, Int.ofNat_eq_natCast] at hscR ⊢
            omega
          · simp [hqt] at hOk
        · simp [ht] at hOk
      · simp [hq] at hOk
    | ins =>
      unfold streamAffineScoreLoop at hOk
      by_cases hq : qi < q.size
      · simp only [hq, ↓reduceDIte] at hOk
        rcases ih (qi + 1) ti .ins (acc - Int.ofNat (if st == .ins then E else O + E))
          (by omega) hti hOk with ⟨hvR, hscR⟩
        have hql : qi < (bytesToList q).length := by rw [bytesToList_length]; exact hq
        have hdq := List.drop_eq_getElem_cons hql
        rw [getElem_bytesToList q qi hq] at hdq
        rw [hdq]
        refine ⟨.ins hvR, ?_⟩
        cases st <;>
          simp [traceSubScore, fsmGapPenaltyAux, stepGapCost, opNextGapState,
                Int.ofNat_eq_natCast] at hscR ⊢ <;> omega
      · simp [hq] at hOk
    | del =>
      unfold streamAffineScoreLoop at hOk
      by_cases ht : ti < t.size
      · simp only [ht, ↓reduceDIte] at hOk
        rcases ih qi (ti + 1) .del (acc - Int.ofNat (if st == .del then E else O + E))
          hqi (by omega) hOk with ⟨hvR, hscR⟩
        have htl : ti < (bytesToList t).length := by rw [bytesToList_length]; exact ht
        have hdt := List.drop_eq_getElem_cons htl
        rw [getElem_bytesToList t ti ht] at hdt
        rw [hdt]
        refine ⟨.del hvR, ?_⟩
        cases st <;>
          simp [traceSubScore, fsmGapPenaltyAux, stepGapCost, opNextGapState,
                Int.ofNat_eq_natCast] at hscR ⊢ <;> omega
      · simp [ht] at hOk
    | soft =>
      unfold streamAffineScoreLoop at hOk
      cases hOk

/-! ### 3x3 `(stIn, tc)` Boundary-Aware Micro-Gotoh Base Case (`ql + tl ≤ 64`) -/

private def microNegInf : Int := -1000000000000

private def microInitRow0Loop (cols : Nat) (oPen ePen : Nat) (stIn : UInt8) (j : Nat)
    (hMat eMat fMat : Array Int) : Array Int × Array Int × Array Int :=
  if j < cols then
    if j = 0 then
      let e0 := if stIn == 1 then (0 : Int) else microNegInf
      let f0 := if stIn == 2 then (0 : Int) else microNegInf
      microInitRow0Loop cols oPen ePen stIn 1 (hMat.push 0) (eMat.push e0) (fMat.push f0)
    else
      let fPrev := if hf : j - 1 < fMat.size then fMat[j - 1]'hf else microNegInf
      let hPrev := if hh : j - 1 < hMat.size then hMat[j - 1]'hh else microNegInf
      let fj := max (hPrev - Int.ofNat (oPen + ePen)) (fPrev - Int.ofNat ePen)
      microInitRow0Loop cols oPen ePen stIn (j + 1) (hMat.push fj) (eMat.push microNegInf) (fMat.push fj)
  else
    (hMat, eMat, fMat)
termination_by cols - j

private def microFillColsLoop (q : @& ByteArray) (qs1 : Nat) (t : @& ByteArray) (ts1 tl cols i j : Nat)
    (mScore : Int) (xPen oPen ePen : Nat)
    (hMat eMat fMat : Array Int) : Array Int × Array Int × Array Int :=
  if j ≤ tl then
    let prevRowBase := (i - 1) * cols
    let curRowBase  := i * cols
    if j = 0 then
      let upH := if h1 : prevRowBase < hMat.size then hMat[prevRowBase]'h1 else microNegInf
      let upE := if h2 : prevRowBase < eMat.size then eMat[prevRowBase]'h2 else microNegInf
      let ei0 := max (upH - Int.ofNat (oPen + ePen)) (upE - Int.ofNat ePen)
      microFillColsLoop q qs1 t ts1 tl cols i 1 mScore xPen oPen ePen
        (hMat.push ei0) (eMat.push ei0) (fMat.push microNegInf)
    else
      let diagH := if h0 : prevRowBase + (j - 1) < hMat.size then hMat[prevRowBase + (j - 1)]'h0 else microNegInf
      let upH   := if h1 : prevRowBase + j < hMat.size then hMat[prevRowBase + j]'h1 else microNegInf
      let upE   := if h2 : prevRowBase + j < eMat.size then eMat[prevRowBase + j]'h2 else microNegInf
      let leftH := if h3 : curRowBase + (j - 1) < hMat.size then hMat[curRowBase + (j - 1)]'h3 else microNegInf
      let leftF := if h4 : curRowBase + (j - 1) < fMat.size then fMat[curRowBase + (j - 1)]'h4 else microNegInf
      let qb := if hq : qs1 + (i - 1) < q.size then q[qs1 + (i - 1)]'hq else 0
      let tb := if ht : ts1 + (j - 1) < t.size then t[ts1 + (j - 1)]'ht else 0
      let sub := if qb == tb then mScore else -(Int.ofNat xPen)
      let eij := max (upH - Int.ofNat (oPen + ePen)) (upE - Int.ofNat ePen)
      let fij := max (leftH - Int.ofNat (oPen + ePen)) (leftF - Int.ofNat ePen)
      let hij := max (diagH + sub) (max eij fij)
      microFillColsLoop q qs1 t ts1 tl cols i (j + 1) mScore xPen oPen ePen
        (hMat.push hij) (eMat.push eij) (fMat.push fij)
  else
    (hMat, eMat, fMat)
termination_by (tl + 1) - j

private def microFillRowsLoop (q : @& ByteArray) (qs1 ql : Nat) (t : @& ByteArray) (ts1 tl cols i : Nat)
    (mScore : Int) (xPen oPen ePen : Nat)
    (hMat eMat fMat : Array Int) : Array Int × Array Int × Array Int :=
  if i ≤ ql then
    let (hMat', eMat', fMat') := microFillColsLoop q qs1 t ts1 tl cols i 0 mScore xPen oPen ePen hMat eMat fMat
    microFillRowsLoop q qs1 ql t ts1 tl cols (i + 1) mScore xPen oPen ePen hMat' eMat' fMat'
  else
    (hMat, eMat, fMat)
termination_by (ql + 1) - i

private def microTbLoop (q : @& ByteArray) (qs1 : Nat) (t : @& ByteArray) (ts1 cols : Nat)
    (mScore : Int) (xPen ePen : Nat)
    (hMat eMat fMat : @& Array Int)
    (i j : Nat) (st : TBState) (acc : Trace) : Trace :=
  match i, j with
  | 0, 0 => acc
  | 0, j' + 1 =>
    microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat 0 j' .del (.del :: acc)
  | i' + 1, 0 =>
    microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat i' 0 .ins (.ins :: acc)
  | i' + 1, j' + 1 =>
    let curIdx  := (i' + 1) * cols + (j' + 1)
    let upIdx   := i' * cols + (j' + 1)
    let leftIdx := (i' + 1) * cols + j'
    let diagIdx := i' * cols + j'
    match st with
    | .ins =>
      let curE := if h1 : curIdx < eMat.size then eMat[curIdx]'h1 else microNegInf
      let upE  := if h2 : upIdx < eMat.size then eMat[upIdx]'h2 else microNegInf
      if curE == upE - Int.ofNat ePen then
        microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat i' (j' + 1) .ins (.ins :: acc)
      else
        microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat i' (j' + 1) .main (.ins :: acc)
    | .del =>
      let curF  := if h1 : curIdx < fMat.size then fMat[curIdx]'h1 else microNegInf
      let leftF := if h2 : leftIdx < fMat.size then fMat[leftIdx]'h2 else microNegInf
      if curF == leftF - Int.ofNat ePen then
        microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat (i' + 1) j' .del (.del :: acc)
      else
        microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat (i' + 1) j' .main (.del :: acc)
    | .main =>
      let curH  := if h1 : curIdx < hMat.size then hMat[curIdx]'h1 else microNegInf
      let diagH := if h2 : diagIdx < hMat.size then hMat[diagIdx]'h2 else microNegInf
      let curE  := if h3 : curIdx < eMat.size then eMat[curIdx]'h3 else microNegInf
      let qb := if hq : qs1 + i' < q.size then q[qs1 + i']'hq else 0
      let tb := if ht : ts1 + j' < t.size then t[ts1 + j']'ht else 0
      let sub := if qb == tb then mScore else -(Int.ofNat xPen)
      if curH == diagH + sub then
        let op := if qb == tb then EditOp.eq else EditOp.diff
        microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat i' j' .main (op :: acc)
      else if curH == curE then
        microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat (i' + 1) (j' + 1) .ins acc
      else
        microTbLoop q qs1 t ts1 cols mScore xPen ePen hMat eMat fMat (i' + 1) (j' + 1) .del acc
termination_by 2 * (i + j) + stateRank st
decreasing_by
  all_goals (simp only [stateRank]; omega)

/-- Exact 3x3 `(stIn, tc)` boundary-aware affine micro-Gotoh solver for base cases (`ql + tl ≤ 64`). -/
def gotohBoundaryMicroSlice (q : @& ByteArray) (qs1 ql : Nat)
    (t : @& ByteArray) (ts1 tl : Nat)
    (M X O E : Nat) (stIn tc : UInt8) (acc : Trace) : Trace :=
  if ql == 0 then
    prependDelLoop tl acc
  else if tl == 0 then
    prependInsLoop ql acc
  else
    let cols := tl + 1
    let cap  := (ql + 1) * cols
    let mScore := Int.ofNat M
    let (h0, e0, f0) := microInitRow0Loop cols O E stIn 0
      (Array.mkEmpty cap) (Array.mkEmpty cap) (Array.mkEmpty cap)
    let (hMat, eMat, fMat) := microFillRowsLoop q qs1 ql t ts1 tl cols 1 mScore X O E h0 e0 f0
    let initSt : TBState :=
      if tc == 1 then .ins
      else if tc == 2 then .del
      else .main
    microTbLoop q qs1 t ts1 cols mScore X E hMat eMat fMat ql tl initSt acc

/-- Recursive $O(s)$-space Bidirectional WFA divide-and-conquer loop (`termination_by qLen + tLen`).
    Strips LCP only when `stIn == 0` and LCS only when `tc == 0` to preserve open boundary gaps! -/
def execBiWFALoop (q : @& ByteArray) (qStart qLen : Nat)
    (t : @& ByteArray) (tStart tLen : Nat)
    (M X O E : Nat) (tx to te : UInt32)
    (stIn tc : UInt8) (acc : Trace) : Trace :=
  let lcp :=
    if stIn == 0 then
      min (Simd.lcpSkip q (UInt64.ofNat qStart) t (UInt64.ofNat tStart)).toNat (min qLen tLen)
    else 0
  let qs1 := qStart + lcp
  let ql1 := qLen - lcp
  let ts1 := tStart + lcp
  let tl1 := tLen - lcp
  let lcs :=
    if tc == 0 then
      (Simd.lcsSkip q (UInt64.ofNat qs1) (UInt64.ofNat ql1)
                    t (UInt64.ofNat ts1) (UInt64.ofNat tl1)).toNat
    else 0
  let lcsEff := min lcs (min ql1 tl1)
  let accSuf := prependEqLoop lcsEff acc
  let accMid :=
    match ql1 - lcsEff, tl1 - lcsEff,
          Nat.le_trans (Nat.sub_le ql1 lcsEff) (Nat.sub_le qLen lcp),
          Nat.le_trans (Nat.sub_le tl1 lcsEff) (Nat.sub_le tLen lcp) with
    | ql, tl, _hql_le, _htl_le =>
      if ql = 0 then
        prependDelLoop tl accSuf
      else if tl = 0 then
        prependInsLoop ql accSuf
      else if ql + tl ≤ 64 then
        gotohBoundaryMicroSlice q qs1 ql t ts1 tl M X O E stIn tc accSuf
      else
        match Simd.wfaBiSplitSlice q (UInt64.ofNat qs1) (UInt64.ofNat ql)
                                   t (UInt64.ofNat ts1) (UInt64.ofNat tl)
                                   tx to te stIn tc with
        | raw =>
          let ok    := (raw >>> 63) != 0
          let stMid := ((raw >>> 61) &&& 0x3).toUInt8
          match ((raw >>> 20) &&& 0xFFFFF).toNat, (raw &&& 0xFFFFF).toNat with
          | iMid, jMid =>
            if _hSplit : ok = true ∧ iMid ≤ ql ∧ jMid ≤ tl ∧
                         0 < iMid + jMid ∧ iMid + jMid < ql + tl ∧
                         (stMid ≠ 1 ∨ (1 ≤ iMid ∧ iMid < ql)) ∧
                         (stMid ≠ 2 ∨ (1 ≤ jMid ∧ jMid < tl)) then
              let accR := execBiWFALoop q (qs1 + iMid) (ql - iMid) t (ts1 + jMid) (tl - jMid)
                            M X O E tx to te stMid tc accSuf
              execBiWFALoop q qs1 iMid t ts1 jMid M X O E tx to te stIn stMid accR
            else
              gotohBoundaryMicroSlice q qs1 ql t ts1 tl M X O E stIn tc accSuf
  prependEqLoop lcp accMid
termination_by qLen + tLen
decreasing_by
  all_goals omega

/-- **Linear-Space Certified Bidirectional WFA Global Alignment Engine (`execBiWFAAlign`)**:
    1. Computes the exact optimal affine global score `sOpt` via `execWFAGlobalScore` ($O(s)$ Workspace memory).
    2. Reconstructs the global alignment trace `tr` via `execBiWFALoop` ($O(s)$ Workspace memory).
    3. Certifies `ValidGlobalTrace` and `traceAffineScore == sOpt` in a single $O(n + m)$ streaming pass! -/
def execBiWFAAlign (M X O E : Nat) (sm : SubModel32) (subSpec : @& ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (hSubEq : sm.toSubFn = uniformSubFn M X)
    (q t : @& ByteArray)
    (hSafe : SafeGotohBound sm O E q.size t.size)
    (maxSteps : UInt32) (classicCigar : Bool := false) : Int32 × Trace × String :=
  let sOpt := execWFAGlobalScore M X O E sm subSpec hSpec hSubEq q t hSafe maxSteps
  let p := computeWFAParams M X O E
  let tr :=
    if p.tx ≥ 1 && p.te ≥ 1 &&
       p.tx < UInt32.size && p.to < UInt32.size && p.te < UInt32.size then
      execBiWFALoop q 0 q.size t 0 t.size M X O E
        (UInt32.ofNat p.tx) (UInt32.ofNat p.to) (UInt32.ofNat p.te) 0 0 []
    else
      (execGotohGlobalTrace sm O E q t hSafe).2
  match streamAffineScoreLoop q t 0 0 (Int.ofNat M) X O E .none 0 tr with
  | some sc =>
    if sc == sOpt.toInt then
      (sOpt, tr, traceToCigar tr classicCigar)
    else
      let (sFb, trFb) := execGotohGlobalTrace sm O E q t hSafe
      (sFb, trFb, traceToCigar trFb classicCigar)
  | none =>
    let (sFb, trFb) := execGotohGlobalTrace sm O E q t hSafe
    (sFb, trFb, traceToCigar trFb classicCigar)

/-- **End-to-End Certified BiWFA Global Alignment Theorem (`execBiWFAAlign_certified`)**:
    Certifies simultaneously:
    1. `ValidGlobalTrace (bytesToList q) (bytesToList t) tr`
    2. `traceAffineScore sm.toSubFn O E (bytesToList q) (bytesToList t) tr = score.toInt`
    3. `IsOptimalAffineGlobal sm.toSubFn O E (bytesToList q) (bytesToList t) score.toInt` -/
theorem execBiWFAAlign_certified (M X O E : Nat) (sm : SubModel32) (subSpec : ByteArray)
    (hSpec : SubSpecMatches sm subSpec)
    (hSubEq : sm.toSubFn = uniformSubFn M X)
    (q t : ByteArray)
    (hSafe : SafeGotohBound sm O E q.size t.size)
    (maxSteps : UInt32) (classicCigar : Bool := false) :
    let out := execBiWFAAlign M X O E sm subSpec hSpec hSubEq q t hSafe maxSteps classicCigar
    ValidGlobalTrace (bytesToList q) (bytesToList t) out.2.1 ∧
    traceAffineScore sm.toSubFn O E (bytesToList q) (bytesToList t) out.2.1 = out.1.toInt ∧
    IsOptimalAffineGlobal sm.toSubFn O E (bytesToList q) (bytesToList t) out.1.toInt := by
  unfold execBiWFAAlign
  let sOpt := execWFAGlobalScore M X O E sm subSpec hSpec hSubEq q t hSafe maxSteps
  let p := computeWFAParams M X O E
  let tr :=
    if p.tx ≥ 1 && p.te ≥ 1 &&
       p.tx < UInt32.size && p.to < UInt32.size && p.te < UInt32.size then
      execBiWFALoop q 0 q.size t 0 t.size M X O E
        (UInt32.ofNat p.tx) (UInt32.ofNat p.to) (UInt32.ofNat p.te) 0 0 []
    else
      (execGotohGlobalTrace sm O E q t hSafe).2
  change (let out := match streamAffineScoreLoop q t 0 0 (Int.ofNat M) X O E .none 0 tr with
            | some sc =>
              if sc == sOpt.toInt then (sOpt, tr, traceToCigar tr classicCigar)
              else
                let (sFb, trFb) := execGotohGlobalTrace sm O E q t hSafe
                (sFb, trFb, traceToCigar trFb classicCigar)
            | none =>
              let (sFb, trFb) := execGotohGlobalTrace sm O E q t hSafe
              (sFb, trFb, traceToCigar trFb classicCigar)
          ValidGlobalTrace (bytesToList q) (bytesToList t) out.2.1 ∧
          traceAffineScore sm.toSubFn O E (bytesToList q) (bytesToList t) out.2.1 = out.1.toInt ∧
          IsOptimalAffineGlobal sm.toSubFn O E (bytesToList q) (bytesToList t) out.1.toInt)
  cases hStream : streamAffineScoreLoop q t 0 0 (Int.ofNat M) X O E .none 0 tr with
  | none =>
    dsimp only
    exact execGotohGlobalTrace_valid_and_optimal sm O E q t hSafe
  | some sc =>
    dsimp only
    by_cases hEq : (sc == sOpt.toInt) = true
    · simp only [hEq, ↓reduceIte]
      have hsc_eq : sc = sOpt.toInt := beq_iff_eq.mp hEq
      rcases streamAffineScoreLoop_sound q t 0 0 M X O E .none 0 tr sc
        (Nat.zero_le _) (Nat.zero_le _) hStream with ⟨hv, hsc⟩
      simp only [List.drop_zero, Int.zero_add] at hv hsc
      have hAff : traceAffineScore sm.toSubFn O E (bytesToList q) (bytesToList t) tr = sOpt.toInt := by
        rw [hSubEq]
        unfold traceAffineScore fsmGapPenalty
        rw [hsc, hsc_eq]
      exact ⟨hv, hAff, execWFAGlobalScore_isOptimal M X O E sm subSpec hSpec hSubEq q t hSafe maxSteps⟩
    · have hEqF : (sc == sOpt.toInt) = false := Bool.eq_false_iff.mpr hEq
      simp only [hEqF, Bool.false_eq_true, ↓reduceIte]
      exact execGotohGlobalTrace_valid_and_optimal sm O E q t hSafe

end LeanAlign.ExecDP
