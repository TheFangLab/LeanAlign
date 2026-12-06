import LeanAlign.ExecDP.ScoringMatrix

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP

/-!
# Layer 3 Extension: High-Performance `Int32` Gotoh Score & Endpoint Kernels (`NW` & `SW`)

Implements O(m)-memory Functional-But-In-Place (FBIP) Gotoh dynamic programming over borrowed
`@& ByteArray` sequences using a **single 1D rolling `Array Int32`** (`GotohVec`, interleaving
`(H[j], E[j])` at `2*j` and `2*j + 1` while keeping horizontal `F` purely in registers).

Establishes the **Second Refinement Proofs**:
- `execGotohGlobalScore_eq_ref` & `execGotohGlobalScore_isOptimal`
- `execGotohLocalScoreEnd_spec`, `execGotohLocalScoreEnd_eq_ref`, & `execGotohLocalScoreEnd_isOptimal`
-/

/-- Explicit safety precondition preventing `Int32` overflow and `-∞` sentinel collision
    across all cells of both `NW` and `SW` Gotoh matrices. -/
def SafeGotohBound (sm : SubModel32) (o e qLen tLen : Nat) : Prop :=
  (qLen + tLen + 1) * (sm.maxAbs + o + e) ≤ scoreLimit

/-- Magnitude predicate over all three components of a `GotohCell`. -/
def CellBounded (bound : Nat) (c : GotohCell) : Prop :=
  ScoreValBounded bound c.h ∧ ScoreValBounded bound c.ins ∧ ScoreValBounded bound c.del

/-! ## Inductive Magnitude Bounds on `RefDP` Cells -/

theorem svBounded_mono {b₁ b₂ : Nat} (hle : b₁ ≤ b₂) {sv : ScoreVal}
    (h : ScoreValBounded b₁ sv) : ScoreValBounded b₂ sv := by
  cases sv with
  | negInf => trivial
  | val v => simp only [ScoreValBounded] at h ⊢; omega

theorem svBounded_max {b : Nat} {sv₁ sv₂ : ScoreVal}
    (h₁ : ScoreValBounded b sv₁) (h₂ : ScoreValBounded b sv₂) :
    ScoreValBounded b (ScoreVal.max sv₁ sv₂) := by
  cases sv₁ with
  | negInf => simpa [ScoreVal.max] using h₂
  | val v₁ =>
    cases sv₂ with
    | negInf => simpa [ScoreVal.max] using h₁
    | val v₂ =>
      simp only [ScoreValBounded, ScoreVal.max] at h₁ h₂ ⊢
      split <;> omega

theorem svBounded_addInt {b d : Nat} {sv : ScoreVal} {delta : Int}
    (h : ScoreValBounded b sv) (hd : delta.natAbs ≤ d) :
    ScoreValBounded (b + d) (sv.addInt delta) := by
  cases sv with
  | negInf => trivial
  | val v =>
    simp only [ScoreValBounded, ScoreVal.addInt] at h ⊢
    omega

theorem svBounded_subNat {b p : Nat} {sv : ScoreVal}
    (h : ScoreValBounded b sv) :
    ScoreValBounded (b + p) (sv.subNat p) := by
  cases sv with
  | negInf => trivial
  | val v =>
    simp only [ScoreValBounded, ScoreVal.subNat, Int.ofNat_eq_natCast] at h ⊢
    omega

theorem safeBound_parts {sm : SubModel32} {o e qLen tLen : Nat}
    (hSafe : SafeGotohBound sm o e qLen tLen) :
    o + e ≤ scoreLimit ∧ e ≤ scoreLimit ∧ sm.maxAbs ≤ scoreLimit := by
  unfold SafeGotohBound at hSafe
  have h1 : 1 * (sm.maxAbs + o + e) ≤ (qLen + tLen + 1) * (sm.maxAbs + o + e) :=
    Nat.mul_le_mul_right _ (by omega)
  omega

/-- Mathematical `NW` row at query prefix index `i`. -/
def refNWRowAt (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) (i : Nat) : List GotohCell :=
  ((bytesToList q).take i).foldl (fun r qb => nwStepRow sub o e qb (bytesToList t) r)
    (nwInitRow o e t.size)

/-- Mathematical `SW` row at query prefix index `i`. -/
def refSWRowAt (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) (i : Nat) : List GotohCell :=
  ((bytesToList q).take i).foldl (fun r qb => swStepRow sub o e qb (bytesToList t) r)
    (swInitRow o e t.size)

@[simp]
theorem refNWRowAt_zero (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) :
    refNWRowAt sub o e q t 0 = nwInitRow o e t.size := rfl

@[simp]
theorem refSWRowAt_zero (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) :
    refSWRowAt sub o e q t 0 = swInitRow o e t.size := rfl

theorem take_succ_bytes (q : ByteArray) (i : Nat) (hi : i < q.size) :
    (bytesToList q).take (i + 1) = (bytesToList q).take i ++ [q[i]'hi] := by
  have hi' : i < (bytesToList q).length := by rw [bytesToList_length]; exact hi
  have hget : (bytesToList q)[i]'hi' = q[i]'hi := getElem_bytesToList q i hi
  have hsnoc : ∀ (xs : List UInt8) (k : Nat) (hk : k < xs.length),
      xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
    intro xs k hk
    induction xs generalizing k with
    | nil => simp at hk
    | cons x rest ih =>
      cases k with
      | zero => rfl
      | succ k' =>
        have hk' : k' < rest.length := by simp at hk; omega
        change x :: rest.take (k' + 1) = (x :: rest.take k') ++ [rest[k']'hk']
        rw [ih k' hk']
        rfl
  rw [hsnoc (bytesToList q) i hi', hget]

theorem refNWRowAt_succ (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray)
    (i : Nat) (hi : i < q.size) :
    refNWRowAt sub o e q t (i + 1) =
      nwStepRow sub o e (q[i]'hi) (bytesToList t) (refNWRowAt sub o e q t i) := by
  unfold refNWRowAt
  rw [take_succ_bytes q i hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem refSWRowAt_succ (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray)
    (i : Nat) (hi : i < q.size) :
    refSWRowAt sub o e q t (i + 1) =
      swStepRow sub o e (q[i]'hi) (bytesToList t) (refSWRowAt sub o e q t i) := by
  unfold refSWRowAt
  rw [take_succ_bytes q i hi, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem refNWRowAt_optimal (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) (i : Nat) :
    NWRowOptimal sub o e ((bytesToList q).take i) (bytesToList t) (refNWRowAt sub o e q t i) := by
  by_cases hi : i ≤ q.size
  · induction i with
    | zero =>
      rw [refNWRowAt_zero]
      simpa [bytesToList_length] using nwInitRow_optimal sub o e (bytesToList t)
    | succ k ih =>
      rw [refNWRowAt_succ sub o e q t k (by omega), take_succ_bytes q k (by omega)]
      exact nwStepRow_optimal sub o e (q[k]'(by omega)) (ih (by omega))
  · have htake : (bytesToList q).take i = bytesToList q :=
      List.take_of_length_le (by rw [bytesToList_length]; omega)
    unfold refNWRowAt
    rw [htake]
    simpa [nwFinalRow, bytesToList_length] using nwFinalRow_optimal sub o e (bytesToList q) (bytesToList t)

theorem refSWRowAt_optimal (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) (i : Nat) :
    SWRowOptimal sub o e ((bytesToList q).take i) (bytesToList t) (refSWRowAt sub o e q t i) := by
  by_cases hi : i ≤ q.size
  · induction i with
    | zero =>
      rw [refSWRowAt_zero]
      simpa [bytesToList_length] using swInitRow_optimal sub o e (bytesToList t)
    | succ k ih =>
      rw [refSWRowAt_succ sub o e q t k (by omega), take_succ_bytes q k (by omega)]
      exact swStepRow_optimal sub o e (q[k]'(by omega)) (ih (by omega))
  · have htake : (bytesToList q).take i = bytesToList q :=
      List.take_of_length_le (by rw [bytesToList_length]; omega)
    unfold refSWRowAt
    rw [htake]
    have hloop : ∀ qsRem qsP row, SWRowOptimal sub o e qsP (bytesToList t) row →
        SWRowOptimal sub o e (qsP ++ qsRem) (bytesToList t)
          (qsRem.foldl (fun r qb => swStepRow sub o e qb (bytesToList t) r) row) := by
      intro qsRem
      induction qsRem with
      | nil => intro qsP row hr; simpa using hr
      | cons qb rest ih =>
        intro qsP row hr
        simpa [List.append_assoc] using ih (qsP ++ [qb]) _ (swStepRow_optimal sub o e qb hr)
    simpa [bytesToList_length] using hloop (bytesToList q) [] _ (swInitRow_optimal sub o e (bytesToList t))

theorem refNWRowAt_len (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) (i : Nat) :
    (refNWRowAt sub o e q t i).length = t.size + 1 := by
  have h := (refNWRowAt_optimal sub o e q t i).hlen
  rw [bytesToList_length] at h
  exact h

theorem refSWRowAt_len (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) (i : Nat) :
    (refSWRowAt sub o e q t i).length = t.size + 1 := by
  have h := (refSWRowAt_optimal sub o e q t i).hlen
  rw [bytesToList_length] at h
  exact h

theorem refNWRowAt_bounded (sm : SubModel32) (o e : Nat) (q t : ByteArray)
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size) :
    CellBounded ((i + j + 1) * (sm.maxAbs + o + e))
      ((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)) := by
  induction i generalizing j with
  | zero =>
    simp only [refNWRowAt_zero]
    rw [nwInitRow_getElem o e t.size j (by omega)]
    by_cases hj0 : j == 0
    · simp [hj0, CellBounded, ScoreValBounded]
    · simp only [hj0, Bool.false_eq_true, ↓reduceIte, CellBounded, ScoreValBounded,
                 Int.ofNat_eq_natCast]
      have hmul : e * j ≤ (sm.maxAbs + o + e) * j := Nat.mul_le_mul_right j (by omega)
      have hmul' : (sm.maxAbs + o + e) * j = j * (sm.maxAbs + o + e) := Nat.mul_comm _ _
      have hexp : (0 + j + 1) * (sm.maxAbs + o + e) =
          j * (sm.maxAbs + o + e) + (sm.maxAbs + o + e) := by
        simp [Nat.add_mul]
      refine ⟨?_, trivial, ?_⟩ <;> omega
  | succ k ih =>
    have hk_lt : k < q.size := by omega
    have hprev_len : (refNWRowAt sm.toSubFn o e q t k).length = (bytesToList t).length + 1 :=
      (refNWRowAt_optimal sm.toSubFn o e q t k).hlen
    have hcur_len : (nwStepRow sm.toSubFn o e (q[k]'hk_lt) (bytesToList t)
        (refNWRowAt sm.toSubFn o e q t k)).length = (bytesToList t).length + 1 :=
      nwStepRow_length sm.toSubFn o e (q[k]'hk_lt) (bytesToList t) _ hprev_len
    have hts_len : (bytesToList t).length = t.size := bytesToList_length t
    induction j with
    | zero =>
      simp only [refNWRowAt_succ sm.toSubFn o e q t k hk_lt]
      rw [nwStepRow_getElem_zero sm.toSubFn o e (q[k]'hk_lt) (bytesToList t) _ hprev_len]
      have h0 := ih (by omega) 0 (Nat.zero_le _)
      have hexp : (k + 1 + 0 + 1) * (sm.maxAbs + o + e) =
          (k + 0 + 1) * (sm.maxAbs + o + e) + (sm.maxAbs + o + e) := by
        have : k + 1 + 0 + 1 = (k + 0 + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have h1 : ScoreValBounded ((k + 1 + 0 + 1) * (sm.maxAbs + o + e))
          (((refNWRowAt sm.toSubFn o e q t k)[0]'(by omega)).h.subNat (o + e)) :=
        svBounded_mono (by omega) (svBounded_subNat h0.1)
      have h2 : ScoreValBounded ((k + 1 + 0 + 1) * (sm.maxAbs + o + e))
          (((refNWRowAt sm.toSubFn o e q t k)[0]'(by omega)).ins.subNat e) :=
        svBounded_mono (by omega) (svBounded_subNat h0.2.1)
      have hmax := svBounded_max h1 h2
      exact ⟨hmax, hmax, trivial⟩
    | succ c ih_col =>
      have hc_lt : c < (bytesToList t).length := by omega
      simp only [refNWRowAt_succ sm.toSubFn o e q t k hk_lt]
      rw [nwStepRow_getElem_succ sm.toSubFn o e (q[k]'hk_lt) (bytesToList t) _ hprev_len c hc_lt]
      have hD := ih (by omega) c (by omega)
      have hU := ih (by omega) (c + 1) hj
      have hL := ih_col (by omega)
      simp only [refNWRowAt_succ sm.toSubFn o e q t k hk_lt] at hL
      have hexpD : (k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e) =
          (k + c + 1) * (sm.maxAbs + o + e) + 2 * (sm.maxAbs + o + e) := by
        have : k + 1 + (c + 1) + 1 = (k + c + 1) + 2 := by omega
        rw [this, Nat.add_mul]
      have hexpU : (k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e) =
          (k + (c + 1) + 1) * (sm.maxAbs + o + e) + (sm.maxAbs + o + e) := by
        have : k + 1 + (c + 1) + 1 = (k + (c + 1) + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have hexpL : (k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e) =
          (k + 1 + c + 1) * (sm.maxAbs + o + e) + (sm.maxAbs + o + e) := by
        have : k + 1 + (c + 1) + 1 = (k + 1 + c + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have hm : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((refNWRowAt sm.toSubFn o e q t k)[c]'(by omega)).h.addInt
            (sm.toSubFn (q[k]'hk_lt) ((bytesToList t)[c]'hc_lt))) :=
        svBounded_mono (by omega) (svBounded_addInt hD.1 (sm.hBound _ _))
      have hi1 : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((refNWRowAt sm.toSubFn o e q t k)[c + 1]'(by omega)).h.subNat (o + e)) :=
        svBounded_mono (by omega) (svBounded_subNat hU.1)
      have hi2 : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((refNWRowAt sm.toSubFn o e q t k)[c + 1]'(by omega)).ins.subNat e) :=
        svBounded_mono (by omega) (svBounded_subNat hU.2.1)
      have hd1 : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((nwStepRow sm.toSubFn o e (q[k]'hk_lt) (bytesToList t)
            (refNWRowAt sm.toSubFn o e q t k))[c]'(by omega)).h.subNat (o + e)) :=
        svBounded_mono (by omega) (svBounded_subNat hL.1)
      have hd2 : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((nwStepRow sm.toSubFn o e (q[k]'hk_lt) (bytesToList t)
            (refNWRowAt sm.toSubFn o e q t k))[c]'(by omega)).del.subNat e) :=
        svBounded_mono (by omega) (svBounded_subNat hL.2.2)
      have hins := svBounded_max hi1 hi2
      have hdel := svBounded_max hd1 hd2
      exact ⟨svBounded_max hm (svBounded_max hins hdel), hins, hdel⟩

theorem refSWRowAt_bounded (sm : SubModel32) (o e : Nat) (q t : ByteArray)
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size) :
    CellBounded ((i + j + 1) * (sm.maxAbs + o + e))
      ((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)) := by
  induction i generalizing j with
  | zero =>
    simp only [refSWRowAt_zero]
    rw [swInitRow_getElem o e t.size j (by omega)]
    by_cases hj0 : j == 0
    · simp [hj0, CellBounded, ScoreValBounded]
    · simp only [hj0, Bool.false_eq_true, ↓reduceIte, CellBounded, ScoreValBounded,
                 Int.ofNat_eq_natCast]
      have hexp : (0 + j + 1) * (sm.maxAbs + o + e) =
          j * (sm.maxAbs + o + e) + (sm.maxAbs + o + e) := by simp [Nat.add_mul]
      refine ⟨by omega, trivial, by omega⟩
  | succ k ih =>
    have hk_lt : k < q.size := by omega
    have hprev_len : (refSWRowAt sm.toSubFn o e q t k).length = (bytesToList t).length + 1 :=
      (refSWRowAt_optimal sm.toSubFn o e q t k).hlen
    have hcur_len : (swStepRow sm.toSubFn o e (q[k]'hk_lt) (bytesToList t)
        (refSWRowAt sm.toSubFn o e q t k)).length = (bytesToList t).length + 1 :=
      swStepRow_length sm.toSubFn o e (q[k]'hk_lt) (bytesToList t) _ hprev_len
    have hts_len : (bytesToList t).length = t.size := bytesToList_length t
    induction j with
    | zero =>
      simp only [refSWRowAt_succ sm.toSubFn o e q t k hk_lt]
      rw [swStepRow_getElem_zero sm.toSubFn o e (q[k]'hk_lt) (bytesToList t) _ hprev_len]
      have h0 := ih (by omega) 0 (Nat.zero_le _)
      have hexp : (k + 1 + 0 + 1) * (sm.maxAbs + o + e) =
          (k + 0 + 1) * (sm.maxAbs + o + e) + (sm.maxAbs + o + e) := by
        have : k + 1 + 0 + 1 = (k + 0 + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have h1 : ScoreValBounded ((k + 1 + 0 + 1) * (sm.maxAbs + o + e))
          (((refSWRowAt sm.toSubFn o e q t k)[0]'(by omega)).h.subNat (o + e)) :=
        svBounded_mono (by omega) (svBounded_subNat h0.1)
      have h2 : ScoreValBounded ((k + 1 + 0 + 1) * (sm.maxAbs + o + e))
          (((refSWRowAt sm.toSubFn o e q t k)[0]'(by omega)).ins.subNat e) :=
        svBounded_mono (by omega) (svBounded_subNat h0.2.1)
      have hins := svBounded_max h1 h2
      have hzero : ScoreValBounded ((k + 1 + 0 + 1) * (sm.maxAbs + o + e)) (.val 0) := by
        simp [ScoreValBounded]
      exact ⟨svBounded_max hzero hins, hins, trivial⟩
    | succ c ih_col =>
      have hc_lt : c < (bytesToList t).length := by omega
      simp only [refSWRowAt_succ sm.toSubFn o e q t k hk_lt]
      rw [swStepRow_getElem_succ sm.toSubFn o e (q[k]'hk_lt) (bytesToList t) _ hprev_len c hc_lt]
      have hD := ih (by omega) c (by omega)
      have hU := ih (by omega) (c + 1) hj
      have hL := ih_col (by omega)
      simp only [refSWRowAt_succ sm.toSubFn o e q t k hk_lt] at hL
      have hexpD : (k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e) =
          (k + c + 1) * (sm.maxAbs + o + e) + 2 * (sm.maxAbs + o + e) := by
        have : k + 1 + (c + 1) + 1 = (k + c + 1) + 2 := by omega
        rw [this, Nat.add_mul]
      have hexpU : (k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e) =
          (k + (c + 1) + 1) * (sm.maxAbs + o + e) + (sm.maxAbs + o + e) := by
        have : k + 1 + (c + 1) + 1 = (k + (c + 1) + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have hexpL : (k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e) =
          (k + 1 + c + 1) * (sm.maxAbs + o + e) + (sm.maxAbs + o + e) := by
        have : k + 1 + (c + 1) + 1 = (k + 1 + c + 1) + 1 := by omega
        rw [this, Nat.add_mul, Nat.one_mul]
      have hzero : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e)) (.val 0) := by
        simp [ScoreValBounded]
      have hm : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((refSWRowAt sm.toSubFn o e q t k)[c]'(by omega)).h.addInt
            (sm.toSubFn (q[k]'hk_lt) ((bytesToList t)[c]'hc_lt))) :=
        svBounded_mono (by omega) (svBounded_addInt hD.1 (sm.hBound _ _))
      have hi1 : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((refSWRowAt sm.toSubFn o e q t k)[c + 1]'(by omega)).h.subNat (o + e)) :=
        svBounded_mono (by omega) (svBounded_subNat hU.1)
      have hi2 : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((refSWRowAt sm.toSubFn o e q t k)[c + 1]'(by omega)).ins.subNat e) :=
        svBounded_mono (by omega) (svBounded_subNat hU.2.1)
      have hd1 : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((swStepRow sm.toSubFn o e (q[k]'hk_lt) (bytesToList t)
            (refSWRowAt sm.toSubFn o e q t k))[c]'(by omega)).h.subNat (o + e)) :=
        svBounded_mono (by omega) (svBounded_subNat hL.1)
      have hd2 : ScoreValBounded ((k + 1 + (c + 1) + 1) * (sm.maxAbs + o + e))
          (((swStepRow sm.toSubFn o e (q[k]'hk_lt) (bytesToList t)
            (refSWRowAt sm.toSubFn o e q t k))[c]'(by omega)).del.subNat e) :=
        svBounded_mono (by omega) (svBounded_subNat hL.2.2)
      have hins := svBounded_max hi1 hi2
      have hdel := svBounded_max hd1 hd2
      exact ⟨svBounded_max hzero (svBounded_max hm (svBounded_max hins hdel)), hins, hdel⟩

/-! ## Single 1D Rolling `GotohVec` Execution Kernels -/

/-- Single 1D rolling `Array Int32` storing interleaved `(H[j], E[j])` at `2*j` and `2*j + 1`. -/
abbrev GotohVec (m : Nat) := { a : Array Int32 // a.size = 2 * (m + 1) }

/-- Destructively update `(H[j], E[j])` in-place via FBIP with non-dependent value arguments. -/
@[inline]
def setPair {m : Nat} (dp : GotohVec m) (j : Nat) (hj : j ≤ m) (hVal insVal : Int32) : GotohVec m :=
  have hIdxH : 2 * j < dp.val.size := by have := dp.property; omega
  let a1 := dp.val.set (2 * j) hVal hIdxH
  have hIdxI : 2 * j + 1 < a1.size := by rw [Array.size_set]; have := dp.property; omega
  ⟨a1.set (2 * j + 1) insVal hIdxI, by rw [Array.size_set, Array.size_set]; exact dp.property⟩

theorem setPair_get_eq {m : Nat} (dp : GotohVec m) (j : Nat) (hj : j ≤ m) (hVal insVal : Int32) :
    (setPair dp j hj hVal insVal).val[2 * j]'(by have := (setPair dp j hj hVal insVal).property; omega) = hVal ∧
    (setPair dp j hj hVal insVal).val[2 * j + 1]'(by have := (setPair dp j hj hVal insVal).property; omega) = insVal := by
  unfold setPair
  simp only [Array.getElem_set]
  constructor
  · split
    · omega
    · rfl
  · rfl

theorem setPair_get_ne {m : Nat} (dp : GotohVec m) (j k : Nat) (hj : j ≤ m) (hk : k ≤ m)
    (hne : k ≠ j) (hVal insVal : Int32) :
    (setPair dp j hj hVal insVal).val[2 * k]'(by have := (setPair dp j hj hVal insVal).property; omega) =
      dp.val[2 * k]'(by have := dp.property; omega) ∧
    (setPair dp j hj hVal insVal).val[2 * k + 1]'(by have := (setPair dp j hj hVal insVal).property; omega) =
      dp.val[2 * k + 1]'(by have := dp.property; omega) := by
  unfold setPair
  simp only [Array.getElem_set]
  constructor
  · split
    · omega
    · split <;> first | rfl | omega
  · split
    · omega
    · split <;> first | rfl | omega

/-- Allocate initial global (`NW`) rolling vector for row 0. -/
def initNWVec (o e m : Nat) : GotohVec m :=
  ⟨Array.ofFn (fun (idx : Fin (2 * (m + 1))) =>
    if idx.val % 2 == 1 then
      negInf32
    else
      let j := idx.val / 2
      if j == 0 then 0 else Int32.ofInt (-(Int.ofNat (o + e * j)))), by simp⟩

/-- Allocate initial local (`SW`) rolling vector for row 0. -/
def initSWVec (m : Nat) : GotohVec m :=
  ⟨Array.ofFn (fun (idx : Fin (2 * (m + 1))) =>
    if idx.val % 2 == 1 then negInf32 else 0), by simp⟩

/-- Inner horizontal FBIP scan for global Gotoh (`NW`). -/
@[specialize]
def updateNWInner (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (t : @& ByteArray)
    (j : Nat) (diagH leftH leftDel : Int32) (dp : GotohVec t.size) : GotohVec t.size :=
  if hj : j < t.size then
    let tByte := t[j]'hj
    have hIdxH : 2 * (j + 1) < dp.val.size := by have := dp.property; omega
    have hIdxI : 2 * (j + 1) + 1 < dp.val.size := by have := dp.property; omega
    let upH    := dp.val[2 * (j + 1)]'hIdxH
    let upIns  := dp.val[2 * (j + 1) + 1]'hIdxI
    let mVal   := addInt32 diagH (sub32 qByte tByte)
    let insVal := maxI32 (subNat32 upH openExt32) (subNat32 upIns ext32)
    let delVal := maxI32 (subNat32 leftH openExt32) (subNat32 leftDel ext32)
    let hVal   := maxI32 mVal (maxI32 insVal delVal)
    let dp'    := setPair dp (j + 1) (by omega) hVal insVal
    updateNWInner sub32 openExt32 ext32 qByte t (j + 1) upH hVal delVal dp'
  else
    dp
termination_by t.size - j

/-- Advance one query byte in global Gotoh (`NW`) over the single rolling `GotohVec`. -/
@[inline, specialize]
def stepNWVec (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (t : @& ByteArray) (dp : GotohVec t.size) : GotohVec t.size :=
  have h0 : 0 < dp.val.size := by have := dp.property; omega
  have h1 : 1 < dp.val.size := by have := dp.property; omega
  let prevH0   := dp.val[0]'h0
  let prevIns0 := dp.val[1]'h1
  let ins0 := maxI32 (subNat32 prevH0 openExt32) (subNat32 prevIns0 ext32)
  let dp0  := setPair dp 0 (Nat.zero_le _) ins0 ins0
  updateNWInner sub32 openExt32 ext32 qByte t 0 prevH0 ins0 negInf32 dp0

/-- Outer global Gotoh loop over `q`. -/
@[specialize]
def outerNWLoop (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (q t : @& ByteArray) (i : Nat) (dp : GotohVec t.size) : GotohVec t.size :=
  if hi : i < q.size then
    outerNWLoop sub32 openExt32 ext32 q t (i + 1)
      (stepNWVec sub32 openExt32 ext32 (q[i]'hi) t dp)
  else
    dp
termination_by q.size - i

/-- Score-only global Gotoh (`NW`) alignment kernel (`O(m)` space, single 1D rolling `Array Int32`). -/
def execGotohGlobalScore (sm : SubModel32) (o e : Nat)
    (q t : @& ByteArray) (_hSafe : SafeGotohBound sm o e q.size t.size) : Int32 :=
  let openExt32 := Int32.ofInt (Int.ofNat (o + e))
  let ext32     := Int32.ofInt (Int.ofNat e)
  let finalDP   := outerNWLoop sm.sub32 openExt32 ext32 q t 0 (initNWVec o e t.size)
  have hlast : 2 * t.size < finalDP.val.size := by have := finalDP.property; omega
  finalDP.val[2 * t.size]'hlast

/-- Real-time best local endpoint state `(score, qEnd, tEnd)` in Smith-Waterman. -/
structure SWBest where
  score : Int32
  qEnd  : Nat
  tEnd  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Inner horizontal FBIP scan for local Smith-Waterman-Gotoh (`SW`). -/
@[specialize]
def updateSWInner (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (qIdx : Nat) (t : @& ByteArray)
    (j : Nat) (diagH leftH leftDel : Int32)
    (dp : GotohVec t.size) (best : SWBest) : GotohVec t.size × SWBest :=
  if hj : j < t.size then
    let tByte := t[j]'hj
    have hIdxH : 2 * (j + 1) < dp.val.size := by have := dp.property; omega
    have hIdxI : 2 * (j + 1) + 1 < dp.val.size := by have := dp.property; omega
    let upH    := dp.val[2 * (j + 1)]'hIdxH
    let upIns  := dp.val[2 * (j + 1) + 1]'hIdxI
    let mVal   := addInt32 diagH (sub32 qByte tByte)
    let insVal := maxI32 (subNat32 upH openExt32) (subNat32 upIns ext32)
    let delVal := maxI32 (subNat32 leftH openExt32) (subNat32 leftDel ext32)
    let hVal   := maxI32 0 (maxI32 mVal (maxI32 insVal delVal))
    let dp'    := setPair dp (j + 1) (by omega) hVal insVal
    let best'  := if hVal > best.score then
                    { score := hVal, qEnd := qIdx + 1, tEnd := j + 1 }
                  else
                    best
    updateSWInner sub32 openExt32 ext32 qByte qIdx t (j + 1) upH hVal delVal dp' best'
  else
    (dp, best)
termination_by t.size - j

/-- Advance one query byte in local Smith-Waterman-Gotoh (`SW`). -/
@[inline, specialize]
def stepSWVec (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (qIdx : Nat) (t : @& ByteArray)
    (dp : GotohVec t.size) (best : SWBest) : GotohVec t.size × SWBest :=
  have h0 : 0 < dp.val.size := by have := dp.property; omega
  have h1 : 1 < dp.val.size := by have := dp.property; omega
  let prevH0   := dp.val[0]'h0
  let prevIns0 := dp.val[1]'h1
  let ins0  := maxI32 (subNat32 prevH0 openExt32) (subNat32 prevIns0 ext32)
  let h0Val := maxI32 0 ins0
  let dp0   := setPair dp 0 (Nat.zero_le _) h0Val ins0
  updateSWInner sub32 openExt32 ext32 qByte qIdx t 0 prevH0 h0Val negInf32 dp0 best

/-- Outer local Smith-Waterman-Gotoh loop over `q`. -/
@[specialize]
def outerSWLoop (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (q t : @& ByteArray) (i : Nat)
    (dp : GotohVec t.size) (best : SWBest) : SWBest :=
  if hi : i < q.size then
    let (nextDP, nextBest) := stepSWVec sub32 openExt32 ext32 (q[i]'hi) i t dp best
    outerSWLoop sub32 openExt32 ext32 q t (i + 1) nextDP nextBest
  else
    best
termination_by q.size - i

/-- Score + optimal `(qEnd, tEnd)` local Smith-Waterman-Gotoh kernel (`O(m)` space). -/
def execGotohLocalScoreEnd (sm : SubModel32) (o e : Nat)
    (q t : @& ByteArray) (_hSafe : SafeGotohBound sm o e q.size t.size) : SWBest :=
  let openExt32 := Int32.ofInt (Int.ofNat (o + e))
  let ext32     := Int32.ofInt (Int.ofNat e)
  outerSWLoop sm.sub32 openExt32 ext32 q t 0 (initSWVec t.size)
    { score := 0, qEnd := 0, tEnd := 0 }

/-! ## Second Refinement Proofs: `ExecDP == RefDP` (`NW` & `SW`) -/

/-- Representation relation: `dp : GotohVec m` encodes `(h, ins)` of `row : List GotohCell`. -/
def GotohVecMatches (m : Nat) (dp : GotohVec m) (row : List GotohCell) : Prop :=
  ∃ hlen : row.length = m + 1,
    ∀ k (hk : k ≤ m),
      dp.val[2 * k]'(by have := dp.property; omega) = encodeScoreVal (row[k]'(by omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) = encodeScoreVal (row[k]'(by omega)).ins

theorem initNWVec_matches (o e m : Nat) :
    GotohVecMatches m (initNWVec o e m) (nwInitRow o e m) := by
  refine ⟨nwInitRow_length o e m, ?_⟩
  intro k hk
  rw [nwInitRow_getElem o e m k (by omega)]
  have hm0 : (2 * k) % 2 = 0 := by omega
  have hd0 : (2 * k) / 2 = k := by omega
  have hm1 : (2 * k + 1) % 2 = 1 := by omega
  simp only [initNWVec, Array.getElem_ofFn, hm0, hd0, hm1]
  by_cases hk0 : k == 0 <;> simp [hk0, encodeScoreVal]

theorem initSWVec_matches (o e m : Nat) :
    GotohVecMatches m (initSWVec m) (swInitRow o e m) := by
  refine ⟨swInitRow_length o e m, ?_⟩
  intro k hk
  rw [swInitRow_getElem o e m k (by omega)]
  have hm0 : (2 * k) % 2 = 0 := by omega
  have hm1 : (2 * k + 1) % 2 = 1 := by omega
  simp only [initSWVec, Array.getElem_ofFn, hm0, hm1]
  by_cases hk0 : k == 0 <;> simp [hk0, encodeScoreVal]

/-- Exact single-cell `Int32` simulation for interior Gotoh cell `(i + 1, j + 1)`. -/
theorem nw_cell32_step_exact (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (hoLim : o + e ≤ scoreLimit) (heLim : e ≤ scoreLimit) (hmLim : sm.maxAbs ≤ scoreLimit)
    (qByte tByte : UInt8) (dCell uCell lCell : GotohCell)
    (hdB : CellBounded scoreLimit dCell)
    (huB : CellBounded scoreLimit uCell)
    (hlB : CellBounded scoreLimit lCell)
    (hmResB : ScoreValBounded 1073741822 (dCell.h.addInt (sm.toSubFn qByte tByte)))
    (hi1B : ScoreValBounded 1073741822 (uCell.h.subNat (o + e)))
    (hi2B : ScoreValBounded 1073741822 (uCell.ins.subNat e))
    (hd1B : ScoreValBounded 1073741822 (lCell.h.subNat (o + e)))
    (hd2B : ScoreValBounded 1073741822 (lCell.del.subNat e)) :
    addInt32 (encodeScoreVal dCell.h) (sm.sub32 qByte tByte) =
      encodeScoreVal (dCell.h.addInt (sm.toSubFn qByte tByte)) ∧
    maxI32 (subNat32 (encodeScoreVal uCell.h) openExt32)
           (subNat32 (encodeScoreVal uCell.ins) ext32) =
      encodeScoreVal (ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)) ∧
    maxI32 (subNat32 (encodeScoreVal lCell.h) openExt32)
           (subNat32 (encodeScoreVal lCell.del) ext32) =
      encodeScoreVal (ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)) ∧
    maxI32 (addInt32 (encodeScoreVal dCell.h) (sm.sub32 qByte tByte))
      (maxI32 (maxI32 (subNat32 (encodeScoreVal uCell.h) openExt32)
                      (subNat32 (encodeScoreVal uCell.ins) ext32))
              (maxI32 (subNat32 (encodeScoreVal lCell.h) openExt32)
                      (subNat32 (encodeScoreVal lCell.del) ext32))) =
      encodeScoreVal (ScoreVal.max (dCell.h.addInt (sm.toSubFn qByte tByte))
        (ScoreVal.max (ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e))
                      (ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)))) := by
  have hsubLim : (sm.sub32 qByte tByte).toInt.natAbs ≤ scoreLimit :=
    Nat.le_trans (sm.hBound qByte tByte) hmLim
  have hm_eq : addInt32 (encodeScoreVal dCell.h) (sm.sub32 qByte tByte) =
      encodeScoreVal (dCell.h.addInt (sm.toSubFn qByte tByte)) :=
    addInt32_encode dCell.h (sm.sub32 qByte tByte) hdB.1 hsubLim
  have hi_eq : maxI32 (subNat32 (encodeScoreVal uCell.h) openExt32)
                      (subNat32 (encodeScoreVal uCell.ins) ext32) =
      encodeScoreVal (ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)) := by
    rw [subNat32_encode uCell.h (o + e) openExt32 hOE huB.1 hoLim,
        subNat32_encode uCell.ins e ext32 hE huB.2.1 heLim,
        maxI32_encode _ _ hi1B hi2B]
  have hd_eq : maxI32 (subNat32 (encodeScoreVal lCell.h) openExt32)
                      (subNat32 (encodeScoreVal lCell.del) ext32) =
      encodeScoreVal (ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)) := by
    rw [subNat32_encode lCell.h (o + e) openExt32 hOE hlB.1 hoLim,
        subNat32_encode lCell.del e ext32 hE hlB.2.2 heLim,
        maxI32_encode _ _ hd1B hd2B]
  have hinsB := svBounded_max hi1B hi2B
  have hdelB := svBounded_max hd1B hd2B
  refine ⟨hm_eq, hi_eq, hd_eq, ?_⟩
  rw [hm_eq, hi_eq, hd_eq, maxI32_encode _ _ hinsB hdelB,
      maxI32_encode _ _ hmResB (svBounded_max hinsB hdelB)]

private theorem updateNWInner_matches (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i < q.size)
    (j : Nat) (hj : j ≤ t.size)
    (diagH leftH leftDel : Int32) (dp : GotohVec t.size)
    (hdiag : diagH = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h)
    (hleftH : leftH = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).h)
    (hleftD : leftDel = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).del)
    (hpref : ∀ k (hk : k ≤ j),
      dp.val[2 * k]'(by have := dp.property; omega) =
        encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refNWRowAt_len]; omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) =
        encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refNWRowAt_len]; omega)).ins)
    (hsuff : ∀ k (_hk1 : j < k) (hk2 : k ≤ t.size),
      dp.val[2 * k]'(by have := dp.property; omega) =
        encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[k]'(by rw [refNWRowAt_len]; omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) =
        encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[k]'(by rw [refNWRowAt_len]; omega)).ins) :
    GotohVecMatches t.size
      (updateNWInner sm.sub32 openExt32 ext32 (q[i]'hi) t j diagH leftH leftDel dp)
      (refNWRowAt sm.toSubFn o e q t (i + 1)) := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, hmLim⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  unfold updateNWInner
  split
  · rename_i hj_lt
    have hup := hsuff (j + 1) (by omega) (by omega)
    have hdB_raw := refNWRowAt_bounded sm o e q t i (by omega) j hj
    have huB_raw := refNWRowAt_bounded sm o e q t i (by omega) (j + 1) (by omega)
    have hlB_raw := refNWRowAt_bounded sm o e q t (i + 1) (by omega) j hj
    have hSafe_u : (i + (j + 1) + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
      unfold SafeGotohBound at hSafe
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have hSafe_d : (i + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_u
    have hSafe_l : (i + 1 + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
      unfold SafeGotohBound at hSafe
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have hdB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_d hdB_raw.1, svBounded_mono hSafe_d hdB_raw.2.1, svBounded_mono hSafe_d hdB_raw.2.2⟩
    have huB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_u huB_raw.1, svBounded_mono hSafe_u huB_raw.2.1, svBounded_mono hSafe_u huB_raw.2.2⟩
    have hlB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_l hlB_raw.1, svBounded_mono hSafe_l hlB_raw.2.1, svBounded_mono hSafe_l hlB_raw.2.2⟩
    have hmResB : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))) :=
      svBounded_mono (by omega) (svBounded_addInt hdB.1 (Nat.le_trans (sm.hBound _ _) hmLim))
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
    rcases nw_cell32_step_exact sm o e openExt32 ext32 hOE hE hoLim heLim hmLim
        (q[i]'hi) (t[j]'hj_lt) _ _ _ hdB huB hlB hmResB hi1B hi2B hd1B hd2B with
      ⟨_, hi_eq, hd_eq, hh_eq⟩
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
      have ht_get : (bytesToList t)[j]'(by rw [bytesToList_length]; exact hj_lt) = t[j]'hj_lt :=
        getElem_bytesToList t j hj_lt
      simpa [refNWRowAt_succ sm.toSubFn o e q t i hi, ht_get] using hstep
    let upH := dp.val[2 * (j + 1)]'(by have := dp.property; omega)
    let upIns := dp.val[2 * (j + 1) + 1]'(by have := dp.property; omega)
    let insVal := maxI32 (subNat32 upH openExt32) (subNat32 upIns ext32)
    let delVal := maxI32 (subNat32 leftH openExt32) (subNat32 leftDel ext32)
    let hVal := maxI32 (addInt32 diagH (sm.sub32 (q[i]'hi) (t[j]'hj_lt))) (maxI32 insVal delVal)
    have hh_final : hVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).h := by
      dsimp only [hVal, insVal, delVal, upH, upIns]
      rw [hdiag, hleftH, hleftD, hup.1, hup.2, hh_eq, hrec_cell]
    have hi_final : insVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).ins := by
      dsimp only [insVal, upH, upIns]
      rw [hup.1, hup.2, hi_eq, hrec_cell]
    have hd_final : delVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).del := by
      dsimp only [delVal]
      rw [hleftH, hleftD, hd_eq, hrec_cell]
    apply updateNWInner_matches sm o e openExt32 ext32 hOE hE q t hSafe i hi (j + 1) (by omega)
      upH hVal delVal (setPair dp (j + 1) (by omega) hVal insVal) hup.1 hh_final hd_final
    · intro k hk
      by_cases hkj : k = j + 1
      · subst hkj
        rcases setPair_get_eq dp (j + 1) (by omega) hVal insVal with ⟨heq1, heq2⟩
        exact ⟨heq1.trans hh_final, heq2.trans hi_final⟩
      · rcases setPair_get_ne dp (j + 1) k (by omega) (by omega) hkj hVal insVal with ⟨hne1, hne2⟩
        rcases hpref k (by omega) with ⟨hp1, hp2⟩
        exact ⟨hne1.trans hp1, hne2.trans hp2⟩
    · intro k hk1 hk2
      rcases setPair_get_ne dp (j + 1) k (by omega) hk2 (by omega) hVal insVal with ⟨hne1, hne2⟩
      rcases hsuff k (by omega) hk2 with ⟨hs1, hs2⟩
      exact ⟨hne1.trans hs1, hne2.trans hs2⟩
  · have hjeq : j = t.size := by omega
    subst hjeq
    exact ⟨refNWRowAt_len sm.toSubFn o e q t (i + 1), hpref⟩
termination_by t.size - j

theorem stepNWVec_matches (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i < q.size)
    (dp : GotohVec t.size) (hdp : GotohVecMatches t.size dp (refNWRowAt sm.toSubFn o e q t i)) :
    GotohVecMatches t.size
      (stepNWVec sm.sub32 openExt32 ext32 (q[i]'hi) t dp)
      (refNWRowAt sm.toSubFn o e q t (i + 1)) := by
  rcases hdp with ⟨hprevLen, hget⟩
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  have h0 := hget 0 (Nat.zero_le _)
  have h0B_raw := refNWRowAt_bounded sm o e q t i (by omega) 0 (Nat.zero_le _)
  have hSafe_0 : (i + 0 + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
    unfold SafeGotohBound at hSafe
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
  have h0H_B : ScoreValBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[0]'(by omega)).h :=
    svBounded_mono hSafe_0 h0B_raw.1
  have h0I_B : ScoreValBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[0]'(by omega)).ins :=
    svBounded_mono hSafe_0 h0B_raw.2.1
  let prevH0 := dp.val[0]'(by have := dp.property; omega)
  let prevIns0 := dp.val[1]'(by have := dp.property; omega)
  let ins0 := maxI32 (subNat32 prevH0 openExt32) (subNat32 prevIns0 ext32)
  have hcell0 : (refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega) =
      let prev0 := (refNWRowAt sm.toSubFn o e q t i)[0]'(by omega)
      let insSV := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
      { h := insSV, ins := insSV, del := .negInf } := by
    have hprevL' : (refNWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 := by
      rw [bytesToList_length]; exact hprevLen
    simpa [refNWRowAt_succ sm.toSubFn o e q t i hi] using
      nwStepRow_getElem_zero sm.toSubFn o e (q[i]'hi) (bytesToList t) _ hprevL'
  have hins0_h : ins0 = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega)).h := by
    dsimp only [ins0, prevH0, prevIns0]
    simp only [Nat.mul_zero] at h0
    rw [h0.1, h0.2,
        subNat32_encode _ (o + e) openExt32 hOE h0H_B hoLim,
        subNat32_encode _ e ext32 hE h0I_B heLim,
        maxI32_encode _ _
          (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B))
          (svBounded_mono (by omega) (svBounded_subNat (p := e) h0I_B)),
        hcell0]
  have hins0_i : ins0 = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega)).ins := by
    rw [hcell0] at hins0_h ⊢
    exact hins0_h
  unfold stepNWVec
  apply updateNWInner_matches sm o e openExt32 ext32 hOE hE q t hSafe i hi 0 (Nat.zero_le _)
    prevH0 ins0 negInf32 (setPair dp 0 (Nat.zero_le _) ins0 ins0)
  · simpa using h0.1
  · exact hins0_h
  · rw [hcell0]; rfl
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rcases setPair_get_eq dp 0 (Nat.zero_le _) ins0 ins0 with ⟨heq1, heq2⟩
    exact ⟨heq1.trans hins0_h, heq2.trans hins0_i⟩
  · intro k hk1 hk2
    rcases setPair_get_ne dp 0 k (Nat.zero_le _) hk2 (by omega) ins0 ins0 with ⟨hne1, hne2⟩
    rcases hget k hk2 with ⟨hg1, hg2⟩
    exact ⟨hne1.trans hg1, hne2.trans hg2⟩

private theorem outerNWLoop_matches (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i ≤ q.size)
    (dp : GotohVec t.size) (hdp : GotohVecMatches t.size dp (refNWRowAt sm.toSubFn o e q t i)) :
    GotohVecMatches t.size
      (outerNWLoop sm.sub32 openExt32 ext32 q t i dp)
      (refNWRowAt sm.toSubFn o e q t q.size) := by
  unfold outerNWLoop
  split
  · rename_i hi_lt
    exact outerNWLoop_matches sm o e openExt32 ext32 hOE hE q t hSafe (i + 1) (by omega)
      _ (stepNWVec_matches sm o e openExt32 ext32 hOE hE q t hSafe i hi_lt dp hdp)
  · have hieq : i = q.size := by omega
    subst hieq
    exact hdp
termination_by q.size - i

private theorem getLastD_eq_idx {α : Type} [Inhabited α] (l : List α) (m : Nat)
    (hlen : l.length = m + 1) :
    l.getLastD default = l[m]'(by omega) := by
  induction l generalizing m with
  | nil => simp at hlen
  | cons x xs ih =>
    cases xs with
    | nil =>
      have hm0 : m = 0 := by simp at hlen; omega
      subst hm0; rfl
    | cons y ys =>
      cases m with
      | zero => simp at hlen
      | succ m' => exact ih m' (by simp only [List.length_cons] at hlen ⊢; omega)

/-- **Second Refinement Theorem (Global `NW`)**:
    `execGotohGlobalScore` computes the exact `refGotohGlobalScore`. -/
theorem execGotohGlobalScore_eq_ref (sm : SubModel32) (o e : Nat)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size) :
    (execGotohGlobalScore sm o e q t hSafe).toInt =
      refGotohGlobalScore sm.toSubFn o e (bytesToList q) (bytesToList t) := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  let openExt32 := Int32.ofInt (Int.ofNat (o + e))
  let ext32     := Int32.ofInt (Int.ofNat e)
  have hOE : openExt32.toInt = Int.ofNat (o + e) := by
    simp only [openExt32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
  have hE : ext32.toInt = Int.ofNat e := by
    simp only [ext32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
  unfold execGotohGlobalScore
  have hinit : GotohVecMatches t.size (initNWVec o e t.size) (refNWRowAt sm.toSubFn o e q t 0) :=
    initNWVec_matches o e t.size
  rcases outerNWLoop_matches sm o e openExt32 ext32 hOE hE q t hSafe 0 (Nat.zero_le _) _ hinit with
    ⟨hlen, hget⟩
  have hlast := (hget t.size (Nat.le_refl _)).1
  dsimp only
  rw [hlast]
  have hrow_eq : refNWRowAt sm.toSubFn o e q t q.size =
      nwFinalRow sm.toSubFn o e (bytesToList q) (bytesToList t) := by
    unfold refNWRowAt nwFinalRow
    have htake : (bytesToList q).take q.size = bytesToList q :=
      List.take_of_length_le (by rw [bytesToList_length]; omega)
    rw [htake, bytesToList_length]
  have hB := refNWRowAt_bounded sm o e q t q.size (Nat.le_refl _) t.size (Nat.le_refl _)
  have hH_B : ScoreValBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t q.size)[t.size]'(by omega)).h :=
    svBounded_mono hSafe hB.1
  have hopt := (refNWRowAt_optimal sm.toSubFn o e q t q.size).hopt t.size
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
  unfold refGotohGlobalScore
  rw [← hrow_eq, getLastD_eq_idx _ t.size hlen, hv]
  rfl

/-- **End-to-End Optimality Theorem (Score-Only Global `NW`)**:
    `execGotohGlobalScore` satisfies `IsOptimalAffineGlobal`. -/
theorem execGotohGlobalScore_isOptimal (sm : SubModel32) (o e : Nat)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size) :
    IsOptimalAffineGlobal sm.toSubFn o e (bytesToList q) (bytesToList t)
      (execGotohGlobalScore sm o e q t hSafe).toInt := by
  rw [execGotohGlobalScore_eq_ref]
  exact refGotohGlobalScore_isOptimal sm.toSubFn o e (bytesToList q) (bytesToList t)

/-! ### Local (`SW`) Second Refinement & Optimal Endpoint Proofs -/

/-- Prefix folding of `rowMaxH` up to row `i`. -/
def refSWBestScoreAt (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) : Nat → Int
  | 0 => rowMaxH (swInitRow o e t.size)
  | i + 1 => max (refSWBestScoreAt sub o e q t i) (rowMaxH (refSWRowAt sub o e q t (i + 1)))

theorem refSWBestScoreAt_eq_ref (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) :
    refSWBestScoreAt sub o e q t q.size = refGotohLocalScore sub o e (bytesToList q) (bytesToList t) := by
  unfold refGotohLocalScore swFoldRows
  rw [bytesToList_length]
  have hloop : ∀ (i : Nat) (_hi : i ≤ q.size),
      (((bytesToList q).take i).foldl
        (fun acc qb =>
          let nextRow := swStepRow sub o e qb (bytesToList t) acc.1
          (nextRow, max acc.2 (rowMaxH nextRow)))
        (swInitRow o e t.size, rowMaxH (swInitRow o e t.size))) =
      (refSWRowAt sub o e q t i, refSWBestScoreAt sub o e q t i) := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih =>
      have hk_lt : k < q.size := by omega
      rw [take_succ_bytes q k hk_lt, List.foldl_append, List.foldl_cons, List.foldl_nil,
          ih (by omega), ← refSWRowAt_succ sub o e q t k hk_lt]
      rfl
  have hfull := hloop q.size (Nat.le_refl _)
  have htake : (bytesToList q).take q.size = bytesToList q :=
    List.take_of_length_le (by rw [bytesToList_length]; omega)
  rw [htake] at hfull
  rw [hfull]

/-- Invariant certifying `best : SWBest` tracks both the exact prefix maximum score and a concrete
    coordinate `(best.qEnd, best.tEnd)` achieving that score in `refSWRowAt`. -/
structure SWBestSpec (sm : SubModel32) (o e : Nat) (q t : ByteArray)
    (maxRow : Nat) (best : SWBest) (targetScore : Int) : Prop where
  hqEnd    : best.qEnd ≤ maxRow
  htEnd    : best.tEnd ≤ t.size
  hNonneg  : 0 ≤ targetScore
  hBounded : targetScore.natAbs ≤ scoreLimit
  hScore   : best.score = Int32.ofInt targetScore
  hCell    : ((refSWRowAt sm.toSubFn o e q t best.qEnd)[best.tEnd]'(by
               rw [refSWRowAt_len]; omega)).h = .val targetScore

private theorem rowMaxH_initSW_eq_zero (o e m : Nat) :
    rowMaxH (swInitRow o e m) = 0 := by
  unfold rowMaxH
  have hall : ∀ j (hj : j < (swInitRow o e m).length),
      ((swInitRow o e m)[j]'hj).h.getValD 0 = 0 := by
    intro j hj
    have hj' : j < m + 1 := by simpa using hj
    rw [swInitRow_getElem o e m j hj']
    by_cases hj0 : j == 0 <;> simp [hj0, ScoreVal.getValD]
  have hfold : ∀ (cs : List GotohCell), (∀ k (hk : k < cs.length), (cs[k]'hk).h.getValD 0 = 0) →
      cs.foldl (fun b c => max b (c.h.getValD 0)) 0 = 0 := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c rest ih =>
      have hc0 : c.h.getValD 0 = 0 := hcs 0 (by simp)
      simp only [List.foldl_cons, hc0]
      have hm0 : max (0 : Int) 0 = 0 := by omega
      rw [hm0]
      exact ih (fun k hk => hcs (k + 1) (by simp; omega))
  exact hfold _ hall

private theorem sw_row_prefix_max (row : List GotohCell) (j : Nat) (hj : j < row.length) :
    (row.take (j + 1)).foldl (fun b c => max b (c.h.getValD 0)) 0 =
      max ((row.take j).foldl (fun b c => max b (c.h.getValD 0)) 0)
          ((row[j]'hj).h.getValD 0) := by
  have hsnoc : row.take (j + 1) = row.take j ++ [row[j]'hj] := by
    induction row generalizing j with
    | nil => simp at hj
    | cons c rest ih =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hj' : j' < rest.length := by simp at hj; omega
        change c :: rest.take (j' + 1) = (c :: rest.take j') ++ [rest[j']'hj']
        rw [ih j' hj']; rfl
  rw [hsnoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem validGlobalTrace_empty_right_rep {qs : List UInt8} {tr : Trace}
    (hv : ValidGlobalTrace qs [] tr) : tr = List.replicate qs.length .ins := by
  generalize ht : ([] : List UInt8) = ts at hv
  induction hv with
  | nil => rfl
  | eq _ _ _ => cases ht
  | diff _ _ _ => cases ht
  | ins _ ih => simp [List.replicate_succ, ih ht]
  | del _ _ => cases ht

theorem sw_col0_h_zero (sub : UInt8 → UInt8 → Int) (o e : Nat) (q t : ByteArray) (r : Nat) :
    ((refSWRowAt sub o e q t r)[0]'(by rw [refSWRowAt_len]; omega)).h = .val 0 := by
  have hopt0 := (refSWRowAt_optimal sub o e q t r).hopt 0 (Nat.zero_le _)
  simp only [List.take_zero] at hopt0
  let qsP := (bytesToList q).take r
  have hex0 : ValidSuffix qsP [] ⟨qsP.length, 0, []⟩ := by
    refine ⟨Nat.le_refl _, Nat.le_refl 0, ?_⟩
    rw [List.drop_length]; exact .nil
  rcases hopt0.hOpt.nonempty_val hex0 with ⟨v0, hv0⟩
  have hH := hopt0.hOpt; rw [hv0] at hH
  have hge0 : 0 ≤ v0 := by
    have := hH.2 _ hex0
    unfold suffixScore at this; dsimp only at this
    rw [List.drop_length] at this
    simpa [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux] using this
  rcases hH.1 with ⟨⟨qs0, ts0, tr0⟩, ⟨_, _, hv_tr0⟩, hs0⟩
  dsimp only at hv_tr0
  simp only [List.drop_nil] at hv_tr0
  have hrep := validGlobalTrace_empty_right_rep hv_tr0
  unfold suffixScore at hs0; dsimp only at hs0
  simp only [List.drop_nil] at hs0
  rw [hrep] at hs0
  simp only [traceAffineScore, traceSubScore_replicate_ins, fsmGapPenalty_replicate_ins,
             Int.zero_sub, Int.ofNat_eq_natCast] at hs0
  have hv0_eq : v0 = 0 := by omega
  rw [hv0, hv0_eq]

private theorem updateSWInner_spec (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i < q.size)
    (j : Nat) (hj : j ≤ t.size)
    (diagH leftH leftDel : Int32) (dp : GotohVec t.size) (best : SWBest)
    (hdiag : diagH = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)).h)
    (hleftH : leftH = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).h)
    (hleftD : leftDel = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del)
    (hpref : ∀ k (hk : k ≤ j),
      dp.val[2 * k]'(by have := dp.property; omega) =
        encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refSWRowAt_len]; omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) =
        encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refSWRowAt_len]; omega)).ins)
    (hsuff : ∀ k (_hk1 : j < k) (hk2 : k ≤ t.size),
      dp.val[2 * k]'(by have := dp.property; omega) =
        encodeScoreVal ((refSWRowAt sm.toSubFn o e q t i)[k]'(by rw [refSWRowAt_len]; omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) =
        encodeScoreVal ((refSWRowAt sm.toSubFn o e q t i)[k]'(by rw [refSWRowAt_len]; omega)).ins)
    (hbest : SWBestSpec sm o e q t (i + 1) best
      (max (refSWBestScoreAt sm.toSubFn o e q t i)
           (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 1)).foldl
             (fun b c => max b (c.h.getValD 0)) 0))) :
    GotohVecMatches t.size
      (updateSWInner sm.sub32 openExt32 ext32 (q[i]'hi) i t j diagH leftH leftDel dp best).1
      (refSWRowAt sm.toSubFn o e q t (i + 1)) ∧
    SWBestSpec sm o e q t (i + 1)
      (updateSWInner sm.sub32 openExt32 ext32 (q[i]'hi) i t j diagH leftH leftDel dp best).2
      (refSWBestScoreAt sm.toSubFn o e q t (i + 1)) := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, hmLim⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  unfold updateSWInner
  split
  · rename_i hj_lt
    have hup := hsuff (j + 1) (by omega) (by omega)
    have hdB_raw := refSWRowAt_bounded sm o e q t i (by omega) j hj
    have huB_raw := refSWRowAt_bounded sm o e q t i (by omega) (j + 1) (by omega)
    have hlB_raw := refSWRowAt_bounded sm o e q t (i + 1) (by omega) j hj
    have hnextB_raw := refSWRowAt_bounded sm o e q t (i + 1) (by omega) (j + 1) (by omega)
    have hSafe_next : (i + 1 + (j + 1) + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
      unfold SafeGotohBound at hSafe
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have hSafe_u : (i + (j + 1) + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_next
    have hSafe_d : (i + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_u
    have hSafe_l : (i + 1 + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_next
    have hdB : CellBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_d hdB_raw.1, svBounded_mono hSafe_d hdB_raw.2.1, svBounded_mono hSafe_d hdB_raw.2.2⟩
    have huB : CellBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_u huB_raw.1, svBounded_mono hSafe_u huB_raw.2.1, svBounded_mono hSafe_u huB_raw.2.2⟩
    have hlB : CellBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_l hlB_raw.1, svBounded_mono hSafe_l hlB_raw.2.1, svBounded_mono hSafe_l hlB_raw.2.2⟩
    have hmResB : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))) :=
      svBounded_mono (by omega) (svBounded_addInt hdB.1 (Nat.le_trans (sm.hBound _ _) hmLim))
    have hi1B : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).h.subNat (o + e)) :=
      svBounded_mono (by omega) (svBounded_subNat (p := o + e) huB.1)
    have hi2B : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).ins.subNat e) :=
      svBounded_mono (by omega) (svBounded_subNat (p := e) huB.2.1)
    have hd1B : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).h.subNat (o + e)) :=
      svBounded_mono (by omega) (svBounded_subNat (p := o + e) hlB.1)
    have hd2B : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del.subNat e) :=
      svBounded_mono (by omega) (svBounded_subNat (p := e) hlB.2.2)
    rcases nw_cell32_step_exact sm o e openExt32 ext32 hOE hE hoLim heLim hmLim
        (q[i]'hi) (t[j]'hj_lt) _ _ _ hdB huB hlB hmResB hi1B hi2B hd1B hd2B with
      ⟨_, hi_eq, hd_eq, hh_raw_eq⟩
    have hrec_cell : (refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega) =
        let dCell  := (refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)
        let uCell  := (refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)
        let lCell  := (refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)
        let mVal   := dCell.h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))
        let insVal := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
        let delVal := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
        let hVal   := ScoreVal.max (.val 0) (ScoreVal.max mVal (ScoreVal.max insVal delVal))
        { h := hVal, ins := insVal, del := delVal } := by
      have hprevL' : (refSWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 :=
        (refSWRowAt_optimal sm.toSubFn o e q t i).hlen
      have hstep := swStepRow_getElem_succ sm.toSubFn o e (q[i]'hi) (bytesToList t)
        (refSWRowAt sm.toSubFn o e q t i) hprevL' j (by rw [bytesToList_length]; exact hj_lt)
      have ht_get : (bytesToList t)[j]'(by rw [bytesToList_length]; exact hj_lt) = t[j]'hj_lt :=
        getElem_bytesToList t j hj_lt
      simpa [refSWRowAt_succ sm.toSubFn o e q t i hi, ht_get] using hstep
    let upH := dp.val[2 * (j + 1)]'(by have := dp.property; omega)
    let upIns := dp.val[2 * (j + 1) + 1]'(by have := dp.property; omega)
    let insVal := maxI32 (subNat32 upH openExt32) (subNat32 upIns ext32)
    let delVal := maxI32 (subNat32 leftH openExt32) (subNat32 leftDel ext32)
    let hVal := maxI32 0 (maxI32 (addInt32 diagH (sm.sub32 (q[i]'hi) (t[j]'hj_lt))) (maxI32 insVal delVal))
    have hrawB := svBounded_max hmResB (svBounded_max (svBounded_max hi1B hi2B) (svBounded_max hd1B hd2B))
    have hh_final : hVal = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).h := by
      dsimp only [hVal, insVal, delVal, upH, upIns]
      have h0_enc : (0 : Int32) = encodeScoreVal (.val 0) := rfl
      rw [hdiag, hleftH, hleftD, hup.1, hup.2, hh_raw_eq, h0_enc,
          maxI32_encode (.val 0) _ (by simp [ScoreValBounded]) hrawB, hrec_cell]
    have hi_final : insVal = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).ins := by
      dsimp only [insVal, upH, upIns]
      rw [hup.1, hup.2, hi_eq, hrec_cell]
    have hd_final : delVal = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).del := by
      dsimp only [delVal]
      rw [hleftH, hleftD, hd_eq, hrec_cell]
    -- Show `((refSWRowAt ...)[j + 1]).h = .val vCur` with `0 ≤ vCur` and `vCur.natAbs ≤ scoreLimit`
    let qsCur := (bytesToList q).take (i + 1)
    let tsCur := (bytesToList t).take (j + 1)
    have hex_sfx : ValidSuffix qsCur tsCur ⟨qsCur.length, tsCur.length, []⟩ := by
      refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
      rw [List.drop_length, List.drop_length]; exact .nil
    have hcell_opt := ((refSWRowAt_optimal sm.toSubFn o e q t (i + 1)).hopt (j + 1)
      (by rw [bytesToList_length]; omega)).hOpt
    rcases hcell_opt.nonempty_val hex_sfx with ⟨vCur, hvCur⟩
    have hvCur_nonneg : 0 ≤ vCur := by
      rw [hvCur] at hcell_opt
      have h0le := hcell_opt.2 _ hex_sfx
      unfold suffixScore at h0le; dsimp only at h0le
      rw [List.drop_length, List.drop_length] at h0le
      simpa [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux] using h0le
    have hvCur_bound : vCur.natAbs ≤ scoreLimit := by
      have h1 := svBounded_mono hSafe_next hnextB_raw.1
      rw [hvCur] at h1; exact h1
    let oldTarget := max (refSWBestScoreAt sm.toSubFn o e q t i)
      (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 1)).foldl
        (fun b c => max b (c.h.getValD 0)) 0)
    have hnewTarget_eq : max (refSWBestScoreAt sm.toSubFn o e q t i)
        (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 2)).foldl
          (fun b c => max b (c.h.getValD 0)) 0) = max oldTarget vCur := by
      have hvCur_d : (ScoreVal.val vCur).getValD 0 = vCur := rfl
      rw [sw_row_prefix_max (refSWRowAt sm.toSubFn o e q t (i + 1)) (j + 1) (by rw [refSWRowAt_len]; omega),
          hvCur, hvCur_d]
      dsimp only [oldTarget]
      omega
    let best' : SWBest := if hVal > best.score then { score := hVal, qEnd := i + 1, tEnd := j + 1 } else best
    have hbest_next : SWBestSpec sm o e q t (i + 1) best'
        (max (refSWBestScoreAt sm.toSubFn o e q t i)
          (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 2)).foldl
            (fun b c => max b (c.h.getValD 0)) 0)) := by
      rw [hnewTarget_eq]
      rcases hbest with ⟨hqE, htE, hNN, hBd, hSc, hCl⟩
      have h1_i32 := i32_ofInt_toInt vCur (by omega) (by omega)
      have h2_i32 := i32_ofInt_toInt oldTarget (by omega) (by omega)
      have hh_i32 : hVal = Int32.ofInt vCur := by rw [hh_final, hvCur]; rfl
      by_cases hgt : hVal > best.score
      · have hbest_pos : best' = { score := hVal, qEnd := i + 1, tEnd := j + 1 } := by
          simp only [best', hgt, ↓reduceIte]
        have hgt_int : vCur > oldTarget := by
          rw [hh_i32, hSc, gt_iff_lt, Int32.lt_iff_toInt_lt, h1_i32, h2_i32] at hgt
          exact hgt
        have hmax_eq : max oldTarget vCur = vCur := by omega
        rw [hbest_pos, hmax_eq]
        exact ⟨Nat.le_refl _, by dsimp only; omega, hvCur_nonneg, hvCur_bound, hh_i32, hvCur⟩
      · have hbest_neg : best' = best := by
          simp only [best', hgt, ↓reduceIte]
        have hle_int : vCur ≤ oldTarget := by
          have : ¬(oldTarget < vCur) := fun hlt =>
            hgt (by rw [hh_i32, hSc, gt_iff_lt, Int32.lt_iff_toInt_lt, h1_i32, h2_i32]; exact hlt)
          omega
        have hmax_eq : max oldTarget vCur = oldTarget := by omega
        rw [hbest_neg, hmax_eq]
        exact ⟨hqE, htE, hNN, hBd, hSc, hCl⟩
    apply updateSWInner_spec sm o e openExt32 ext32 hOE hE q t hSafe i hi (j + 1) (by omega)
      upH hVal delVal (setPair dp (j + 1) (by omega) hVal insVal) best'
      hup.1 hh_final hd_final
    · intro k hk
      by_cases hkj : k = j + 1
      · subst hkj
        rcases setPair_get_eq dp (j + 1) (by omega) hVal insVal with ⟨heq1, heq2⟩
        exact ⟨heq1.trans hh_final, heq2.trans hi_final⟩
      · rcases setPair_get_ne dp (j + 1) k (by omega) (by omega) hkj hVal insVal with ⟨hne1, hne2⟩
        rcases hpref k (by omega) with ⟨hp1, hp2⟩
        exact ⟨hne1.trans hp1, hne2.trans hp2⟩
    · intro k hk1 hk2
      rcases setPair_get_ne dp (j + 1) k (by omega) hk2 (by omega) hVal insVal with ⟨hne1, hne2⟩
      rcases hsuff k (by omega) hk2 with ⟨hs1, hs2⟩
      exact ⟨hne1.trans hs1, hne2.trans hs2⟩
    · exact hbest_next
  · have hjeq : j = t.size := by omega
    subst hjeq
    have htake_all : (refSWRowAt sm.toSubFn o e q t (i + 1)).take (t.size + 1) =
        refSWRowAt sm.toSubFn o e q t (i + 1) :=
      List.take_of_length_le (by rw [refSWRowAt_len]; omega)
    rw [htake_all] at hbest
    exact ⟨⟨refSWRowAt_len sm.toSubFn o e q t (i + 1), hpref⟩, hbest⟩
termination_by t.size - j

theorem stepSWVec_spec (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i < q.size)
    (dp : GotohVec t.size) (best : SWBest)
    (hdp : GotohVecMatches t.size dp (refSWRowAt sm.toSubFn o e q t i))
    (hbest : SWBestSpec sm o e q t i best (refSWBestScoreAt sm.toSubFn o e q t i)) :
    GotohVecMatches t.size
      (stepSWVec sm.sub32 openExt32 ext32 (q[i]'hi) i t dp best).1
      (refSWRowAt sm.toSubFn o e q t (i + 1)) ∧
    SWBestSpec sm o e q t (i + 1)
      (stepSWVec sm.sub32 openExt32 ext32 (q[i]'hi) i t dp best).2
      (refSWBestScoreAt sm.toSubFn o e q t (i + 1)) := by
  rcases hdp with ⟨hprevLen, hget⟩
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  have h0 := hget 0 (Nat.zero_le _)
  have h0B_raw := refSWRowAt_bounded sm o e q t i (by omega) 0 (Nat.zero_le _)
  have hSafe_0 : (i + 0 + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
    unfold SafeGotohBound at hSafe
    exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
  have h0H_B : ScoreValBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t i)[0]'(by omega)).h :=
    svBounded_mono hSafe_0 h0B_raw.1
  have h0I_B : ScoreValBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t i)[0]'(by omega)).ins :=
    svBounded_mono hSafe_0 h0B_raw.2.1
  let prevH0 := dp.val[0]'(by have := dp.property; omega)
  let prevIns0 := dp.val[1]'(by have := dp.property; omega)
  let ins0 := maxI32 (subNat32 prevH0 openExt32) (subNat32 prevIns0 ext32)
  let h0Val := maxI32 0 ins0
  have hcell0 : (refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega) =
      let prev0 := (refSWRowAt sm.toSubFn o e q t i)[0]'(by omega)
      let insSV := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
      { h := ScoreVal.max (.val 0) insSV, ins := insSV, del := .negInf } := by
    have hprevL' : (refSWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 := by
      rw [bytesToList_length]; exact hprevLen
    simpa [refSWRowAt_succ sm.toSubFn o e q t i hi] using
      swStepRow_getElem_zero sm.toSubFn o e (q[i]'hi) (bytesToList t) _ hprevL'
  have hins0_eq : ins0 = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).ins := by
    dsimp only [ins0, prevH0, prevIns0]
    simp only [Nat.mul_zero] at h0
    rw [h0.1, h0.2,
        subNat32_encode _ (o + e) openExt32 hOE h0H_B hoLim,
        subNat32_encode _ e ext32 hE h0I_B heLim,
        maxI32_encode _ _
          (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B))
          (svBounded_mono (by omega) (svBounded_subNat (p := e) h0I_B)),
        hcell0]
  have hh0_eq : h0Val = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).h := by
    dsimp only [h0Val]
    have h0_enc : (0 : Int32) = encodeScoreVal (.val 0) := rfl
    have hinsB : ScoreValBounded 1073741822 ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).ins := by
      rw [hcell0]
      exact svBounded_max (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B))
                          (svBounded_mono (by omega) (svBounded_subNat (p := e) h0I_B))
    rw [hins0_eq, h0_enc, maxI32_encode (.val 0) _ (by simp [ScoreValBounded]) hinsB]
    rw [hcell0]
  unfold stepSWVec
  apply updateSWInner_spec sm o e openExt32 ext32 hOE hE q t hSafe i hi 0 (Nat.zero_le _)
    prevH0 h0Val negInf32 (setPair dp 0 (Nat.zero_le _) h0Val ins0) best
  · simpa using h0.1
  · exact hh0_eq
  · rw [hcell0]; rfl
  · intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    rcases setPair_get_eq dp 0 (Nat.zero_le _) h0Val ins0 with ⟨heq1, heq2⟩
    exact ⟨heq1.trans hh0_eq, heq2.trans hins0_eq⟩
  · intro k hk1 hk2
    rcases setPair_get_ne dp 0 k (Nat.zero_le _) hk2 (by omega) h0Val ins0 with ⟨hne1, hne2⟩
    rcases hget k hk2 with ⟨hg1, hg2⟩
    exact ⟨hne1.trans hg1, hne2.trans hg2⟩
  · have htake1 : ((refSWRowAt sm.toSubFn o e q t (i + 1)).take 1).foldl
        (fun b c => max b (c.h.getValD 0)) 0 = 0 := by
      have hz := sw_col0_h_zero sm.toSubFn o e q t (i + 1)
      have hzd : (ScoreVal.val 0).getValD 0 = 0 := rfl
      rw [sw_row_prefix_max (refSWRowAt sm.toSubFn o e q t (i + 1)) 0 (by rw [refSWRowAt_len]; omega)]
      simp only [List.take_zero, List.foldl_nil]
      rw [hz, hzd]; omega
    rw [htake1]
    have hmax0 : max (refSWBestScoreAt sm.toSubFn o e q t i) 0 =
        refSWBestScoreAt sm.toSubFn o e q t i := by
      have := hbest.hNonneg; omega
    rw [hmax0]
    exact ⟨by have := hbest.hqEnd; omega, hbest.htEnd, hbest.hNonneg, hbest.hBounded,
           hbest.hScore, hbest.hCell⟩

private theorem outerSWLoop_spec (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i ≤ q.size)
    (dp : GotohVec t.size) (best : SWBest)
    (hdp : GotohVecMatches t.size dp (refSWRowAt sm.toSubFn o e q t i))
    (hbest : SWBestSpec sm o e q t i best (refSWBestScoreAt sm.toSubFn o e q t i)) :
    SWBestSpec sm o e q t q.size
      (outerSWLoop sm.sub32 openExt32 ext32 q t i dp best)
      (refSWBestScoreAt sm.toSubFn o e q t q.size) := by
  unfold outerSWLoop
  split
  · rename_i hi_lt
    rcases stepSWVec_spec sm o e openExt32 ext32 hOE hE q t hSafe i hi_lt dp best hdp hbest with
      ⟨hdp', hbest'⟩
    exact outerSWLoop_spec sm o e openExt32 ext32 hOE hE q t hSafe (i + 1) (by omega) _ _ hdp' hbest'
  · have hieq : i = q.size := by omega
    subst hieq
    exact hbest
termination_by q.size - i

/-- Master specification of `execGotohLocalScoreEnd`: certifies both the optimal local score
    AND that `(best.qEnd, best.tEnd)` attains that exact score in `refSWRowAt`. -/
theorem execGotohLocalScoreEnd_spec (sm : SubModel32) (o e : Nat)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size) :
    SWBestSpec sm o e q t q.size
      (execGotohLocalScoreEnd sm o e q t hSafe)
      (refGotohLocalScore sm.toSubFn o e (bytesToList q) (bytesToList t)) := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  let openExt32 := Int32.ofInt (Int.ofNat (o + e))
  let ext32     := Int32.ofInt (Int.ofNat e)
  have hOE : openExt32.toInt = Int.ofNat (o + e) := by
    simp only [openExt32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
  have hE : ext32.toInt = Int.ofNat e := by
    simp only [ext32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
  unfold execGotohLocalScoreEnd
  rw [← refSWBestScoreAt_eq_ref]
  have hinitDP : GotohVecMatches t.size (initSWVec t.size) (refSWRowAt sm.toSubFn o e q t 0) :=
    initSWVec_matches o e t.size
  have hinitBest : SWBestSpec sm o e q t 0 { score := 0, qEnd := 0, tEnd := 0 }
      (refSWBestScoreAt sm.toSubFn o e q t 0) := by
    unfold refSWBestScoreAt
    rw [rowMaxH_initSW_eq_zero]
    refine ⟨Nat.le_refl 0, Nat.zero_le _, Int.le_refl 0, by simp [scoreLimit], rfl, ?_⟩
    simp only [refSWRowAt_zero]
    rw [swInitRow_getElem o e t.size 0 (by omega)]
    rfl
  exact outerSWLoop_spec sm o e openExt32 ext32 hOE hE q t hSafe 0 (Nat.zero_le _) _ _ hinitDP hinitBest

/-- **Second Refinement Theorem (Local `SW`)**:
    `execGotohLocalScoreEnd` computes the exact `refGotohLocalScore`. -/
theorem execGotohLocalScoreEnd_eq_ref (sm : SubModel32) (o e : Nat)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size) :
    (execGotohLocalScoreEnd sm o e q t hSafe).score.toInt =
      refGotohLocalScore sm.toSubFn o e (bytesToList q) (bytesToList t) := by
  have hspec := execGotohLocalScoreEnd_spec sm o e q t hSafe
  rw [hspec.hScore]
  have hlim_val : scoreLimit = 536870911 := rfl
  have hbd := hspec.hBounded
  exact i32_ofInt_toInt _ (by omega) (by omega)

/-- **End-to-End Optimality Theorem (Score/Endpoint Local `SW`)**:
    `execGotohLocalScoreEnd` satisfies `IsOptimalAffineLocal`. -/
theorem execGotohLocalScoreEnd_isOptimal (sm : SubModel32) (o e : Nat)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size) :
    IsOptimalAffineLocal sm.toSubFn o e (bytesToList q) (bytesToList t)
      (execGotohLocalScoreEnd sm o e q t hSafe).score.toInt := by
  rw [execGotohLocalScoreEnd_eq_ref]
  exact refGotohLocalScore_isOptimal sm.toSubFn o e (bytesToList q) (bytesToList t)

end LeanAlign.ExecDP
