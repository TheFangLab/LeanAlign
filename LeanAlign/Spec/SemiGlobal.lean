import LeanAlign.Kernel
import LeanAlign.Spec.Levenshtein

namespace LeanAlign.Spec

open LeanAlign.Kernel

/-!
# Layer 1 Extension: Declarative Semi-Global (`SHW` & `HW`) Edit Distance Specifications

Defines optimal prefix semi-global (`SHW`) and infix semi-global (`HW`) edit distances
and optimal target end-locations declaratively via reachability + minimality, and proves
uniqueness, boundary meta-theorems, zero-cost exact substring detection, and the mode
hierarchy `d_HW(q, t) ≤ d_SHW(q, t) ≤ d_NW(q, t)`.
-/

/-- Declarative optimal prefix semi-global (`SHW`) edit distance. -/
def IsOptimalPrefixDistance (qs ts : List UInt8) (d : Nat) : Prop :=
  (∃ (tEnd : Nat) (tr : Trace), ValidPrefixTrace qs ts tEnd tr ∧ traceEditCost tr = d) ∧
  (∀ (tEnd' : Nat) (tr' : Trace), ValidPrefixTrace qs ts tEnd' tr' → d ≤ traceEditCost tr')

/-- `tEnd` is an optimal target end position for `SHW` at global optimal cost `d`. -/
def IsOptimalPrefixEnd (qs ts : List UInt8) (d tEnd : Nat) : Prop :=
  IsOptimalPrefixDistance qs ts d ∧
  tEnd ≤ ts.length ∧
  IsOptimalEditDistance qs (ts.take tEnd) d

/-- Declarative optimal infix semi-global (`HW`) edit distance. -/
def IsOptimalInfixDistance (qs ts : List UInt8) (d : Nat) : Prop :=
  (∃ (tStart tEnd : Nat) (tr : Trace), ValidInfixTrace qs ts tStart tEnd tr ∧ traceEditCost tr = d) ∧
  (∀ (tStart' tEnd' : Nat) (tr' : Trace), ValidInfixTrace qs ts tStart' tEnd' tr' → d ≤ traceEditCost tr')

/-- Auxiliary declarative optimal suffix edit distance ending at `tsPref`:
    minimum edit distance between `qs` and `(tsPref.drop s)` over all `0 ≤ s ≤ tsPref.length`. -/
def IsOptimalSuffixEdit (qs tsPref : List UInt8) (d : Nat) : Prop :=
  (∃ (s : Nat) (tr : Trace), s ≤ tsPref.length ∧ ValidGlobalTrace qs (tsPref.drop s) tr ∧ traceEditCost tr = d) ∧
  (∀ (s' : Nat) (tr' : Trace), s' ≤ tsPref.length → ValidGlobalTrace qs (tsPref.drop s') tr' → d ≤ traceEditCost tr')

/-- `tEnd` is an optimal target end position for `HW` at global optimal cost `d`. -/
def IsOptimalInfixEnd (qs ts : List UInt8) (d tEnd : Nat) : Prop :=
  IsOptimalInfixDistance qs ts d ∧
  tEnd ≤ ts.length ∧
  IsOptimalSuffixEdit qs (ts.take tEnd) d

namespace IsOptimalPrefixDistance

theorem unique {qs ts : List UInt8} {d₁ d₂ : Nat}
    (h₁ : IsOptimalPrefixDistance qs ts d₁)
    (h₂ : IsOptimalPrefixDistance qs ts d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨⟨e₁, tr₁, hv₁, hc₁⟩, hmin₁⟩
  rcases h₂ with ⟨⟨e₂, tr₂, hv₂, hc₂⟩, hmin₂⟩
  have := hmin₁ e₂ tr₂ hv₂
  have := hmin₂ e₁ tr₁ hv₁
  omega

theorem empty_left (ts : List UInt8) : IsOptimalPrefixDistance [] ts 0 :=
  ⟨⟨0, [], ValidPrefixTrace.empty_query ts, rfl⟩, fun _ _ _ => Nat.zero_le _⟩

theorem empty_right (qs : List UInt8) : IsOptimalPrefixDistance qs [] qs.length := by
  refine ⟨⟨0, List.replicate qs.length .ins,
           ⟨Nat.le_refl 0, by simpa using ValidGlobalTrace.empty_right_replicate qs⟩,
           traceEditCost_replicate_ins qs.length⟩, ?_⟩
  intro tEnd tr hv
  have hz : tEnd = 0 := by have := hv.htBound; simp at this; omega
  subst hz
  exact hv.hGlobal.empty_right_cost_lb

theorem le_global {qs ts : List UInt8} {dPre dGlob : Nat}
    (hPre : IsOptimalPrefixDistance qs ts dPre)
    (hGlob : IsOptimalEditDistance qs ts dGlob) : dPre ≤ dGlob := by
  rcases hGlob with ⟨⟨tr, hv, rfl⟩, _⟩
  exact hPre.2 ts.length tr (ValidPrefixTrace.of_global hv)

theorem le_query_len {qs ts : List UInt8} {d : Nat}
    (h : IsOptimalPrefixDistance qs ts d) : d ≤ qs.length := by
  have hv : ValidPrefixTrace qs ts 0 (List.replicate qs.length .ins) :=
    ⟨Nat.zero_le _, by simpa using ValidGlobalTrace.empty_right_replicate qs⟩
  have hle := h.2 0 _ hv
  simpa [traceEditCost_replicate_ins] using hle

end IsOptimalPrefixDistance

namespace IsOptimalInfixDistance

theorem unique {qs ts : List UInt8} {d₁ d₂ : Nat}
    (h₁ : IsOptimalInfixDistance qs ts d₁)
    (h₂ : IsOptimalInfixDistance qs ts d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨⟨s₁, e₁, tr₁, hv₁, hc₁⟩, hmin₁⟩
  rcases h₂ with ⟨⟨s₂, e₂, tr₂, hv₂, hc₂⟩, hmin₂⟩
  have := hmin₁ s₂ e₂ tr₂ hv₂
  have := hmin₂ s₁ e₁ tr₁ hv₁
  omega

theorem empty_left (ts : List UInt8) : IsOptimalInfixDistance [] ts 0 :=
  ⟨⟨0, 0, [], ValidInfixTrace.empty_query ts, rfl⟩, fun _ _ _ _ => Nat.zero_le _⟩

theorem empty_right (qs : List UInt8) : IsOptimalInfixDistance qs [] qs.length := by
  refine ⟨⟨0, 0, List.replicate qs.length .ins,
           ⟨Nat.le_refl 0, Nat.le_refl 0, by simpa [subslice] using ValidGlobalTrace.empty_right_replicate qs⟩,
           traceEditCost_replicate_ins qs.length⟩, ?_⟩
  intro tStart tEnd tr hv
  have hb := hv.htBound; simp at hb
  have ho := hv.htOrder
  have hs : tStart = 0 := by omega
  have he : tEnd = 0 := by omega
  subst hs; subst he
  have hg := hv.hGlobal; simp only [subslice_empty] at hg
  exact hg.empty_right_cost_lb

theorem le_prefix {qs ts : List UInt8} {dInf dPre : Nat}
    (hInf : IsOptimalInfixDistance qs ts dInf)
    (hPre : IsOptimalPrefixDistance qs ts dPre) : dInf ≤ dPre := by
  rcases hPre with ⟨⟨tEnd, tr, hv, rfl⟩, _⟩
  exact hInf.2 0 tEnd tr (ValidInfixTrace.of_prefix hv)

theorem zero_of_substring {qs ts : List UInt8} {tStart tEnd : Nat}
    (h1 : tStart ≤ tEnd) (h2 : tEnd ≤ ts.length)
    (hsub : qs = subslice ts tStart tEnd) :
    IsOptimalInfixDistance qs ts 0 :=
  ⟨⟨tStart, tEnd, List.replicate qs.length .eq,
    ValidInfixTrace.exact_substring h1 h2 hsub,
    traceEditCost_replicate_eq qs.length⟩,
   fun _ _ _ _ => Nat.zero_le _⟩

end IsOptimalInfixDistance

namespace IsOptimalSuffixEdit

theorem unique {qs tsPref : List UInt8} {d₁ d₂ : Nat}
    (h₁ : IsOptimalSuffixEdit qs tsPref d₁)
    (h₂ : IsOptimalSuffixEdit qs tsPref d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨⟨s₁, tr₁, hs₁, hv₁, hc₁⟩, hmin₁⟩
  rcases h₂ with ⟨⟨s₂, tr₂, hs₂, hv₂, hc₂⟩, hmin₂⟩
  have := hmin₁ s₂ tr₂ hs₂ hv₂
  have := hmin₂ s₁ tr₁ hs₁ hv₁
  omega

theorem empty_query (tsPref : List UInt8) : IsOptimalSuffixEdit [] tsPref 0 := by
  refine ⟨⟨tsPref.length, [], Nat.le_refl _, ?_, rfl⟩, fun _ _ _ _ => Nat.zero_le _⟩
  rw [List.drop_length]; exact .nil

theorem empty_target (qs : List UInt8) : IsOptimalSuffixEdit qs [] qs.length := by
  refine ⟨⟨0, List.replicate qs.length .ins, Nat.le_refl 0,
           by simpa using ValidGlobalTrace.empty_right_replicate qs,
           traceEditCost_replicate_ins qs.length⟩, ?_⟩
  intro s tr hs hv
  have hs0 : s = 0 := by simp at hs; omega
  subst hs0
  exact hv.empty_right_cost_lb

theorem le_query_len {qs tsPref : List UInt8} {d : Nat}
    (h : IsOptimalSuffixEdit qs tsPref d) : d ≤ qs.length := by
  have hv : ValidGlobalTrace qs (tsPref.drop tsPref.length) (List.replicate qs.length .ins) := by
    rw [List.drop_length]; exact ValidGlobalTrace.empty_right_replicate qs
  have hle := h.2 tsPref.length _ (Nat.le_refl _) hv
  simpa [traceEditCost_replicate_ins] using hle

/-- Bellman suffix step for `HW` column recurrence (`hin = 0` at row 0). -/
theorem snoc_step {qs ts : List UInt8} {x y : UInt8} {dDiag dUp dLeft : Nat}
    (hDiag : IsOptimalSuffixEdit qs ts dDiag)
    (hUp   : IsOptimalSuffixEdit qs (ts ++ [y]) dUp)
    (hLeft : IsOptimalSuffixEdit (qs ++ [x]) ts dLeft) :
    let sub := if x == y then 0 else 1
    let best := min (dDiag + sub) (min (dUp + 1) (dLeft + 1))
    IsOptimalSuffixEdit (qs ++ [x]) (ts ++ [y]) best := by
  intro sub best
  rcases hDiag with ⟨⟨sD, trD, hsD, hvD, hcD⟩, hminD⟩
  rcases hUp   with ⟨⟨sU, trU, hsU, hvU, hcU⟩, hminU⟩
  rcases hLeft with ⟨⟨sL, trL, hsL, hvL, hcL⟩, hminL⟩
  refine ⟨?_, ?_⟩
  · have hcases : best = dDiag + sub ∨ best = dUp + 1 ∨ best = dLeft + 1 := by
      unfold best; omega
    rcases hcases with h1 | h2 | h3
    · have hdrop : (ts ++ [y]).drop sD = ts.drop sD ++ [y] :=
        List.drop_append_of_le_length hsD
      by_cases hxy : x = y
      · have hsub0 : sub = 0 := by simp [sub, hxy]
        refine ⟨sD, trD ++ [.eq], by simp; omega, ?_, ?_⟩
        · rw [hdrop]; exact hvD.append (.eq hxy .nil)
        · simp [traceEditCost_append, traceEditCost, EditOp.editCost, hcD, h1, hsub0]
      · have hsub1 : sub = 1 := by simp [sub, beq_false_of_ne hxy]
        refine ⟨sD, trD ++ [.diff], by simp; omega, ?_, ?_⟩
        · rw [hdrop]; exact hvD.append (.diff hxy .nil)
        · simp [traceEditCost_append, traceEditCost, EditOp.editCost, hcD, h1, hsub1]
    · have hvI : ValidGlobalTrace (qs ++ [x]) (((ts ++ [y]).drop sU) ++ []) (trU ++ [.ins]) :=
        hvU.append (.ins .nil)
      simp only [List.append_nil] at hvI
      refine ⟨sU, trU ++ [.ins], hsU, hvI, ?_⟩
      simp [traceEditCost_append, traceEditCost, EditOp.editCost, hcU, h2, Nat.add_comm]
    · have hdrop : (ts ++ [y]).drop sL = ts.drop sL ++ [y] :=
        List.drop_append_of_le_length hsL
      have hvDel : ValidGlobalTrace ((qs ++ [x]) ++ []) ((ts ++ [y]).drop sL) (trL ++ [.del]) := by
        rw [hdrop]; exact hvL.append (.del .nil)
      simp only [List.append_nil] at hvDel
      refine ⟨sL, trL ++ [.del], by simp; omega, hvDel, ?_⟩
      simp [traceEditCost_append, traceEditCost, EditOp.editCost, hcL, h3, Nat.add_comm]
  · intro s tr hs hv
    by_cases hse : s = ts.length + 1
    · -- Suffix is empty (`(ts ++ [y]).drop (ts.length + 1) = []`), so `tr` ends with `.ins`
      have hdrop_nil : (ts ++ [y]).drop s = [] := by
        rw [hse]
        have hlen_app : (ts ++ [y]).length = ts.length + 1 := by simp
        rw [← hlen_app, List.drop_length]
      rw [hdrop_nil] at hv
      have hrev := hv.reverse
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                 List.singleton_append] at hrev
      generalize htr_rev : tr.reverse = rtr at hrev
      cases hrev with
      | @ins _ _ _ trSub hr' =>
        have hvSub : ValidGlobalTrace qs ((ts ++ [y]).drop s) trSub.reverse := by
          rw [hdrop_nil]
          simpa [List.reverse_reverse] using hr'.reverse
        have hlb := hminU s _ hs hvSub
        have hcost : traceEditCost tr = 1 + traceEditCost trSub.reverse := by
          have hc := congrArg traceEditCost htr_rev
          simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost] at hc
          simpa [traceEditCost_reverse] using hc
        unfold best; omega
    · have hs_le : s ≤ ts.length := by simp at hs; omega
      have hdrop : (ts ++ [y]).drop s = ts.drop s ++ [y] :=
        List.drop_append_of_le_length hs_le
      rw [hdrop] at hv
      have hrev := hv.reverse
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
                 List.singleton_append] at hrev
      generalize htr_rev : tr.reverse = rtr at hrev
      cases hrev with
      | @eq _ _ _ _ trSub hxy hr' =>
        have hvSub : ValidGlobalTrace qs (ts.drop s) trSub.reverse := by
          simpa [List.reverse_reverse] using hr'.reverse
        have hlb := hminD s _ hs_le hvSub
        have hcost : traceEditCost tr = traceEditCost trSub.reverse := by
          have hc := congrArg traceEditCost htr_rev
          simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost, Nat.zero_add] at hc
          simpa [traceEditCost_reverse] using hc
        have hsub0 : sub = 0 := by simp [sub, hxy]
        unfold best; omega
      | @diff _ _ _ _ trSub hxy hr' =>
        have hvSub : ValidGlobalTrace qs (ts.drop s) trSub.reverse := by
          simpa [List.reverse_reverse] using hr'.reverse
        have hlb := hminD s _ hs_le hvSub
        have hcost : traceEditCost tr = 1 + traceEditCost trSub.reverse := by
          have hc := congrArg traceEditCost htr_rev
          simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost] at hc
          simpa [traceEditCost_reverse] using hc
        have hsub1 : sub = 1 := by simp [sub, beq_false_of_ne hxy]
        unfold best; omega
      | @ins _ _ _ trSub hr' =>
        have hvSub : ValidGlobalTrace qs ((ts ++ [y]).drop s) trSub.reverse := by
          rw [hdrop]
          simpa [List.reverse_cons, List.reverse_reverse] using hr'.reverse
        have hlb := hminU s _ hs hvSub
        have hcost : traceEditCost tr = 1 + traceEditCost trSub.reverse := by
          have hc := congrArg traceEditCost htr_rev
          simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost] at hc
          simpa [traceEditCost_reverse] using hc
        unfold best; omega
      | @del _ _ _ trSub hr' =>
        have hvSub : ValidGlobalTrace (qs ++ [x]) (ts.drop s) trSub.reverse := by
          simpa [List.reverse_cons, List.reverse_reverse] using hr'.reverse
        have hlb := hminL s _ hs_le hvSub
        have hcost : traceEditCost tr = 1 + traceEditCost trSub.reverse := by
          have hc := congrArg traceEditCost htr_rev
          simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost] at hc
          simpa [traceEditCost_reverse] using hc
        unfold best; omega

end IsOptimalSuffixEdit

end LeanAlign.Spec
