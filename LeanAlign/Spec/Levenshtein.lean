import LeanAlign.Kernel

namespace LeanAlign.Spec

open LeanAlign.Kernel

/-!
# Layer 1: Declarative Levenshtein Specification & Meta-Theorems

Defines optimal global edit distance declaratively via reachability and minimality
over `ValidGlobalTrace`, and proves specification self-consistency meta-theorems
(uniqueness, identity of indiscernibles `d(q,t) = 0 ↔ q = t`, symmetry, triangle
inequality, boundary evaluations, and Bellman optimality principle).
-/

/-- Declarative mathematical specification of Levenshtein edit distance:
    1. Reachability: at least one valid global trace achieves cost `d`.
    2. Minimality: every valid global trace has cost at least `d`. -/
def IsOptimalEditDistance (qs ts : List UInt8) (d : Nat) : Prop :=
  (∃ tr : Trace, ValidGlobalTrace qs ts tr ∧ traceEditCost tr = d) ∧
  (∀ tr' : Trace, ValidGlobalTrace qs ts tr' → d ≤ traceEditCost tr')

namespace IsOptimalEditDistance

/-- Uniqueness of the declarative optimal edit distance. -/
theorem unique {qs ts : List UInt8} {d₁ d₂ : Nat}
    (h₁ : IsOptimalEditDistance qs ts d₁)
    (h₂ : IsOptimalEditDistance qs ts d₂) : d₁ = d₂ := by
  rcases h₁ with ⟨⟨tr₁, hv₁, hc₁⟩, hmin₁⟩
  rcases h₂ with ⟨⟨tr₂, hv₂, hc₂⟩, hmin₂⟩
  have hle₁ : d₁ ≤ traceEditCost tr₂ := hmin₁ tr₂ hv₂
  have hle₂ : d₂ ≤ traceEditCost tr₁ := hmin₂ tr₁ hv₁
  omega

/-- Reflexivity: `d(qs, qs) = 0`. -/
theorem self (qs : List UInt8) : IsOptimalEditDistance qs qs 0 := by
  refine ⟨⟨List.replicate qs.length .eq, ValidGlobalTrace.refl qs, traceEditCost_replicate_eq qs.length⟩, ?_⟩
  intro _ _
  exact Nat.zero_le _

/-- Identity of indiscernibles: `d(qs, ts) = 0 ↔ qs = ts`. -/
theorem eq_zero_iff (qs ts : List UInt8) :
    IsOptimalEditDistance qs ts 0 ↔ qs = ts := by
  constructor
  · rintro ⟨⟨tr, hv, hc⟩, _⟩
    exact hv.zero_cost_eq hc
  · intro heq
    subst heq
    exact self qs

/-- Symmetry: `d(qs, ts) = d(ts, qs)`. -/
theorem symm {qs ts : List UInt8} {d : Nat}
    (h : IsOptimalEditDistance qs ts d) : IsOptimalEditDistance ts qs d := by
  rcases h with ⟨⟨tr, hv, hc⟩, hmin⟩
  refine ⟨⟨tr.map EditOp.swap, hv.swap, by simpa using hc⟩, ?_⟩
  intro tr' hv'
  have hdual : ValidGlobalTrace qs ts (tr'.map EditOp.swap) := hv'.swap
  have hle := hmin (tr'.map EditOp.swap) hdual
  simpa using hle

theorem symm_iff (qs ts : List UInt8) (d : Nat) :
    IsOptimalEditDistance qs ts d ↔ IsOptimalEditDistance ts qs d :=
  ⟨symm, symm⟩

/-- Triangle inequality: `d(xs, zs) ≤ d(xs, ys) + d(ys, zs)`. -/
theorem triangle {xs ys zs : List UInt8} {d₁ d₂ d₃ : Nat}
    (h₁ : IsOptimalEditDistance xs ys d₁)
    (h₂ : IsOptimalEditDistance ys zs d₂)
    (h₃ : IsOptimalEditDistance xs zs d₃) :
    d₃ ≤ d₁ + d₂ := by
  rcases h₁ with ⟨⟨tr₁, hv₁, hc₁⟩, _⟩
  rcases h₂ with ⟨⟨tr₂, hv₂, hc₂⟩, _⟩
  rcases h₃ with ⟨_, hmin₃⟩
  rcases ValidGlobalTrace.compose hv₁ hv₂ with ⟨tr₃, hv₃, hcost₃⟩
  have hle := hmin₃ tr₃ hv₃
  omega

/-- Empty query boundary: `d([], ts) = ts.length`. -/
theorem empty_left (ts : List UInt8) :
    IsOptimalEditDistance [] ts ts.length := by
  refine ⟨⟨List.replicate ts.length .del,
           ValidGlobalTrace.empty_left_replicate ts,
           traceEditCost_replicate_del ts.length⟩, ?_⟩
  intro tr' hv'
  exact hv'.empty_left_cost_lb

/-- Empty target boundary: `d(qs, []) = qs.length`. -/
theorem empty_right (qs : List UInt8) :
    IsOptimalEditDistance qs [] qs.length := by
  refine ⟨⟨List.replicate qs.length .ins,
           ValidGlobalTrace.empty_right_replicate qs,
           traceEditCost_replicate_ins qs.length⟩, ?_⟩
  intro tr' hv'
  exact hv'.empty_right_cost_lb

/-- Upper bound: optimal edit distance never exceeds `qs.length + ts.length`. -/
theorem le_length_add {qs ts : List UInt8} {d : Nat}
    (h : IsOptimalEditDistance qs ts d) :
    d ≤ qs.length + ts.length := by
  rcases h with ⟨_, hmin⟩
  have htr : ValidGlobalTrace (qs ++ []) ([] ++ ts)
      (List.replicate qs.length .ins ++ List.replicate ts.length .del) :=
    (ValidGlobalTrace.empty_right_replicate qs).append (ValidGlobalTrace.empty_left_replicate ts)
  simp only [List.append_nil, List.nil_append] at htr
  have hle := hmin _ htr
  simp only [traceEditCost_append, traceEditCost_replicate_ins, traceEditCost_replicate_del] at hle
  exact hle

/-- Bellman optimality principle on sequence suffixes (`qs ++ [x]`, `ts ++ [y]`):
    combines diagonal, insertion (`up`), and deletion (`left`) optimal subproblems. -/
theorem snoc_step {qs ts : List UInt8} {x y : UInt8} {dDiag dUp dLeft : Nat}
    (hDiag : IsOptimalEditDistance qs ts dDiag)
    (hUp   : IsOptimalEditDistance qs (ts ++ [y]) dUp)
    (hLeft : IsOptimalEditDistance (qs ++ [x]) ts dLeft) :
    let sub := if x == y then 0 else 1
    let best := min (dDiag + sub) (min (dUp + 1) (dLeft + 1))
    IsOptimalEditDistance (qs ++ [x]) (ts ++ [y]) best := by
  intro sub best
  rcases hDiag with ⟨⟨trDiag, hvDiag, hcDiag⟩, hminDiag⟩
  rcases hUp with ⟨⟨trUp, hvUp, hcUp⟩, hminUp⟩
  rcases hLeft with ⟨⟨trLeft, hvLeft, hcLeft⟩, hminLeft⟩
  refine ⟨?_, ?_⟩
  · -- 1. Reachability: construct explicit witness trace for whichever branch attains the minimum
    have hcases : best = dDiag + sub ∨ best = dUp + 1 ∨ best = dLeft + 1 := by
      unfold best
      omega
    rcases hcases with h1 | h2 | h3
    · by_cases hxy : x = y
      · have hsub0 : sub = 0 := by simp [sub, hxy]
        refine ⟨trDiag ++ [.eq], hvDiag.append (.eq hxy .nil), ?_⟩
        simp [traceEditCost_append, traceEditCost, EditOp.editCost, hcDiag, h1, hsub0]
      · have hsub1 : sub = 1 := by simp [sub, beq_false_of_ne hxy]
        refine ⟨trDiag ++ [.diff], hvDiag.append (.diff hxy .nil), ?_⟩
        simp [traceEditCost_append, traceEditCost, EditOp.editCost, hcDiag, h1, hsub1]
    · have hvIns : ValidGlobalTrace (qs ++ [x]) ((ts ++ [y]) ++ []) (trUp ++ [.ins]) :=
        hvUp.append (.ins .nil)
      simp only [List.append_nil] at hvIns
      refine ⟨trUp ++ [.ins], hvIns, ?_⟩
      simp [traceEditCost_append, traceEditCost, EditOp.editCost, hcUp, h2, Nat.add_comm]
    · have hvDel : ValidGlobalTrace ((qs ++ [x]) ++ []) (ts ++ [y]) (trLeft ++ [.del]) :=
        hvLeft.append (.del .nil)
      simp only [List.append_nil] at hvDel
      refine ⟨trLeft ++ [.del], hvDel, ?_⟩
      simp [traceEditCost_append, traceEditCost, EditOp.editCost, hcLeft, h3, Nat.add_comm]
  · -- 2. Minimality: invert the final edit operation via reversal
    intro tr hv
    have hrev := hv.reverse
    simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
               List.singleton_append] at hrev
    generalize htr_rev : tr.reverse = rtr at hrev
    cases hrev with
    | @eq _ _ _ _ trSub hxy hr' =>
      have hvSub : ValidGlobalTrace qs ts trSub.reverse := by
        simpa [List.reverse_reverse] using hr'.reverse
      have hlb := hminDiag _ hvSub
      have hcost : traceEditCost tr = traceEditCost trSub.reverse := by
        have hc := congrArg traceEditCost htr_rev
        simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost, Nat.zero_add] at hc
        simpa [traceEditCost_reverse] using hc
      have hsub0 : sub = 0 := by simp [sub, hxy]
      unfold best
      omega
    | @diff _ _ _ _ trSub hxy hr' =>
      have hvSub : ValidGlobalTrace qs ts trSub.reverse := by
        simpa [List.reverse_reverse] using hr'.reverse
      have hlb := hminDiag _ hvSub
      have hcost : traceEditCost tr = 1 + traceEditCost trSub.reverse := by
        have hc := congrArg traceEditCost htr_rev
        simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost] at hc
        simpa [traceEditCost_reverse] using hc
      have hsub1 : sub = 1 := by simp [sub, beq_false_of_ne hxy]
      unfold best
      omega
    | @ins _ _ _ trSub hr' =>
      have hvSub : ValidGlobalTrace qs (ts ++ [y]) trSub.reverse := by
        have h1 := hr'.reverse
        simpa [List.reverse_cons, List.reverse_reverse] using h1
      have hlb := hminUp _ hvSub
      have hcost : traceEditCost tr = 1 + traceEditCost trSub.reverse := by
        have hc := congrArg traceEditCost htr_rev
        simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost] at hc
        simpa [traceEditCost_reverse] using hc
      unfold best
      omega
    | @del _ _ _ trSub hr' =>
      have hvSub : ValidGlobalTrace (qs ++ [x]) ts trSub.reverse := by
        have h1 := hr'.reverse
        simpa [List.reverse_cons, List.reverse_reverse] using h1
      have hlb := hminLeft _ hvSub
      have hcost : traceEditCost tr = 1 + traceEditCost trSub.reverse := by
        have hc := congrArg traceEditCost htr_rev
        simp only [traceEditCost_reverse, traceEditCost, EditOp.editCost] at hc
        simpa [traceEditCost_reverse] using hc
      unfold best
      omega

end IsOptimalEditDistance

end LeanAlign.Spec
