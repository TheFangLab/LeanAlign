namespace LeanAlign.Kernel

/-!
# Layer 0: `TraceKernel` — Unified Path Semantics

Algorithm-independent semantic kernel defining atomic edit operations (`EditOp`),
unexpanded alignment paths (`Trace`), classic SAM `'M'` operations (`ClassicOp`),
declarative path validity (`ValidGlobalTrace`), unit edit cost (`traceEditCost`),
and foundational structural lemmas (identity, reversal, symmetry, and composition).
-/

/-- Atomic Extended SAM CIGAR operation codes. -/
inductive EditOp where
  | eq   -- '=' : 1 query byte, 1 target byte, identical bases (cost 0)
  | diff -- 'X' : 1 query byte, 1 target byte, substitution mismatch (cost 1)
  | ins  -- 'I' : 1 query byte, 0 target bytes, insertion relative to target (cost 1)
  | del  -- 'D' : 0 query bytes, 1 target byte, deletion from target (cost 1)
  | soft -- 'S' : 1 query byte, 0 target bytes, soft clip (local/semi-global modes)
  deriving DecidableEq, Repr, Inhabited

/-- Unexpanded sequence of atomic Extended CIGAR operations. -/
abbrev Trace := List EditOp

/-- Classic SAM CIGAR operation codes where `'='` and `'X'` fold into `'M'`. -/
inductive ClassicOp where
  | matchOp -- 'M' : 1 query byte, 1 target byte (match or mismatch)
  | ins     -- 'I' : 1 query byte, 0 target bytes
  | del     -- 'D' : 0 query bytes, 1 target byte
  | soft    -- 'S' : 1 query byte, 0 target bytes
  deriving DecidableEq, Repr, Inhabited

namespace EditOp

def toChar : EditOp → Char
  | .eq   => '='
  | .diff => 'X'
  | .ins  => 'I'
  | .del  => 'D'
  | .soft => 'S'

def ofChar? : Char → Option EditOp
  | '=' => some .eq
  | 'X' => some .diff
  | 'I' => some .ins
  | 'D' => some .del
  | 'S' => some .soft
  | _   => none

def queryStep : EditOp → Nat
  | .eq   => 1
  | .diff => 1
  | .ins  => 1
  | .del  => 0
  | .soft => 1

def targetStep : EditOp → Nat
  | .eq   => 1
  | .diff => 1
  | .ins  => 0
  | .del  => 1
  | .soft => 0

def editCost : EditOp → Nat
  | .eq   => 0
  | .diff => 1
  | .ins  => 1
  | .del  => 1
  | .soft => 0

/-- Dual operation swapping query and target roles (`ins <-> del`). -/
def swap : EditOp → EditOp
  | .eq   => .eq
  | .diff => .diff
  | .ins  => .del
  | .del  => .ins
  | .soft => .soft

/-- Fold `'='` and `'X'` into classic SAM `'M'`. -/
def toClassic : EditOp → ClassicOp
  | .eq   => .matchOp
  | .diff => .matchOp
  | .ins  => .ins
  | .del  => .del
  | .soft => .soft

@[simp]
theorem swap_editCost (op : EditOp) : op.swap.editCost = op.editCost := by
  cases op <;> rfl

end EditOp

namespace ClassicOp

def toChar : ClassicOp → Char
  | .matchOp => 'M'
  | .ins     => 'I'
  | .del     => 'D'
  | .soft    => 'S'

def queryStep : ClassicOp → Nat
  | .matchOp => 1
  | .ins     => 1
  | .del     => 0
  | .soft    => 1

def targetStep : ClassicOp → Nat
  | .matchOp => 1
  | .ins     => 0
  | .del     => 1
  | .soft    => 0

end ClassicOp

@[simp]
theorem editOp_toClassic_queryStep (op : EditOp) :
    op.toClassic.queryStep = op.queryStep := by
  cases op <;> rfl

@[simp]
theorem editOp_toClassic_targetStep (op : EditOp) :
    op.toClassic.targetStep = op.targetStep := by
  cases op <;> rfl

/-- Total Levenshtein edit cost of an unexpanded trace. -/
def traceEditCost : Trace → Nat
  | [] => 0
  | op :: rest => op.editCost + traceEditCost rest

/-- Total query bytes consumed by an unexpanded trace. -/
def traceQueryLen : Trace → Nat
  | [] => 0
  | op :: rest => op.queryStep + traceQueryLen rest

/-- Total target bytes consumed by an unexpanded trace. -/
def traceTargetLen : Trace → Nat
  | [] => 0
  | op :: rest => op.targetStep + traceTargetLen rest

@[simp]
theorem traceEditCost_nil : traceEditCost [] = 0 := rfl

@[simp]
theorem traceEditCost_cons (op : EditOp) (tr : Trace) :
    traceEditCost (op :: tr) = op.editCost + traceEditCost tr := rfl

@[simp]
theorem traceEditCost_append (tr₁ tr₂ : Trace) :
    traceEditCost (tr₁ ++ tr₂) = traceEditCost tr₁ + traceEditCost tr₂ := by
  induction tr₁ with
  | nil => simp [traceEditCost]
  | cons op rest ih => simp [traceEditCost, ih, Nat.add_assoc]

@[simp]
theorem traceEditCost_reverse (tr : Trace) :
    traceEditCost tr.reverse = traceEditCost tr := by
  induction tr with
  | nil => rfl
  | cons op rest ih =>
    simp [List.reverse_cons, traceEditCost_append, ih, traceEditCost, Nat.add_comm]

@[simp]
theorem traceEditCost_map_swap (tr : Trace) :
    traceEditCost (tr.map EditOp.swap) = traceEditCost tr := by
  induction tr with
  | nil => rfl
  | cons op rest ih => simp [traceEditCost, ih]

@[simp]
theorem traceEditCost_replicate_eq (n : Nat) :
    traceEditCost (List.replicate n EditOp.eq) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, EditOp.editCost, ih]

@[simp]
theorem traceEditCost_replicate_ins (n : Nat) :
    traceEditCost (List.replicate n EditOp.ins) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, EditOp.editCost, ih]; omega

@[simp]
theorem traceEditCost_replicate_del (n : Nat) :
    traceEditCost (List.replicate n EditOp.del) = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, EditOp.editCost, ih]; omega

/-- Declarative validity relation for global end-to-end alignments over byte lists.
    Soft-clipping (`EditOp.soft`) is intentionally excluded from global traces. -/
inductive ValidGlobalTrace : List UInt8 → List UInt8 → Trace → Prop where
  | nil : ValidGlobalTrace [] [] []
  | eq {x y : UInt8} {qs ts : List UInt8} {tr : Trace} :
      x = y →
      ValidGlobalTrace qs ts tr →
      ValidGlobalTrace (x :: qs) (y :: ts) (.eq :: tr)
  | diff {x y : UInt8} {qs ts : List UInt8} {tr : Trace} :
      x ≠ y →
      ValidGlobalTrace qs ts tr →
      ValidGlobalTrace (x :: qs) (y :: ts) (.diff :: tr)
  | ins {x : UInt8} {qs ts : List UInt8} {tr : Trace} :
      ValidGlobalTrace qs ts tr →
      ValidGlobalTrace (x :: qs) ts (.ins :: tr)
  | del {y : UInt8} {qs ts : List UInt8} {tr : Trace} :
      ValidGlobalTrace qs ts tr →
      ValidGlobalTrace qs (y :: ts) (.del :: tr)

namespace ValidGlobalTrace

theorem queryLen_eq {qs ts : List UInt8} {tr : Trace}
    (h : ValidGlobalTrace qs ts tr) : traceQueryLen tr = qs.length := by
  induction h with
  | nil => rfl
  | eq _ _ ih => simp [traceQueryLen, EditOp.queryStep, ih]; omega
  | diff _ _ ih => simp [traceQueryLen, EditOp.queryStep, ih]; omega
  | ins _ ih => simp [traceQueryLen, EditOp.queryStep, ih]; omega
  | del _ ih => simp [traceQueryLen, EditOp.queryStep, ih]

theorem targetLen_eq {qs ts : List UInt8} {tr : Trace}
    (h : ValidGlobalTrace qs ts tr) : traceTargetLen tr = ts.length := by
  induction h with
  | nil => rfl
  | eq _ _ ih => simp [traceTargetLen, EditOp.targetStep, ih]; omega
  | diff _ _ ih => simp [traceTargetLen, EditOp.targetStep, ih]; omega
  | ins _ ih => simp [traceTargetLen, EditOp.targetStep, ih]
  | del _ ih => simp [traceTargetLen, EditOp.targetStep, ih]; omega

theorem append {qs₁ ts₁ qs₂ ts₂ : List UInt8} {tr₁ tr₂ : Trace}
    (h₁ : ValidGlobalTrace qs₁ ts₁ tr₁) (h₂ : ValidGlobalTrace qs₂ ts₂ tr₂) :
    ValidGlobalTrace (qs₁ ++ qs₂) (ts₁ ++ ts₂) (tr₁ ++ tr₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | eq hxy _ ih => exact .eq hxy ih
  | diff hxy _ ih => exact .diff hxy ih
  | ins _ ih => exact .ins ih
  | del _ ih => exact .del ih

theorem reverse {qs ts : List UInt8} {tr : Trace}
    (h : ValidGlobalTrace qs ts tr) :
    ValidGlobalTrace qs.reverse ts.reverse tr.reverse := by
  induction h with
  | nil => exact .nil
  | eq hxy _ ih =>
    simpa [List.reverse_cons] using ih.append (.eq hxy .nil)
  | diff hxy _ ih =>
    simpa [List.reverse_cons] using ih.append (.diff hxy .nil)
  | ins _ ih =>
    simpa [List.reverse_cons] using ih.append (.ins .nil)
  | del _ ih =>
    simpa [List.reverse_cons] using ih.append (.del .nil)

theorem refl (xs : List UInt8) :
    ValidGlobalTrace xs xs (List.replicate xs.length .eq) := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih => exact .eq rfl ih

theorem empty_left_replicate (ts : List UInt8) :
    ValidGlobalTrace [] ts (List.replicate ts.length .del) := by
  induction ts with
  | nil => exact .nil
  | cons y rest ih => exact .del ih

theorem empty_right_replicate (qs : List UInt8) :
    ValidGlobalTrace qs [] (List.replicate qs.length .ins) := by
  induction qs with
  | nil => exact .nil
  | cons x rest ih => exact .ins ih

theorem empty_left_cost_lb {ts : List UInt8} {tr : Trace}
    (h : ValidGlobalTrace [] ts tr) : ts.length ≤ traceEditCost tr := by
  generalize hq : ([] : List UInt8) = qs at h
  induction h with
  | nil => simp [traceEditCost]
  | eq _ _ _ => cases hq
  | diff _ _ _ => cases hq
  | ins _ _ => cases hq
  | del _ ih =>
    have hsub := ih hq
    simp [traceEditCost, EditOp.editCost]
    omega

theorem empty_right_cost_lb {qs : List UInt8} {tr : Trace}
    (h : ValidGlobalTrace qs [] tr) : qs.length ≤ traceEditCost tr := by
  generalize ht : ([] : List UInt8) = ts at h
  induction h with
  | nil => simp [traceEditCost]
  | eq _ _ _ => cases ht
  | diff _ _ _ => cases ht
  | ins _ ih =>
    have hsub := ih ht
    simp [traceEditCost, EditOp.editCost]
    omega
  | del _ _ => cases ht

theorem zero_cost_eq {qs ts : List UInt8} {tr : Trace}
    (h : ValidGlobalTrace qs ts tr) (hcost : traceEditCost tr = 0) : qs = ts := by
  induction h with
  | nil => rfl
  | eq hxy _ ih =>
    subst hxy
    simp [traceEditCost, EditOp.editCost] at hcost
    rw [ih hcost]
  | diff _ _ _ =>
    simp [traceEditCost, EditOp.editCost] at hcost
  | ins _ _ =>
    simp [traceEditCost, EditOp.editCost] at hcost
  | del _ _ =>
    simp [traceEditCost, EditOp.editCost] at hcost

theorem swap {qs ts : List UInt8} {tr : Trace}
    (h : ValidGlobalTrace qs ts tr) :
    ValidGlobalTrace ts qs (tr.map EditOp.swap) := by
  induction h with
  | nil => exact .nil
  | eq hxy _ ih => exact .eq hxy.symm ih
  | diff hxy _ ih => exact .diff (Ne.symm hxy) ih
  | ins _ ih => exact .del ih
  | del _ ih => exact .ins ih

private theorem compose_aux :
    (fuel : Nat) →
    ∀ {xs ys zs : List UInt8} {tr₁ tr₂ : Trace},
      tr₁.length + tr₂.length ≤ fuel →
      ValidGlobalTrace xs ys tr₁ →
      ValidGlobalTrace ys zs tr₂ →
      ∃ tr₃ : Trace, ValidGlobalTrace xs zs tr₃ ∧
        traceEditCost tr₃ ≤ traceEditCost tr₁ + traceEditCost tr₂
  | 0, _, _, _, tr₁, tr₂, hfuel, h₁, h₂ => by
    cases h₁ with
    | nil =>
      exact ⟨tr₂, h₂, by simp [traceEditCost]⟩
    | _ => simp at hfuel
  | fuel + 1, _, _, _, _, tr₂, hfuel, h₁, h₂ => by
    cases h₁ with
    | nil =>
      exact ⟨tr₂, h₂, by simp [traceEditCost]⟩
    | ins h₁' =>
      have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂
      refine ⟨.ins :: tr₃', .ins hv, ?_⟩
      simp [traceEditCost, EditOp.editCost]
      omega
    | del h₁' =>
      cases h₂ with
      | del h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel ⊢; omega) (.del h₁') h₂'
        refine ⟨.del :: tr₃', .del hv, ?_⟩
        simp [traceEditCost, EditOp.editCost] at hc ⊢
        omega
      | ins h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        refine ⟨tr₃', hv, ?_⟩
        simp [traceEditCost, EditOp.editCost]
        omega
      | eq _ h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        refine ⟨.del :: tr₃', .del hv, ?_⟩
        simp [traceEditCost, EditOp.editCost]
        omega
      | diff _ h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        refine ⟨.del :: tr₃', .del hv, ?_⟩
        simp [traceEditCost, EditOp.editCost]
        omega
    | eq hxy h₁' =>
      subst hxy
      cases h₂ with
      | del h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel ⊢; omega) (.eq rfl h₁') h₂'
        refine ⟨.del :: tr₃', .del hv, ?_⟩
        simp [traceEditCost, EditOp.editCost] at hc ⊢
        omega
      | ins h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        refine ⟨.ins :: tr₃', .ins hv, ?_⟩
        simp [traceEditCost, EditOp.editCost]
        omega
      | eq hxz h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        refine ⟨.eq :: tr₃', .eq hxz hv, ?_⟩
        simp [traceEditCost, EditOp.editCost]
        omega
      | diff hxz h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        refine ⟨.diff :: tr₃', .diff hxz hv, ?_⟩
        simp [traceEditCost, EditOp.editCost]
        omega
    | @diff x y _ _ _ hxy h₁' =>
      cases h₂ with
      | del h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel ⊢; omega) (.diff hxy h₁') h₂'
        refine ⟨.del :: tr₃', .del hv, ?_⟩
        simp [traceEditCost, EditOp.editCost] at hc ⊢
        omega
      | ins h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        refine ⟨.ins :: tr₃', .ins hv, ?_⟩
        simp [traceEditCost, EditOp.editCost]
        omega
      | eq hyz h₂' =>
        subst hyz
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        refine ⟨.diff :: tr₃', .diff hxy hv, ?_⟩
        simp [traceEditCost, EditOp.editCost]
        omega
      | @diff _ z _ _ _ _ h₂' =>
        have ⟨tr₃', hv, hc⟩ := compose_aux fuel (by simp at hfuel; omega) h₁' h₂'
        by_cases hxz : x = z
        · refine ⟨.eq :: tr₃', .eq hxz hv, ?_⟩
          simp [traceEditCost, EditOp.editCost]
          omega
        · refine ⟨.diff :: tr₃', .diff hxz hv, ?_⟩
          simp [traceEditCost, EditOp.editCost]
          omega

/-- Transitive composition of valid global traces with subadditive edit cost. -/
theorem compose {xs ys zs : List UInt8} {tr₁ tr₂ : Trace}
    (h₁ : ValidGlobalTrace xs ys tr₁) (h₂ : ValidGlobalTrace ys zs tr₂) :
    ∃ tr₃ : Trace, ValidGlobalTrace xs zs tr₃ ∧
      traceEditCost tr₃ ≤ traceEditCost tr₁ + traceEditCost tr₂ :=
  compose_aux (tr₁.length + tr₂.length) (Nat.le_refl _) h₁ h₂

/-- Length-difference lower bound: `||qs| - |ts|| ≤ traceEditCost tr` for every valid global trace. -/
theorem length_dist_le_cost {qs ts : List UInt8} {tr : Trace}
    (h : ValidGlobalTrace qs ts tr) :
    (qs.length - ts.length) + (ts.length - qs.length) ≤ traceEditCost tr := by
  induction h with
  | nil => simp [traceEditCost]
  | eq _ _ ih =>
    simp only [List.length_cons, traceEditCost, EditOp.editCost]
    omega
  | diff _ _ ih =>
    simp only [List.length_cons, traceEditCost, EditOp.editCost]
    omega
  | ins _ ih =>
    simp only [List.length_cons, traceEditCost, EditOp.editCost]
    omega
  | del _ ih =>
    simp only [List.length_cons, traceEditCost, EditOp.editCost]
    omega

private theorem splitAtQueryCons_aux {x : UInt8} {qsRest ts : List UInt8} {tr : Trace}
    (hv : ValidGlobalTrace (x :: qsRest) ts tr) :
    ∃ (j : Nat) (tr₁ tr₂ : Trace),
      j ≤ ts.length ∧
      tr = tr₁ ++ tr₂ ∧
      ValidGlobalTrace [x] (ts.take j) tr₁ ∧
      ValidGlobalTrace qsRest (ts.drop j) tr₂ := by
  generalize hq : (x :: qsRest) = qFull at hv
  induction hv with
  | nil => cases hq
  | @eq a b qs' ts' tr' hab hsub _ =>
    injection hq with hxa hqs
    subst hxa; subst hqs
    refine ⟨1, [.eq], tr', by simp, rfl, ?_, by simpa using hsub⟩
    simpa [List.take] using ValidGlobalTrace.eq hab .nil
  | @diff a b qs' ts' tr' hab hsub _ =>
    injection hq with hxa hqs
    subst hxa; subst hqs
    refine ⟨1, [.diff], tr', by simp, rfl, ?_, by simpa using hsub⟩
    simpa [List.take] using ValidGlobalTrace.diff hab .nil
  | @ins a qs' ts' tr' hsub _ =>
    injection hq with hxa hqs
    subst hxa; subst hqs
    exact ⟨0, [.ins], tr', Nat.zero_le _, rfl, .ins .nil, hsub⟩
  | @del b qs' ts' tr' hsub ih =>
    rcases ih hq with ⟨j', tr₁', tr₂', hj', htr', hv₁', hv₂'⟩
    refine ⟨j' + 1, .del :: tr₁', tr₂', by simp; omega, by simp [htr'], ?_, ?_⟩
    · simpa [List.take] using ValidGlobalTrace.del hv₁'
    · simpa [List.drop] using hv₂'

/-- Midpoint decomposition along any query split `qs = qs₁ ++ qs₂` (foundation for Hirschberg D&C):
    every valid global trace of `(qs₁ ++ qs₂, ts)` splits at some target index `j ≤ ts.length` into
    valid global sub-traces on `(qs₁, ts.take j)` and `(qs₂, ts.drop j)`. -/
theorem splitAtQueryAppend {qs₁ qs₂ ts : List UInt8} {tr : Trace}
    (hv : ValidGlobalTrace (qs₁ ++ qs₂) ts tr) :
    ∃ (j : Nat) (tr₁ tr₂ : Trace),
      j ≤ ts.length ∧
      tr = tr₁ ++ tr₂ ∧
      ValidGlobalTrace qs₁ (ts.take j) tr₁ ∧
      ValidGlobalTrace qs₂ (ts.drop j) tr₂ := by
  induction qs₁ generalizing ts tr with
  | nil =>
    exact ⟨0, [], tr, Nat.zero_le _, rfl, .nil, by simpa using hv⟩
  | cons x qs₁' ih =>
    simp only [List.cons_append] at hv
    rcases splitAtQueryCons_aux hv with ⟨j₁, trA, trB, hj₁, htrA, hvA, hvB⟩
    rcases ih hvB with ⟨j₂, trC, trD, hj₂, htrC, hvC, hvD⟩
    have hj_tot : j₁ + j₂ ≤ ts.length := by
      simp only [List.length_drop] at hj₂
      omega
    have htake_split : ts.take (j₁ + j₂) = ts.take j₁ ++ (ts.drop j₁).take j₂ :=
      List.take_add
    have hdrop_split : (ts.drop j₁).drop j₂ = ts.drop (j₁ + j₂) := by
      rw [List.drop_drop, Nat.add_comm]
    refine ⟨j₁ + j₂, trA ++ trC, trD, hj_tot, ?_, ?_, ?_⟩
    · rw [htrA, htrC, List.append_assoc]
    · rw [htake_split]
      exact hvA.append hvC
    · rw [← hdrop_split]
      exact hvD

end ValidGlobalTrace

end LeanAlign.Kernel
