import LeanAlign.Kernel
import LeanAlign.Spec.Scoring

namespace LeanAlign.Spec

open LeanAlign.Kernel

/-!
# Layer 1 Extension: Declarative Gotoh Global (`NW`) & Local (`SW`) Specifications

Establishes algorithm-independent optimality specifications for affine-gap global alignment
(`IsOptimalAffineGlobal`) and local alignment with `'S'` soft-clipping (`IsOptimalAffineLocal`),
together with specification self-consistency meta-theorems:
- Uniqueness of optimal global and local scores
- Local alignment non-negative lower bound (`0 ≤ s`, via empty substring witness)
- Exact empty-sequence global boundary scores (`-g(|t|)` and `-g(|q|)`, preventing textbook
  Gotoh row-0 / column-0 initialization errors)
- Gap coalescing optimality (`g(k₁) + g(k₂) = g(k₁ + k₂) + gapOpen` for `k₁, k₂ ≥ 1`)
-/

/-- Substitution function induced by simple match/mismatch parameters. -/
def AffineScoring.subFn (cfg : AffineScoring) (a b : UInt8) : Int :=
  if a == b then cfg.matchScore else -(Int.ofNat cfg.mismatchPenalty)

@[simp]
theorem affineGapPenalty_eq_cost (o e k : Nat) :
    affineGapPenalty o e k = affineGapCost o e k := rfl

/-- Exact score of a local alignment trace `fullTr` over `(qs, subslice ts tStart tEnd)`. -/
def localTraceScore (sub : UInt8 → UInt8 → Int) (gapOpen gapExtend : Nat)
    (qs ts : List UInt8) (tStart tEnd : Nat) (fullTr : Trace) : Int :=
  traceAffineScore sub gapOpen gapExtend qs (subslice ts tStart tEnd) fullTr

/-- Declarative mathematical specification of optimal affine-gap global alignment (`NW`):
    1. Reachability: there exists a valid global trace achieving affine score `s`.
    2. Maximality: every valid global trace has affine score at most `s`. -/
def IsOptimalAffineGlobal (sub : UInt8 → UInt8 → Int) (gapOpen gapExtend : Nat)
    (qs ts : List UInt8) (s : Int) : Prop :=
  (∃ tr : Trace, ValidGlobalTrace qs ts tr ∧
    traceAffineScore sub gapOpen gapExtend qs ts tr = s) ∧
  (∀ tr' : Trace, ValidGlobalTrace qs ts tr' →
    traceAffineScore sub gapOpen gapExtend qs ts tr' ≤ s)

/-- Declarative mathematical specification of optimal affine-gap local alignment (`SW`):
    1. Reachability: there exist valid 0-based half-open intervals `[qStart, qEnd)`,
       `[tStart, tEnd)` and a `'S'`-wrapped local trace `fullTr` achieving score `s`.
    2. Maximality: every valid local trace over any query/target subinterval has score `≤ s`. -/
def IsOptimalAffineLocal (sub : UInt8 → UInt8 → Int) (gapOpen gapExtend : Nat)
    (qs ts : List UInt8) (s : Int) : Prop :=
  (∃ (qStart qEnd tStart tEnd : Nat) (fullTr : Trace),
    ValidLocalTrace qs ts qStart qEnd tStart tEnd fullTr ∧
    localTraceScore sub gapOpen gapExtend qs ts tStart tEnd fullTr = s) ∧
  (∀ (qStart' qEnd' tStart' tEnd' : Nat) (fullTr' : Trace),
    ValidLocalTrace qs ts qStart' qEnd' tStart' tEnd' fullTr' →
    localTraceScore sub gapOpen gapExtend qs ts tStart' tEnd' fullTr' ≤ s)

/-! ## Meta-Theorems: Uniqueness, Empty Boundaries, Non-Negativity & Coalescing -/

/-- Exact gap-open saving when coalescing two non-empty gaps of the same type (`k₁, k₂ ≥ 1`). -/
theorem affineGapCost_coalesce_saving (o e k₁ k₂ : Nat) (h₁ : k₁ ≥ 1) (h₂ : k₂ ≥ 1) :
    affineGapCost o e k₁ + affineGapCost o e k₂ = affineGapCost o e (k₁ + k₂) + o := by
  have hk₁ : (k₁ == 0) = false := beq_false_of_ne (by omega)
  have hk₂ : (k₂ == 0) = false := beq_false_of_ne (by omega)
  have hk₁₂ : (k₁ + k₂ == 0) = false := beq_false_of_ne (by omega)
  simp only [affineGapCost, hk₁, hk₂, hk₁₂, Bool.false_eq_true, ↓reduceIte, Nat.left_distrib]
  omega

/-- Coalescing subadditivity on costs: `g(k₁ + k₂) ≤ g(k₁) + g(k₂)` for all `k₁, k₂ : Nat`. -/
theorem affineGapCost_coalesce (o e k₁ k₂ : Nat) :
    affineGapCost o e (k₁ + k₂) ≤ affineGapCost o e k₁ + affineGapCost o e k₂ :=
  affineGapPenalty_subadd o e k₁ k₂

/-- Coalescing superadditivity on similarity scores: merging two gaps into one never decreases
    alignment score (`-g(k₁) + -g(k₂) ≤ -g(k₁ + k₂)`), gaining `+gapOpen` when both `k₁, k₂ ≥ 1`. -/
theorem affineGapScore_coalesce (o e k₁ k₂ : Nat) :
    -(Int.ofNat (affineGapCost o e k₁)) + -(Int.ofNat (affineGapCost o e k₂)) ≤
      -(Int.ofNat (affineGapCost o e (k₁ + k₂))) := by
  have hsub := affineGapCost_coalesce o e k₁ k₂
  simp only [Int.ofNat_eq_natCast]
  omega

private theorem validGlobalTrace_empty_left_unique {ts : List UInt8} {tr : Trace}
    (hv : ValidGlobalTrace [] ts tr) : tr = List.replicate ts.length .del := by
  generalize hq : ([] : List UInt8) = qs at hv
  induction hv with
  | nil => rfl
  | eq _ _ _ => cases hq
  | diff _ _ _ => cases hq
  | ins _ _ => cases hq
  | del _ ih =>
    simp [List.replicate_succ, ih hq]

private theorem validGlobalTrace_empty_right_unique {qs : List UInt8} {tr : Trace}
    (hv : ValidGlobalTrace qs [] tr) : tr = List.replicate qs.length .ins := by
  generalize ht : ([] : List UInt8) = ts at hv
  induction hv with
  | nil => rfl
  | eq _ _ _ => cases ht
  | diff _ _ _ => cases ht
  | ins _ ih =>
    simp [List.replicate_succ, ih ht]
  | del _ _ => cases ht

namespace IsOptimalAffineGlobal

/-- Uniqueness of the declarative optimal global affine score. -/
theorem unique {sub : UInt8 → UInt8 → Int} {o e : Nat} {qs ts : List UInt8} {s₁ s₂ : Int}
    (h₁ : IsOptimalAffineGlobal sub o e qs ts s₁)
    (h₂ : IsOptimalAffineGlobal sub o e qs ts s₂) : s₁ = s₂ := by
  rcases h₁ with ⟨⟨tr₁, hv₁, hs₁⟩, hmax₁⟩
  rcases h₂ with ⟨⟨tr₂, hv₂, hs₂⟩, hmax₂⟩
  have hle₁ := hmax₁ tr₂ hv₂
  have hle₂ := hmax₂ tr₁ hv₁
  omega

/-- Empty-vs-empty global boundary: optimal score of `([], [])` is `0`. -/
theorem empty_both (sub : UInt8 → UInt8 → Int) (o e : Nat) :
    IsOptimalAffineGlobal sub o e [] [] 0 := by
  refine ⟨⟨[], .nil, by simp [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]⟩, ?_⟩
  intro tr' hv'
  have heq := validGlobalTrace_empty_left_unique hv'
  subst heq
  simp [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]

/-- Empty-query global boundary (`[]` vs `ts`): optimal score is `-g(ts.length)`.
    Rules out Gotoh row-0 boundary initialization errors (`0` at `j = 0`, `-(o + e * j)` for `j ≥ 1`). -/
theorem empty_left (sub : UInt8 → UInt8 → Int) (o e : Nat) (ts : List UInt8) :
    IsOptimalAffineGlobal sub o e [] ts (-(Int.ofNat (affineGapCost o e ts.length))) := by
  have hscore : traceAffineScore sub o e [] ts (List.replicate ts.length .del) =
      -(Int.ofNat (affineGapCost o e ts.length)) := by
    simp [traceAffineScore]
  refine ⟨⟨List.replicate ts.length .del, ValidGlobalTrace.empty_left_replicate ts, hscore⟩, ?_⟩
  intro tr' hv'
  have heq := validGlobalTrace_empty_left_unique hv'
  rw [heq, hscore]
  exact Int.le_refl _

/-- Empty-target global boundary (`qs` vs `[]`): optimal score is `-g(qs.length)`.
    Rules out Gotoh column-0 boundary initialization errors (`0` at `i = 0`, `-(o + e * i)` for `i ≥ 1`). -/
theorem empty_right (sub : UInt8 → UInt8 → Int) (o e : Nat) (qs : List UInt8) :
    IsOptimalAffineGlobal sub o e qs [] (-(Int.ofNat (affineGapCost o e qs.length))) := by
  have hscore : traceAffineScore sub o e qs [] (List.replicate qs.length .ins) =
      -(Int.ofNat (affineGapCost o e qs.length)) := by
    simp [traceAffineScore]
  refine ⟨⟨List.replicate qs.length .ins, ValidGlobalTrace.empty_right_replicate qs, hscore⟩, ?_⟩
  intro tr' hv'
  have heq := validGlobalTrace_empty_right_unique hv'
  rw [heq, hscore]
  exact Int.le_refl _

end IsOptimalAffineGlobal

namespace IsOptimalAffineLocal

/-- Uniqueness of the declarative optimal local affine score. -/
theorem unique {sub : UInt8 → UInt8 → Int} {o e : Nat} {qs ts : List UInt8} {s₁ s₂ : Int}
    (h₁ : IsOptimalAffineLocal sub o e qs ts s₁)
    (h₂ : IsOptimalAffineLocal sub o e qs ts s₂) : s₁ = s₂ := by
  rcases h₁ with ⟨⟨qs₁, qe₁, ts₁, te₁, tr₁, hv₁, hs₁⟩, hmax₁⟩
  rcases h₂ with ⟨⟨qs₂, qe₂, ts₂, te₂, tr₂, hv₂, hs₂⟩, hmax₂⟩
  have hle₁ := hmax₁ qs₂ qe₂ ts₂ te₂ tr₂ hv₂
  have hle₂ := hmax₂ qs₁ qe₁ ts₁ te₁ tr₁ hv₁
  omega

/-- Non-negative lower bound for Smith-Waterman local alignment (`0 ≤ s`), guaranteed by
    the valid empty local alignment (`[0, 0)` vs `[0, 0)` with all-`'S'` query soft-clip). -/
theorem nonneg {sub : UInt8 → UInt8 → Int} {o e : Nat} {qs ts : List UInt8} {s : Int}
    (h : IsOptimalAffineLocal sub o e qs ts s) : 0 ≤ s := by
  rcases h with ⟨_, hmax⟩
  rcases empty_local_valid_and_zero sub o e qs ts with ⟨hv0, hs0⟩
  have hle := hmax 0 0 0 0 (wrapSoftClips qs.length 0 0 []) hv0
  unfold localTraceScore at hle
  omega

/-- Core substring bound: any valid global trace over any subinterval `(subslice qs qStart qEnd,
    subslice ts tStart tEnd)` has affine score at most the optimal local score `s`. -/
theorem core_le {sub : UInt8 → UInt8 → Int} {o e : Nat} {qs ts : List UInt8} {s : Int}
    (h : IsOptimalAffineLocal sub o e qs ts s)
    {qStart qEnd tStart tEnd : Nat} {coreTr : Trace}
    (hq1 : qStart ≤ qEnd) (hq2 : qEnd ≤ qs.length)
    (ht1 : tStart ≤ tEnd) (ht2 : tEnd ≤ ts.length)
    (hvCore : ValidGlobalTrace (subslice qs qStart qEnd) (subslice ts tStart tEnd) coreTr) :
    traceAffineScore sub o e (subslice qs qStart qEnd) (subslice ts tStart tEnd) coreTr ≤ s := by
  rcases h with ⟨_, hmax⟩
  have hvLocal : ValidLocalTrace qs ts qStart qEnd tStart tEnd
      (wrapSoftClips qs.length qStart qEnd coreTr) :=
    ⟨hq1, hq2, ht1, ht2, ⟨coreTr, hvCore, rfl⟩⟩
  have hle := hmax qStart qEnd tStart tEnd (wrapSoftClips qs.length qStart qEnd coreTr) hvLocal
  unfold localTraceScore at hle
  rw [traceAffineScore_wrapSoftClips sub o e qs ts qStart qEnd tStart tEnd hq1 hq2 coreTr hvCore] at hle
  exact hle

/-- Empty-query local boundary: optimal local score of `([], ts)` is `0`. -/
theorem empty_left (sub : UInt8 → UInt8 → Int) (o e : Nat) (ts : List UInt8) :
    IsOptimalAffineLocal sub o e [] ts 0 := by
  rcases empty_local_valid_and_zero sub o e [] ts with ⟨hv0, hs0⟩
  refine ⟨⟨0, 0, 0, 0, wrapSoftClips ([] : List UInt8).length 0 0 [], hv0, hs0⟩, ?_⟩
  intro qStart qEnd tStart tEnd fullTr hv
  rcases hv with ⟨hq1, hq2, _, _, ⟨coreTr, hvCore, hfull⟩⟩
  have hqs0 : qStart = 0 ∧ qEnd = 0 := by simp at hq2; omega
  rcases hqs0 with ⟨rfl, rfl⟩
  unfold localTraceScore
  rw [hfull, traceAffineScore_wrapSoftClips sub o e [] ts 0 0 tStart tEnd (Nat.le_refl 0) (Nat.le_refl 0) coreTr hvCore]
  simp only [subslice_empty] at hvCore ⊢
  have hrep := validGlobalTrace_empty_left_unique hvCore
  rw [hrep]
  simp [traceAffineScore]

/-- Empty-target local boundary: optimal local score of `(qs, [])` is `0`. -/
theorem empty_right (sub : UInt8 → UInt8 → Int) (o e : Nat) (qs : List UInt8) :
    IsOptimalAffineLocal sub o e qs [] 0 := by
  rcases empty_local_valid_and_zero sub o e qs [] with ⟨hv0, hs0⟩
  refine ⟨⟨0, 0, 0, 0, wrapSoftClips qs.length 0 0 [], hv0, hs0⟩, ?_⟩
  intro qStart qEnd tStart tEnd fullTr hv
  rcases hv with ⟨hq1, hq2, ht1, ht2, ⟨coreTr, hvCore, hfull⟩⟩
  have hts0 : tStart = 0 ∧ tEnd = 0 := by simp at ht2; omega
  rcases hts0 with ⟨rfl, rfl⟩
  unfold localTraceScore
  rw [hfull, traceAffineScore_wrapSoftClips sub o e qs [] qStart qEnd 0 0 hq1 hq2 coreTr hvCore]
  simp only [subslice_empty] at hvCore ⊢
  have hrep := validGlobalTrace_empty_right_unique hvCore
  rw [hrep]
  simp [traceAffineScore]

end IsOptimalAffineLocal

end LeanAlign.Spec
