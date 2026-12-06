import LeanAlign.Kernel.Basic
import LeanAlign.Kernel.RLE

namespace LeanAlign.Kernel

/-!
# Layer 0 Extension: Affine Gap Scoring, FSM-RLE Equivalence & Local Clipping Semantics

1. Defines precursor-state FSM gap penalties (`fsmGapPenalty`) alongside RLE run-length
   affine penalties (`rleGapPenalty`, using `g(0) = 0`, `g(k) = gapOpen + gapExtend * k`),
   and proves **100% equivalence**: `fsmGapPenalty o e tr = rleGapPenalty o e (traceToRuns tr)`.
2. Defines general substitution + affine gap path score `traceAffineScore` and proves
   exact append/snoc decomposition formulas for Gotoh dynamic programming.
3. Activates `EditOp.soft` (`'S'`) to define `ValidLocalTrace` over arbitrary query/target
   subintervals `[qStart, qEnd)` and `[tStart, tEnd)`, proving soft-clip score neutrality
   and empty-path zero score.
-/

/-- Run-length affine gap cost convention (`ksw2` / `minimap2` / `WFA2-lib`):
    `g(0) = 0` and `g(k) = gapOpen + gapExtend * k` for `k >= 1`. -/
def affineGapCost (gapOpen gapExtend k : Nat) : Nat :=
  if k == 0 then 0 else gapOpen + gapExtend * k

/-- Precursor state of the affine gap finite-state machine. -/
inductive GapState where
  | none -- start of trace, or immediately after '=', 'X', or 'S'
  | ins  -- immediately after 'I'
  | del  -- immediately after 'D'
  deriving DecidableEq, Repr, Inhabited

/-- Next `GapState` entered after emitting `op`. -/
def opNextGapState : EditOp → GapState
  | .ins => .ins
  | .del => .del
  | _    => .none

/-- Incremental gap penalty charged for a single `op` given precursor state `st`. -/
def stepGapCost (gapOpen gapExtend : Nat) (st : GapState) : EditOp → Nat
  | .ins => if st == .ins then gapExtend else gapOpen + gapExtend
  | .del => if st == .del then gapExtend else gapOpen + gapExtend
  | _    => 0

/-- Accumulate affine gap penalty left-to-right starting from precursor state `st`. -/
def fsmGapPenaltyAux (gapOpen gapExtend : Nat) (st : GapState) : Trace → Nat
  | [] => 0
  | op :: rest =>
    stepGapCost gapOpen gapExtend st op +
      fsmGapPenaltyAux gapOpen gapExtend (opNextGapState op) rest

/-- Total FSM affine gap penalty of a trace starting from `.none`. -/
def fsmGapPenalty (gapOpen gapExtend : Nat) (tr : Trace) : Nat :=
  fsmGapPenaltyAux gapOpen gapExtend .none tr

/-- Final `GapState` reached after scanning `tr` from initial state `st`. -/
def fsmEndState (st : GapState) : Trace → GapState
  | [] => st
  | op :: rest => fsmEndState (opNextGapState op) rest

/-- Gap penalty of a single RLE `CigarRun EditOp` using `g(k) = gapOpen + gapExtend * k`. -/
def runGapCost (gapOpen gapExtend : Nat) (r : CigarRun EditOp) : Nat :=
  match r.op with
  | .ins => affineGapCost gapOpen gapExtend r.len
  | .del => affineGapCost gapOpen gapExtend r.len
  | _    => 0

/-- Total RLE run-length affine gap penalty across a list of `CigarRun EditOp`s. -/
def rleGapPenalty (gapOpen gapExtend : Nat) : List (CigarRun EditOp) → Nat
  | [] => 0
  | r :: rs => runGapCost gapOpen gapExtend r + rleGapPenalty gapOpen gapExtend rs

/-! ## Proof of 100% Equivalence Between FSM Scoring and RLE `g(k)` Formula -/

private theorem traceToRuns_cons_shape (op : EditOp) (rest : Trace) :
    ∃ (k : Nat) (tail : List (CigarRun EditOp)),
      k ≥ 1 ∧ traceToRuns (op :: rest) = { len := k, op := op } :: tail := by
  simp only [traceToRuns, List.foldr_cons]
  cases h : rest.foldr (fun o acc => pushRun { len := 1, op := o } acc) [] with
  | nil =>
    exact ⟨1, [], Nat.le_refl 1, rfl⟩
  | cons r rs =>
    unfold pushRun
    simp only [Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    by_cases hop : op == r.op
    · have heq : op = r.op := beq_iff_eq.mp hop
      subst heq
      simp only [beq_self_eq_true, ↓reduceIte]
      exact ⟨1 + r.len, rs, by omega, rfl⟩
    · simp only [hop, Bool.false_eq_true, ↓reduceIte]
      exact ⟨1, r :: rs, Nat.le_refl 1, rfl⟩

private theorem stepGapCost_diff_op (o e : Nat) {op₁ op₂ : EditOp} (hne : op₁ ≠ op₂) :
    stepGapCost o e (opNextGapState op₁) op₂ = stepGapCost o e .none op₂ := by
  cases op₁ <;> cases op₂ <;> simp [opNextGapState, stepGapCost] at hne ⊢

/-- **FSM-to-RLE Equivalence Theorem**:
    Step-by-step finite-state-machine affine gap accumulation equals the run-length `g(k)` sum
    over `traceToRuns tr` for every `Trace`. -/
theorem fsmGapPenalty_eq_rleGapPenalty (gapOpen gapExtend : Nat) (tr : Trace) :
    fsmGapPenalty gapOpen gapExtend tr = rleGapPenalty gapOpen gapExtend (traceToRuns tr) := by
  unfold fsmGapPenalty
  induction tr with
  | nil => rfl
  | cons op rest ih =>
    cases rest with
    | nil =>
      cases op <;> simp [fsmGapPenaltyAux, stepGapCost, traceToRuns, pushRun, rleGapPenalty,
                         runGapCost, affineGapCost]
    | cons op₂ rest' =>
      rcases traceToRuns_cons_shape op₂ rest' with ⟨k, tail, hk, hshape⟩
      have hhead : traceToRuns (op :: op₂ :: rest') =
          pushRun { len := 1, op := op } (traceToRuns (op₂ :: rest')) := rfl
      rw [hhead, hshape]
      rw [hshape] at ih
      by_cases hop : op = op₂
      · subst hop
        have hpush : pushRun { len := 1, op := op } ({ len := k, op := op } :: tail) =
            { len := 1 + k, op := op } :: tail := by
          simp [pushRun]
        rw [hpush]
        cases op <;> {
          simp only [fsmGapPenaltyAux, opNextGapState, stepGapCost, beq_self_eq_true, ↓reduceIte,
                     rleGapPenalty, runGapCost, affineGapCost] at ih ⊢
          have hk0 : (k == 0) = false := beq_false_of_ne (by omega)
          have hk1 : (1 + k == 0) = false := beq_false_of_ne (by omega)
          try simp only [hk0, hk1, Bool.false_eq_true, ↓reduceIte, Nat.left_distrib] at ih ⊢
          omega
        }
      · have hbeq : (op == op₂) = false := beq_false_of_ne hop
        have hpush : pushRun { len := 1, op := op } ({ len := k, op := op₂ } :: tail) =
            { len := 1, op := op } :: { len := k, op := op₂ } :: tail := by
          simp [pushRun, hbeq]
        rw [hpush]
        simp only [fsmGapPenaltyAux] at ih ⊢
        rw [stepGapCost_diff_op gapOpen gapExtend hop, ih]
        cases op
        · rfl
        · rfl
        · simp [rleGapPenalty, runGapCost, affineGapCost, stepGapCost]
        · simp [rleGapPenalty, runGapCost, affineGapCost, stepGapCost]
        · rfl

/-! ## Append, Snoc, Soft-Clip, and Substitution Scoring Lemmas -/

theorem fsmGapPenaltyAux_append (o e : Nat) (st : GapState) (tr₁ tr₂ : Trace) :
    fsmGapPenaltyAux o e st (tr₁ ++ tr₂) =
      fsmGapPenaltyAux o e st tr₁ + fsmGapPenaltyAux o e (fsmEndState st tr₁) tr₂ := by
  induction tr₁ generalizing st with
  | nil => simp [fsmGapPenaltyAux, fsmEndState]
  | cons op rest ih =>
    simp [fsmGapPenaltyAux, fsmEndState, ih (opNextGapState op), Nat.add_assoc]

theorem fsmEndState_append (st : GapState) (tr₁ tr₂ : Trace) :
    fsmEndState st (tr₁ ++ tr₂) = fsmEndState (fsmEndState st tr₁) tr₂ := by
  induction tr₁ generalizing st with
  | nil => rfl
  | cons op rest ih => exact ih (opNextGapState op)

@[simp]
theorem fsmGapPenaltyAux_replicate_soft (o e : Nat) (st : GapState) (n : Nat) :
    fsmGapPenaltyAux o e st (List.replicate n EditOp.soft) = 0 := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, fsmGapPenaltyAux, stepGapCost, opNextGapState, ih]

@[simp]
theorem fsmEndState_replicate_soft_succ (st : GapState) (k : Nat) :
    fsmEndState st (List.replicate (k + 1) EditOp.soft) = .none := by
  induction k generalizing st with
  | zero => rfl
  | succ m ih => exact ih .none

theorem fsmGapPenalty_soft_wrap (o e pre suf : Nat) (coreTr : Trace) :
    fsmGapPenalty o e (List.replicate pre .soft ++ coreTr ++ List.replicate suf .soft) =
      fsmGapPenalty o e coreTr := by
  unfold fsmGapPenalty
  rw [fsmGapPenaltyAux_append, fsmGapPenaltyAux_append]
  have hpre_state : fsmEndState .none (List.replicate pre .soft) = .none := by
    cases pre with
    | zero => rfl
    | succ k => exact fsmEndState_replicate_soft_succ .none k
  simp [hpre_state]

@[simp]
theorem fsmGapPenalty_replicate_ins (o e k : Nat) :
    fsmGapPenalty o e (List.replicate k .ins) = affineGapCost o e k := by
  cases k with
  | zero => rfl
  | succ m =>
    have haux : ∀ n, fsmGapPenaltyAux o e .ins (List.replicate n .ins) = e * n := by
      intro n
      induction n with
      | zero => simp [fsmGapPenaltyAux]
      | succ n' ih =>
        simp [List.replicate_succ, fsmGapPenaltyAux, stepGapCost, opNextGapState, ih, Nat.left_distrib]
        omega
    simp [fsmGapPenalty, List.replicate_succ, fsmGapPenaltyAux, stepGapCost, opNextGapState,
          haux m, affineGapCost, Nat.left_distrib]
    omega

@[simp]
theorem fsmGapPenalty_replicate_del (o e k : Nat) :
    fsmGapPenalty o e (List.replicate k .del) = affineGapCost o e k := by
  cases k with
  | zero => rfl
  | succ m =>
    have haux : ∀ n, fsmGapPenaltyAux o e .del (List.replicate n .del) = e * n := by
      intro n
      induction n with
      | zero => simp [fsmGapPenaltyAux]
      | succ n' ih =>
        simp [List.replicate_succ, fsmGapPenaltyAux, stepGapCost, opNextGapState, ih, Nat.left_distrib]
        omega
    simp [fsmGapPenalty, List.replicate_succ, fsmGapPenaltyAux, stepGapCost, opNextGapState,
          haux m, affineGapCost, Nat.left_distrib]
    omega

/-- Predicate testing whether the last operation of `tr` equals `op`. -/
def endsWithOp (op : EditOp) (tr : Trace) : Bool :=
  match tr.getLast? with
  | some last => last == op
  | none      => false

theorem endsWithOp_snoc (op last : EditOp) (tr : Trace) :
    endsWithOp op (tr ++ [last]) = (last == op) := by
  simp [endsWithOp]

theorem fsmEndState_eq_of_getLast? (st : GapState) (tr : Trace) :
    fsmEndState st tr =
      match tr.getLast? with
      | some last => opNextGapState last
      | none      => st := by
  induction tr generalizing st with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      have hih := ih (opNextGapState x)
      have hgl : (x :: y :: ys).getLast? = (y :: ys).getLast? := List.getLast?_cons_cons
      rw [fsmEndState, hih, hgl]
      have hne : y :: ys ≠ [] := List.cons_ne_nil y ys
      rw [List.getLast?_eq_some_getLast hne]

/-- Total pairwise substitution score accumulated along `tr` over `(qs, ts)`.
    Indels (`.ins`, `.del`) and soft clips (`.soft`) contribute `0` substitution score. -/
def traceSubScore (sub : UInt8 → UInt8 → Int) : List UInt8 → List UInt8 → Trace → Int
  | x :: qs, y :: ts, .eq :: rest   => sub x y + traceSubScore sub qs ts rest
  | x :: qs, y :: ts, .diff :: rest => sub x y + traceSubScore sub qs ts rest
  | _ :: qs, ts,      .ins :: rest  => traceSubScore sub qs ts rest
  | qs,      _ :: ts, .del :: rest  => traceSubScore sub qs ts rest
  | _ :: qs, ts,      .soft :: rest => traceSubScore sub qs ts rest
  | _,       _,       _             => 0

/-- Exact affine path score combining substitution rewards/penalties and FSM affine gap penalties. -/
def traceAffineScore (sub : UInt8 → UInt8 → Int) (gapOpen gapExtend : Nat)
    (qs ts : List UInt8) (tr : Trace) : Int :=
  traceSubScore sub qs ts tr - Int.ofNat (fsmGapPenalty gapOpen gapExtend tr)

/-- Equivalent RLE-based affine score formulation, proved identical to `traceAffineScore`. -/
theorem traceAffineScore_eq_rle (sub : UInt8 → UInt8 → Int) (gapOpen gapExtend : Nat)
    (qs ts : List UInt8) (tr : Trace) :
    traceAffineScore sub gapOpen gapExtend qs ts tr =
      traceSubScore sub qs ts tr - Int.ofNat (rleGapPenalty gapOpen gapExtend (traceToRuns tr)) := by
  rw [traceAffineScore, fsmGapPenalty_eq_rleGapPenalty]

theorem traceSubScore_append {qs₁ ts₁ : List UInt8} {tr₁ : Trace}
    (sub : UInt8 → UInt8 → Int)
    (h₁ : ValidGlobalTrace qs₁ ts₁ tr₁)
    (qs₂ ts₂ : List UInt8) (tr₂ : Trace) :
    traceSubScore sub (qs₁ ++ qs₂) (ts₁ ++ ts₂) (tr₁ ++ tr₂) =
      traceSubScore sub qs₁ ts₁ tr₁ + traceSubScore sub qs₂ ts₂ tr₂ := by
  induction h₁ with
  | nil => simp [traceSubScore]
  | eq _ _ ih => simp [traceSubScore, ih, Int.add_assoc]
  | diff _ _ ih => simp [traceSubScore, ih, Int.add_assoc]
  | ins _ ih => simp [traceSubScore, ih]
  | del _ ih => simp [traceSubScore, ih]

@[simp]
theorem traceSubScore_replicate_ins (sub : UInt8 → UInt8 → Int) (qs : List UInt8) :
    traceSubScore sub qs [] (List.replicate qs.length .ins) = 0 := by
  induction qs with
  | nil => rfl
  | cons _ rest ih => simp [List.replicate_succ, traceSubScore, ih]

@[simp]
theorem traceSubScore_replicate_del (sub : UInt8 → UInt8 → Int) (ts : List UInt8) :
    traceSubScore sub [] ts (List.replicate ts.length .del) = 0 := by
  induction ts with
  | nil => rfl
  | cons _ rest ih => simp [List.replicate_succ, traceSubScore, ih]

/-! ## Snoc Score Equations for Gotoh Recurrences -/

theorem traceAffineScore_snoc_diag {qs ts : List UInt8} {tr : Trace}
    (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (hv : ValidGlobalTrace qs ts tr) (x y : UInt8) (op : EditOp)
    (hop : op = .eq ∨ op = .diff) :
    traceAffineScore sub o e (qs ++ [x]) (ts ++ [y]) (tr ++ [op]) =
      traceAffineScore sub o e qs ts tr + sub x y := by
  unfold traceAffineScore fsmGapPenalty
  rw [traceSubScore_append sub hv [x] [y] [op], fsmGapPenaltyAux_append]
  rcases hop with rfl | rfl <;> {
    simp [traceSubScore, fsmGapPenaltyAux, stepGapCost]
    omega
  }

theorem fsmGapPenalty_snoc_ins (o e : Nat) (tr : Trace) :
    fsmGapPenalty o e (tr ++ [.ins]) =
      fsmGapPenalty o e tr + (if endsWithOp .ins tr then e else o + e) := by
  unfold fsmGapPenalty
  rw [fsmGapPenaltyAux_append, fsmEndState_eq_of_getLast?]
  unfold endsWithOp
  cases tr.getLast? with
  | none => simp [fsmGapPenaltyAux, stepGapCost]
  | some last =>
    cases last <;> simp [fsmGapPenaltyAux, stepGapCost, opNextGapState]

theorem fsmGapPenalty_snoc_del (o e : Nat) (tr : Trace) :
    fsmGapPenalty o e (tr ++ [.del]) =
      fsmGapPenalty o e tr + (if endsWithOp .del tr then e else o + e) := by
  unfold fsmGapPenalty
  rw [fsmGapPenaltyAux_append, fsmEndState_eq_of_getLast?]
  unfold endsWithOp
  cases tr.getLast? with
  | none => simp [fsmGapPenaltyAux, stepGapCost]
  | some last =>
    cases last <;> simp [fsmGapPenaltyAux, stepGapCost, opNextGapState]

theorem traceAffineScore_snoc_ins {qs ts : List UInt8} {tr : Trace}
    (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (hv : ValidGlobalTrace qs ts tr) (x : UInt8) :
    traceAffineScore sub o e (qs ++ [x]) ts (tr ++ [.ins]) =
      traceAffineScore sub o e qs ts tr -
        (if endsWithOp .ins tr then Int.ofNat e else Int.ofNat (o + e)) := by
  unfold traceAffineScore
  have hv_app := traceSubScore_append sub hv [x] [] [.ins]
  simp only [List.append_nil] at hv_app
  rw [hv_app, fsmGapPenalty_snoc_ins]
  simp only [traceSubScore]
  cases endsWithOp .ins tr <;> simp <;> omega

theorem traceAffineScore_snoc_del {qs ts : List UInt8} {tr : Trace}
    (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (hv : ValidGlobalTrace qs ts tr) (y : UInt8) :
    traceAffineScore sub o e qs (ts ++ [y]) (tr ++ [.del]) =
      traceAffineScore sub o e qs ts tr -
        (if endsWithOp .del tr then Int.ofNat e else Int.ofNat (o + e)) := by
  unfold traceAffineScore
  have hv_app := traceSubScore_append sub hv [] [y] [.del]
  simp only [List.append_nil] at hv_app
  rw [hv_app, fsmGapPenalty_snoc_del]
  simp only [traceSubScore]
  cases endsWithOp .del tr <;> simp <;> omega

/-! ## Right-Inversion (`SnocView`) for `ValidGlobalTrace` -/

/-- Injectivity of list snoc (`xs ++ [x] = ys ++ [y]`). -/
theorem snoc_inj {α : Type} {xs ys : List α} {x y : α}
    (h : xs ++ [x] = ys ++ [y]) : xs = ys ∧ x = y := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
             List.singleton_append, List.cons.injEq] at hrev
  refine ⟨?_, hrev.1⟩
  have h2 := congrArg List.reverse hrev.2
  simpa [List.reverse_reverse] using h2

/-- Right-to-left decomposition view of any `ValidGlobalTrace`. -/
inductive SnocView : List UInt8 → List UInt8 → Trace → Prop where
  | nil : SnocView [] [] []
  | eq {qs ts : List UInt8} {tr : Trace} {x y : UInt8} :
      x = y → ValidGlobalTrace qs ts tr →
      SnocView (qs ++ [x]) (ts ++ [y]) (tr ++ [.eq])
  | diff {qs ts : List UInt8} {tr : Trace} {x y : UInt8} :
      x ≠ y → ValidGlobalTrace qs ts tr →
      SnocView (qs ++ [x]) (ts ++ [y]) (tr ++ [.diff])
  | ins {qs ts : List UInt8} {tr : Trace} {x : UInt8} :
      ValidGlobalTrace qs ts tr →
      SnocView (qs ++ [x]) ts (tr ++ [.ins])
  | del {qs ts : List UInt8} {tr : Trace} {y : UInt8} :
      ValidGlobalTrace qs ts tr →
      SnocView qs (ts ++ [y]) (tr ++ [.del])

/-- Invert any `ValidGlobalTrace` at its final edit operation. -/
theorem ValidGlobalTrace.snocView {qs ts : List UInt8} {tr : Trace}
    (hv : ValidGlobalTrace qs ts tr) : SnocView qs ts tr := by
  have hrev := hv.reverse
  generalize hqr : qs.reverse = rqs at hrev
  generalize htr : ts.reverse = rts at hrev
  generalize hcr : tr.reverse = rtr at hrev
  cases hrev with
  | nil =>
    have hq : qs = [] := by
      have := congrArg List.reverse hqr
      simpa [List.reverse_reverse] using this
    have ht : ts = [] := by
      have := congrArg List.reverse htr
      simpa [List.reverse_reverse] using this
    have hc : tr = [] := by
      have := congrArg List.reverse hcr
      simpa [List.reverse_reverse] using this
    subst hq; subst ht; subst hc
    exact .nil
  | @eq x y rqs' rts' rtr' hxy hr =>
    have hq : qs = rqs'.reverse ++ [x] := by
      have := congrArg List.reverse hqr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    have ht : ts = rts'.reverse ++ [y] := by
      have := congrArg List.reverse htr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    have hc : tr = rtr'.reverse ++ [.eq] := by
      have := congrArg List.reverse hcr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    rw [hq, ht, hc]
    exact .eq hxy hr.reverse
  | @diff x y rqs' rts' rtr' hxy hr =>
    have hq : qs = rqs'.reverse ++ [x] := by
      have := congrArg List.reverse hqr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    have ht : ts = rts'.reverse ++ [y] := by
      have := congrArg List.reverse htr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    have hc : tr = rtr'.reverse ++ [.diff] := by
      have := congrArg List.reverse hcr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    rw [hq, ht, hc]
    exact .diff hxy hr.reverse
  | @ins x rqs' _ rtr' hr =>
    have hq : qs = rqs'.reverse ++ [x] := by
      have := congrArg List.reverse hqr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    have ht : ts = rts.reverse := by
      have := congrArg List.reverse htr
      simpa [List.reverse_reverse] using this
    have hc : tr = rtr'.reverse ++ [.ins] := by
      have := congrArg List.reverse hcr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    rw [hq, ht, hc]
    exact .ins hr.reverse
  | @del y _ rts' rtr' hr =>
    have hq : qs = rqs.reverse := by
      have := congrArg List.reverse hqr
      simpa [List.reverse_reverse] using this
    have ht : ts = rts'.reverse ++ [y] := by
      have := congrArg List.reverse htr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    have hc : tr = rtr'.reverse ++ [.del] := by
      have := congrArg List.reverse hcr
      simpa [List.reverse_reverse, List.reverse_cons] using this
    rw [hq, ht, hc]
    exact .del hr.reverse

/-! ## Local Alignment (`SW`) Substring & `'S'` Soft-Clipping Semantics -/

/-- Extract 0-based half-open slice `xs[start .. stop)` as `(xs.drop start).take (stop - start)`. -/
def subslice {α : Type} (xs : List α) (start stop : Nat) : List α :=
  (xs.drop start).take (stop - start)

@[simp]
theorem subslice_empty {α : Type} (xs : List α) (pos : Nat) :
    subslice xs pos pos = [] := by
  simp [subslice]

@[simp]
theorem subslice_full {α : Type} (xs : List α) :
    subslice xs 0 xs.length = xs := by
  simp [subslice]

/-- Wrap a core substring trace `coreTr` with SAM `'S'` soft-clips covering `qs[0..qStart)`
    and `qs[qEnd..qs.length)`. -/
def wrapSoftClips (qLen qStart qEnd : Nat) (coreTr : Trace) : Trace :=
  List.replicate qStart .soft ++ coreTr ++ List.replicate (qLen - qEnd) .soft

/-- Declarative validity relation for local sequence alignments with SAM `'S'` soft-clipping:
    - `0 ≤ qStart ≤ qEnd ≤ qs.length` and `0 ≤ tStart ≤ tEnd ≤ ts.length`
    - `coreTr` validly aligns `subslice qs qStart qEnd` against `subslice ts tStart tEnd`
    - `fullTr` wraps `coreTr` with exact leading `qStart` and trailing `qs.length - qEnd` `'S'` ops. -/
structure ValidLocalTrace (qs ts : List UInt8)
    (qStart qEnd tStart tEnd : Nat) (fullTr : Trace) : Prop where
  hqOrder : qStart ≤ qEnd
  hqBound : qEnd ≤ qs.length
  htOrder : tStart ≤ tEnd
  htBound : tEnd ≤ ts.length
  existsCore : ∃ coreTr : Trace,
    ValidGlobalTrace (subslice qs qStart qEnd) (subslice ts tStart tEnd) coreTr ∧
    fullTr = wrapSoftClips qs.length qStart qEnd coreTr

private theorem traceSubScore_soft_prefix (sub : UInt8 → UInt8 → Int)
    (qs ts : List UInt8) (k : Nat) (hk : k ≤ qs.length) (rest : Trace) :
    traceSubScore sub qs ts (List.replicate k .soft ++ rest) =
      traceSubScore sub (qs.drop k) ts rest := by
  induction k generalizing qs with
  | zero => simp
  | succ m ih =>
    cases qs with
    | nil => simp at hk
    | cons x xs =>
      simp only [List.replicate_succ, List.cons_append, traceSubScore, List.drop_succ_cons]
      exact ih xs (by simp at hk; omega)

private theorem traceSubScore_soft_suffix {qsMid tsMid : List UInt8} {coreTr : Trace}
    (sub : UInt8 → UInt8 → Int)
    (hv : ValidGlobalTrace qsMid tsMid coreTr)
    (qsRem : List UInt8) (suf : Nat) :
    traceSubScore sub (qsMid ++ qsRem) tsMid (coreTr ++ List.replicate suf .soft) =
      traceSubScore sub qsMid tsMid coreTr := by
  have happ := traceSubScore_append sub hv qsRem [] (List.replicate suf .soft)
  simp only [List.append_nil] at happ
  rw [happ]
  have hzero : ∀ (rem : List UInt8) (n : Nat),
      traceSubScore sub rem [] (List.replicate n .soft) = 0 := by
    intro rem n
    induction n generalizing rem with
    | zero => cases rem <;> rfl
    | succ n' ih =>
      cases rem with
      | nil => rfl
      | cons _ rs => simp [List.replicate_succ, traceSubScore, ih]
  rw [hzero, Int.add_zero]

private theorem drop_split_subslice (qs : List UInt8) (qStart qEnd : Nat)
    (h1 : qStart ≤ qEnd) (_h2 : qEnd ≤ qs.length) :
    qs.drop qStart = subslice qs qStart qEnd ++ qs.drop qEnd := by
  unfold subslice
  have hsplit := List.take_append_drop (qEnd - qStart) (qs.drop qStart)
  rw [List.drop_drop, Nat.add_sub_of_le h1] at hsplit
  exact hsplit.symm

/-- Soft-clip neutrality theorem: scoring the wrapped `fullTr` over `(qs, subslice ts tStart tEnd)`
    equals the core alignment score on `(subslice qs qStart qEnd, subslice ts tStart tEnd)`. -/
theorem traceAffineScore_wrapSoftClips (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qs ts : List UInt8) (qStart qEnd tStart tEnd : Nat)
    (hq1 : qStart ≤ qEnd) (hq2 : qEnd ≤ qs.length)
    (coreTr : Trace)
    (hv : ValidGlobalTrace (subslice qs qStart qEnd) (subslice ts tStart tEnd) coreTr) :
    traceAffineScore sub o e qs (subslice ts tStart tEnd)
        (wrapSoftClips qs.length qStart qEnd coreTr) =
      traceAffineScore sub o e (subslice qs qStart qEnd) (subslice ts tStart tEnd) coreTr := by
  unfold traceAffineScore wrapSoftClips
  rw [fsmGapPenalty_soft_wrap]
  rw [List.append_assoc, traceSubScore_soft_prefix sub qs _ qStart (by omega)]
  rw [drop_split_subslice qs qStart qEnd hq1 hq2]
  rw [traceSubScore_soft_suffix sub hv (qs.drop qEnd) (qs.length - qEnd)]

/-- Total query length of `wrapSoftClips` always equals `qs.length` (SAM specification law). -/
theorem wrapSoftClips_queryLen {qs ts : List UInt8}
    {qStart qEnd tStart tEnd : Nat} {coreTr : Trace}
    (hq1 : qStart ≤ qEnd) (hq2 : qEnd ≤ qs.length)
    (hv : ValidGlobalTrace (subslice qs qStart qEnd) (subslice ts tStart tEnd) coreTr) :
    traceQueryLen (wrapSoftClips qs.length qStart qEnd coreTr) = qs.length := by
  have hrep : ∀ n, traceQueryLen (List.replicate n EditOp.soft) = n := by
    intro n
    induction n with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, traceQueryLen, EditOp.queryStep, ih]; omega
  have happ : ∀ a b, traceQueryLen (a ++ b) = traceQueryLen a + traceQueryLen b := by
    intro a b
    induction a with
    | nil => simp [traceQueryLen]
    | cons op rest ih => simp [traceQueryLen, ih, Nat.add_assoc]
  unfold wrapSoftClips
  rw [happ, happ, hrep, hrep, hv.queryLen_eq]
  have hsub_len : (subslice qs qStart qEnd).length = qEnd - qStart := by
    unfold subslice
    exact List.length_take_of_le (by simp; omega)
  rw [hsub_len]
  omega

/-- Empty local alignment (`qStart = qEnd = 0, tStart = tEnd = 0`) is always valid and has score `0`. -/
theorem empty_local_valid_and_zero (sub : UInt8 → UInt8 → Int) (o e : Nat) (qs ts : List UInt8) :
    ValidLocalTrace qs ts 0 0 0 0 (wrapSoftClips qs.length 0 0 []) ∧
      traceAffineScore sub o e qs (subslice ts 0 0) (wrapSoftClips qs.length 0 0 []) = 0 := by
  refine ⟨⟨Nat.le_refl 0, Nat.zero_le _, Nat.le_refl 0, Nat.zero_le _, ⟨[], ?_, rfl⟩⟩, ?_⟩
  · simpa using ValidGlobalTrace.nil
  · have hv : ValidGlobalTrace (subslice qs 0 0) (subslice ts 0 0) [] := by
      simpa using ValidGlobalTrace.nil
    rw [traceAffineScore_wrapSoftClips sub o e qs ts 0 0 0 0 (Nat.le_refl 0) (Nat.zero_le _) [] hv]
    simp [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]

/-! ## M4 Foundational Lemmas: Boundary Gap States, Reversal Symmetry & BiWFA Gap Coalescing -/

/-- Starting in an active gap state `st` never costs more than starting in `.none`, and costs
    at least `fsmGapPenalty o e tr - o`. -/
theorem fsmGapPenaltyAux_le_none (o e : Nat) (st : GapState) (tr : Trace) :
    fsmGapPenaltyAux o e st tr ≤ fsmGapPenalty o e tr := by
  unfold fsmGapPenalty
  cases tr with
  | nil => simp [fsmGapPenaltyAux]
  | cons op rest =>
    simp only [fsmGapPenaltyAux]
    have hstep : stepGapCost o e st op ≤ stepGapCost o e .none op := by
      cases st <;> cases op <;> simp [stepGapCost] <;> omega
    omega

theorem fsmGapPenalty_le_aux_add_open (o e : Nat) (st : GapState) (tr : Trace) :
    fsmGapPenalty o e tr ≤ fsmGapPenaltyAux o e st tr + o := by
  unfold fsmGapPenalty
  cases tr with
  | nil => simp [fsmGapPenaltyAux]
  | cons op rest =>
    simp only [fsmGapPenaltyAux]
    have hstep : stepGapCost o e .none op ≤ stepGapCost o e st op + o := by
      cases st <;> cases op <;> simp [stepGapCost] <;> omega
    omega

/-- Exact state-coalescing equation when concatenating two traces `tr₁ ++ tr₂`:
    if `tr₁` ends in `.ins` and `tr₂` starts with `.ins` (or both `.del`), the two gaps merge
    into one continuous run and save exactly one `gapOpen` penalty `o`. -/
theorem fsmGapPenalty_append_coalesce (o e : Nat) (tr₁ tr₂ : Trace) :
    let sameGap :=
      (endsWithOp .ins tr₁ && (tr₂.head? == some .ins)) ||
      (endsWithOp .del tr₁ && (tr₂.head? == some .del))
    fsmGapPenalty o e (tr₁ ++ tr₂) + (if sameGap then o else 0) =
      fsmGapPenalty o e tr₁ + fsmGapPenalty o e tr₂ := by
  intro sameGap
  unfold fsmGapPenalty
  rw [fsmGapPenaltyAux_append, fsmEndState_eq_of_getLast?]
  unfold sameGap endsWithOp
  cases tr₁.getLast? with
  | none =>
    cases tr₂ <;> simp [fsmGapPenaltyAux]
  | some lastOp =>
    cases tr₂ with
    | nil =>
      cases lastOp <;> simp [fsmGapPenaltyAux]
    | cons firstOp rest₂ =>
      cases lastOp <;> cases firstOp <;> simp [opNextGapState, fsmGapPenaltyAux, stepGapCost] <;> omega

/-- Reversal invariance of FSM affine gap penalty (`fsmGapPenalty o e tr.reverse = fsmGapPenalty o e tr`). -/
theorem fsmGapPenalty_reverse (o e : Nat) (tr : Trace) :
    fsmGapPenalty o e tr.reverse = fsmGapPenalty o e tr := by
  induction tr with
  | nil => rfl
  | cons op rest ih =>
    rw [List.reverse_cons]
    have hcoal := fsmGapPenalty_append_coalesce o e rest.reverse [op]
    dsimp only at hcoal
    have hlast : rest.reverse.getLast? = rest.head? := List.getLast?_reverse
    have hsingle : fsmGapPenalty o e [op] = stepGapCost o e .none op := by
      simp [fsmGapPenalty, fsmGapPenaltyAux]
    rw [ih, hsingle] at hcoal
    unfold endsWithOp at hcoal
    rw [hlast] at hcoal
    cases rest with
    | nil =>
      simp [fsmGapPenalty, fsmGapPenaltyAux]
    | cons r rs =>
      simp only [List.head?_cons] at hcoal
      have hcons : fsmGapPenalty o e (op :: r :: rs) =
          stepGapCost o e .none op + stepGapCost o e (opNextGapState op) r +
            fsmGapPenaltyAux o e (opNextGapState r) rs := by
        simp [fsmGapPenalty, fsmGapPenaltyAux, Nat.add_assoc]
      have hr : fsmGapPenalty o e (r :: rs) =
          stepGapCost o e .none r + fsmGapPenaltyAux o e (opNextGapState r) rs := rfl
      rw [hr] at hcoal
      rw [hcons]
      cases op <;> cases r <;> simp [opNextGapState, stepGapCost] at hcoal ⊢ <;> omega

/-- Exact BiWFA forward-reverse affine score join theorem:
    joining forward prefix trace `trFwd` on `(qs₁, ts₁)` with reversed backward suffix trace `trBwd`
    on `(qs₂.reverse, ts₂.reverse)` adds back `+ gapOpen` iff both `trFwd` and `trBwd` end in the
    same gap operator (`.ins` or `.del`). -/
theorem traceAffineScore_biwfa_join {qs₁ ts₁ qs₂ ts₂ : List UInt8} {trFwd trBwd : Trace}
    (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (hvFwd : ValidGlobalTrace qs₁ ts₁ trFwd)
    (hvBwd : ValidGlobalTrace qs₂.reverse ts₂.reverse trBwd) :
    let sameGap :=
      (endsWithOp .ins trFwd && endsWithOp .ins trBwd) ||
      (endsWithOp .del trFwd && endsWithOp .del trBwd)
    ValidGlobalTrace (qs₁ ++ qs₂) (ts₁ ++ ts₂) (trFwd ++ trBwd.reverse) ∧
    traceAffineScore sub o e (qs₁ ++ qs₂) (ts₁ ++ ts₂) (trFwd ++ trBwd.reverse) =
      traceAffineScore sub o e qs₁ ts₁ trFwd +
      traceAffineScore sub o e qs₂.reverse ts₂.reverse trBwd +
      (if sameGap then Int.ofNat o else 0) := by
  intro sameGap
  have hvRev : ValidGlobalTrace qs₂ ts₂ trBwd.reverse := by
    simpa [List.reverse_reverse] using hvBwd.reverse
  refine ⟨hvFwd.append hvRev, ?_⟩
  have hSubRev : ∀ {xs ys : List UInt8} {tr : Trace},
      ValidGlobalTrace xs ys tr →
      traceSubScore sub xs.reverse ys.reverse tr.reverse = traceSubScore sub xs ys tr := by
    intro xs ys tr hv
    induction hv with
    | nil => rfl
    | @eq a b xs' ys' tr' _ hsub ih =>
      simp only [List.reverse_cons]
      rw [traceSubScore_append sub hsub.reverse [a] [b] [.eq], ih]
      simp [traceSubScore, Int.add_comm]
    | @diff a b xs' ys' tr' _ hsub ih =>
      simp only [List.reverse_cons]
      rw [traceSubScore_append sub hsub.reverse [a] [b] [.diff], ih]
      simp [traceSubScore, Int.add_comm]
    | @ins a xs' ys' tr' hsub ih =>
      simp only [List.reverse_cons]
      have happ := traceSubScore_append sub hsub.reverse [a] [] [.ins]
      simp only [List.append_nil] at happ
      rw [happ, ih]
      simp [traceSubScore]
    | @del b xs' ys' tr' hsub ih =>
      simp only [List.reverse_cons]
      have happ := traceSubScore_append sub hsub.reverse [] [b] [.del]
      simp only [List.append_nil] at happ
      rw [happ, ih]
      simp [traceSubScore]
  have hSubBwd := hSubRev hvRev
  simp only [List.reverse_reverse] at hSubBwd
  have hHeadRev : trBwd.reverse.head? = trBwd.getLast? := List.head?_reverse
  have hCoal := fsmGapPenalty_append_coalesce o e trFwd trBwd.reverse
  dsimp only at hCoal
  have hSameEq :
      ((endsWithOp .ins trFwd && (trBwd.reverse.head? == some .ins)) ||
       (endsWithOp .del trFwd && (trBwd.reverse.head? == some .del))) = sameGap := by
    unfold sameGap endsWithOp
    rw [hHeadRev]
    cases trBwd.getLast? with
    | none => simp
    | some op => cases op <;> simp
  rw [hSameEq, fsmGapPenalty_reverse] at hCoal
  unfold traceAffineScore
  rw [traceSubScore_append sub hvFwd qs₂ ts₂ trBwd.reverse, ← hSubBwd]
  cases hsg : sameGap <;> simp only [hsg, ↓reduceIte, Bool.false_eq_true, Int.ofNat_eq_natCast] at hCoal ⊢ <;> omega

end LeanAlign.Kernel
