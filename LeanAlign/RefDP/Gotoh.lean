import LeanAlign.Spec

namespace LeanAlign.RefDP

open LeanAlign.Kernel
open LeanAlign.Spec

/-!
# Layer 2 Extension: Pure-Functional Gotoh Three-Matrix Reference DP (`NW` & `SW`)

Implements pure-`List` Gotoh affine-gap recurrences over algebraic `ScoreVal` (`-∞ ∪ ℤ`,
zero magic constants, zero fixed-width overflow, zero array bounds hazards) for both:
- Global alignment (`Needleman-Wunsch`: `refGotohGlobalScore`)
- Local alignment (`Smith-Waterman`: `refGotohLocalScore`)

Establishes the **First Refinement Theorems**:
- `refGotohGlobalScore_isOptimal : IsOptimalAffineGlobal sub o e qs ts (refGotohGlobalScore sub o e qs ts)`
- `refGotohLocalScore_isOptimal  : IsOptimalAffineLocal  sub o e qs ts (refGotohLocalScore  sub o e qs ts)`
-/

/-- Extended integer lattice `-∞ ∪ ℤ` representing unreachable DP states cleanly without sentinels. -/
inductive ScoreVal where
  | negInf
  | val (v : Int)
  deriving DecidableEq, Repr, Inhabited

namespace ScoreVal

def addInt : ScoreVal → Int → ScoreVal
  | .negInf, _ => .negInf
  | .val v, d  => .val (v + d)

def subNat : ScoreVal → Nat → ScoreVal
  | .negInf, _ => .negInf
  | .val v, p  => .val (v - Int.ofNat p)

def max : ScoreVal → ScoreVal → ScoreVal
  | .negInf, y      => y
  | x,      .negInf => x
  | .val a, .val b  => .val (if a ≥ b then a else b)

def getValD : ScoreVal → Int → Int
  | .negInf, d => d
  | .val v,  _ => v

end ScoreVal

/-- Polymorphic optimality specification for a `ScoreVal` over witnesses `w : α` satisfying `P`:
    - `.negInf`: no witness satisfies `P`.
    - `.val v`: `v` is both achieved by some `w` satisfying `P` and upper-bounds all `w` satisfying `P`. -/
def IsOptScoreVal {α : Type} (P : α → Prop) (scoreOf : α → Int) : ScoreVal → Prop
  | .negInf => ∀ w, ¬ P w
  | .val v  => (∃ w, P w ∧ scoreOf w = v) ∧ (∀ w, P w → scoreOf w ≤ v)

namespace IsOptScoreVal

theorem congr {α : Type} {P Q : α → Prop} {scoreOf : α → Int} {sv : ScoreVal}
    (hiff : ∀ w, P w ↔ Q w) (hP : IsOptScoreVal P scoreOf sv) :
    IsOptScoreVal Q scoreOf sv := by
  cases sv with
  | negInf =>
    intro w hQ
    exact hP w ((hiff w).mpr hQ)
  | val v =>
    rcases hP with ⟨⟨w, hw, hs⟩, hmax⟩
    exact ⟨⟨w, (hiff w).mp hw, hs⟩, fun w' hw' => hmax w' ((hiff w').mpr hw')⟩

theorem union {α : Type} {P Q : α → Prop} {scoreOf : α → Int} {svP svQ : ScoreVal}
    (hP : IsOptScoreVal P scoreOf svP) (hQ : IsOptScoreVal Q scoreOf svQ) :
    IsOptScoreVal (fun w => P w ∨ Q w) scoreOf (ScoreVal.max svP svQ) := by
  cases svP with
  | negInf =>
    cases svQ with
    | negInf =>
      intro w hPQ
      rcases hPQ with hp | hq
      · exact hP w hp
      · exact hQ w hq
    | val q =>
      rcases hQ with ⟨⟨w, hw, hs⟩, hmaxQ⟩
      refine ⟨⟨w, Or.inr hw, hs⟩, ?_⟩
      intro w' hPQ
      rcases hPQ with hp | hq
      · exact False.elim (hP w' hp)
      · exact hmaxQ w' hq
  | val p =>
    cases svQ with
    | negInf =>
      rcases hP with ⟨⟨w, hw, hs⟩, hmaxP⟩
      refine ⟨⟨w, Or.inl hw, hs⟩, ?_⟩
      intro w' hPQ
      rcases hPQ with hp | hq
      · exact hmaxP w' hp
      · exact False.elim (hQ w' hq)
    | val q =>
      rcases hP with ⟨⟨wp, hwp, hsp⟩, hmaxP⟩
      rcases hQ with ⟨⟨wq, hwq, hsq⟩, hmaxQ⟩
      simp only [ScoreVal.max]
      by_cases hpq : p ≥ q
      · simp only [hpq, ↓reduceIte]
        refine ⟨⟨wp, Or.inl hwp, hsp⟩, ?_⟩
        intro w' hPQ
        rcases hPQ with hp | hq
        · exact hmaxP w' hp
        · have := hmaxQ w' hq; omega
      · simp only [hpq, ↓reduceIte]
        refine ⟨⟨wq, Or.inr hwq, hsq⟩, ?_⟩
        intro w' hPQ
        rcases hPQ with hp | hq
        · have := hmaxP w' hp; omega
        · exact hmaxQ w' hq

theorem nonempty_val {α : Type} {P : α → Prop} {scoreOf : α → Int} {sv : ScoreVal}
    {w₀ : α} (hw₀ : P w₀) (h : IsOptScoreVal P scoreOf sv) :
    ∃ v : Int, sv = .val v := by
  cases sv with
  | negInf => exact False.elim (h w₀ hw₀)
  | val v => exact ⟨v, rfl⟩

end IsOptScoreVal

/-- Propositional right-to-left inversion of `ValidGlobalTrace` avoiding dependent index unification. -/
private theorem snoc_cases {qs ts : List UInt8} {tr : Trace} (hv : ValidGlobalTrace qs ts tr) :
    (qs = [] ∧ ts = [] ∧ tr = []) ∨
    (∃ qs0 ts0 tr0 x y,
      qs = qs0 ++ [x] ∧ ts = ts0 ++ [y] ∧ tr = tr0 ++ [.eq] ∧
      x = y ∧ ValidGlobalTrace qs0 ts0 tr0) ∨
    (∃ qs0 ts0 tr0 x y,
      qs = qs0 ++ [x] ∧ ts = ts0 ++ [y] ∧ tr = tr0 ++ [.diff] ∧
      x ≠ y ∧ ValidGlobalTrace qs0 ts0 tr0) ∨
    (∃ qs0 tr0 x,
      qs = qs0 ++ [x] ∧ tr = tr0 ++ [.ins] ∧ ValidGlobalTrace qs0 ts tr0) ∨
    (∃ ts0 tr0 y,
      ts = ts0 ++ [y] ∧ tr = tr0 ++ [.del] ∧ ValidGlobalTrace qs ts0 tr0) := by
  cases hv.snocView with
  | nil => exact Or.inl ⟨rfl, rfl, rfl⟩
  | eq hxy hv0 => exact Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, rfl, hxy, hv0⟩)
  | diff hxy hv0 => exact Or.inr (Or.inr (Or.inl ⟨_, _, _, _, _, rfl, rfl, rfl, hxy, hv0⟩))
  | ins hv0 => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, _, rfl, rfl, hv0⟩)))
  | del hv0 => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, rfl, rfl, hv0⟩)))

/-- Three-state Gotoh DP cell at `(i, j)`. -/
structure GotohCell where
  h   : ScoreVal -- optimal score of all traces at (i, j)
  ins : ScoreVal -- optimal score of traces at (i, j) ending in '.ins'
  del : ScoreVal -- optimal score of traces at (i, j) ending in '.del'
  deriving DecidableEq, Repr, Inhabited

/-- Predicate testing whether `tr` ends with a diagonal substitution (`.eq` or `.diff`). -/
def endsWithDiag (tr : Trace) : Prop :=
  endsWithOp .eq tr = true ∨ endsWithOp .diff tr = true

/-! ## Global Gotoh (`NW`) Pure-List Recurrence -/

/-- Row 0 initialization for global Gotoh alignment (`qs = []`, `j = 0 .. m`). -/
def nwInitRow (o e m : Nat) : List GotohCell :=
  (List.range (m + 1)).map fun j =>
    if j == 0 then
      { h := .val 0, ins := .negInf, del := .negInf }
    else
      let s := .val (-(Int.ofNat (o + e * j)))
      { h := s, ins := .negInf, del := s }

/-- Inner horizontal Gotoh scan for global alignment (`j = 1 .. m`). -/
def nwStepRowAux (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8) :
    List UInt8 → GotohCell → List GotohCell → GotohCell → List GotohCell
  | tByte :: tsRest, diag, up :: prevRest, left =>
    let mVal   := diag.h.addInt (sub qByte tByte)
    let insVal := ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e)
    let delVal := ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e)
    let hVal   := ScoreVal.max mVal (ScoreVal.max insVal delVal)
    let cur    := { h := hVal, ins := insVal, del := delVal }
    cur :: nwStepRowAux sub o e qByte tsRest up prevRest cur
  | _, _, _, _ => []

/-- Advance one query byte `qByte` in global Gotoh DP. -/
def nwStepRow (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8) (ts : List UInt8) :
    List GotohCell → List GotohCell
  | [] => []
  | prev0 :: prevTail =>
    let ins0 := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
    let cur0 : GotohCell := { h := ins0, ins := ins0, del := .negInf }
    cur0 :: nwStepRowAux sub o e qByte ts prev0 prevTail cur0

/-- Final Gotoh row after scanning all query bytes in `qs`. -/
def nwFinalRow (sub : UInt8 → UInt8 → Int) (o e : Nat) (qs ts : List UInt8) : List GotohCell :=
  qs.foldl (fun row qByte => nwStepRow sub o e qByte ts row) (nwInitRow o e ts.length)

/-- Pure-functional reference global Gotoh optimal score. -/
def refGotohGlobalScore (sub : UInt8 → UInt8 → Int) (o e : Nat) (qs ts : List UInt8) : Int :=
  ((nwFinalRow sub o e qs ts).getLastD default).h.getValD 0

/-! ## Structural Indexing Lemmas for `NW` -/

@[simp]
theorem nwInitRow_length (o e m : Nat) : (nwInitRow o e m).length = m + 1 := by
  simp [nwInitRow]

theorem nwInitRow_getElem (o e m j : Nat) (hj : j < m + 1) :
    (nwInitRow o e m)[j]'(by simp [nwInitRow]; exact hj) =
      (if j == 0 then
        { h := .val 0, ins := .negInf, del := .negInf }
      else
        let s := .val (-(Int.ofNat (o + e * j)))
        { h := s, ins := .negInf, del := s }) := by
  simp [nwInitRow]

theorem nwStepRowAux_length (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (diag : GotohCell) (prevTail : List GotohCell) (left : GotohCell)
    (hlen : prevTail.length = ts.length) :
    (nwStepRowAux sub o e qByte ts diag prevTail left).length = ts.length := by
  induction ts generalizing diag prevTail left with
  | nil => cases prevTail <;> simp [nwStepRowAux]
  | cons tByte tsRest ih =>
    cases prevTail with
    | nil => simp at hlen
    | cons up prevRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [nwStepRowAux, ih up prevRest _ hlen]

theorem nwStepRow_length (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (prevRow : List GotohCell) (hlen : prevRow.length = ts.length + 1) :
    (nwStepRow sub o e qByte ts prevRow).length = ts.length + 1 := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp [nwStepRow, nwStepRowAux_length sub o e qByte ts prev0 prevTail _ hlen]

theorem nwStepRow_getElem_zero (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (prevRow : List GotohCell) (hlen : prevRow.length = ts.length + 1) :
    (nwStepRow sub o e qByte ts prevRow)[0]'(by rw [nwStepRow_length _ _ _ _ _ _ hlen]; omega) =
      let prev0 := prevRow[0]'(by omega)
      let ins0 := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
      { h := ins0, ins := ins0, del := .negInf } := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail => rfl

private theorem nwStepRowAux_recurrence (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (diag : GotohCell) (prevTail : List GotohCell) (left : GotohCell)
    (hlen : prevTail.length = ts.length) (k : Nat) (hk : k < ts.length) :
    let prev := diag :: prevTail
    let cur  := left :: nwStepRowAux sub o e qByte ts diag prevTail left
    have hcur_len : cur.length = ts.length + 1 := by
      simp [cur, nwStepRowAux_length sub o e qByte ts diag prevTail left hlen]
    cur[k + 1]'(by omega) =
      let dCell  := prev[k]'(by simp [prev]; omega)
      let uCell  := prev[k + 1]'(by simp [prev]; omega)
      let lCell  := cur[k]'(by omega)
      let mVal   := dCell.h.addInt (sub qByte (ts[k]'hk))
      let insVal := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
      let delVal := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
      let hVal   := ScoreVal.max mVal (ScoreVal.max insVal delVal)
      { h := hVal, ins := insVal, del := delVal } := by
  induction ts generalizing diag prevTail left k with
  | nil => simp at hk
  | cons tByte tsRest ih =>
    cases prevTail with
    | nil => simp at hlen
    | cons up prevRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases k with
      | zero => rfl
      | succ k' =>
        have hk' : k' < tsRest.length := by simp at hk; omega
        simpa [nwStepRowAux] using ih up prevRest _ hlen k' hk'

theorem nwStepRow_getElem_succ (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (prevRow : List GotohCell) (hlen : prevRow.length = ts.length + 1)
    (j : Nat) (hj : j < ts.length) :
    let curRow := nwStepRow sub o e qByte ts prevRow
    have hcur : curRow.length = ts.length + 1 := nwStepRow_length sub o e qByte ts prevRow hlen
    curRow[j + 1]'(by omega) =
      let dCell  := prevRow[j]'(by omega)
      let uCell  := prevRow[j + 1]'(by omega)
      let lCell  := curRow[j]'(by omega)
      let mVal   := dCell.h.addInt (sub qByte (ts[j]'hj))
      let insVal := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
      let delVal := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
      let hVal   := ScoreVal.max mVal (ScoreVal.max insVal delVal)
      { h := hVal, ins := insVal, del := delVal } := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simpa [nwStepRow] using nwStepRowAux_recurrence sub o e qByte ts prev0 prevTail _ hlen j hj

/-! ## First Refinement Proof (Part A): Global Gotoh (`NW`) -/

/-- Exact 3-state invariant for a global Gotoh cell at `(qs, ts)`. -/
structure NWCellSpec (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qs ts : List UInt8) (cell : GotohCell) : Prop where
  hOpt   : IsOptScoreVal (fun tr => ValidGlobalTrace qs ts tr)
             (traceAffineScore sub o e qs ts) cell.h
  insOpt : IsOptScoreVal (fun tr => ValidGlobalTrace qs ts tr ∧ endsWithOp .ins tr = true)
             (traceAffineScore sub o e qs ts) cell.ins
  delOpt : IsOptScoreVal (fun tr => ValidGlobalTrace qs ts tr ∧ endsWithOp .del tr = true)
             (traceAffineScore sub o e qs ts) cell.del

/-- Row-level invariant for global Gotoh DP. -/
structure NWRowOptimal (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsPrefix ts : List UInt8) (row : List GotohCell) : Prop where
  hlen : row.length = ts.length + 1
  hopt : ∀ j (hj : j ≤ ts.length),
    NWCellSpec sub o e qsPrefix (ts.take j) (row[j]'(by omega))

private theorem take_succ_snoc (ts : List UInt8) (j : Nat) (hj : j < ts.length) :
    ts.take (j + 1) = ts.take j ++ [ts[j]'hj] := by
  induction ts generalizing j with
  | nil => simp at hj
  | cons t tsRest ih =>
    cases j with
    | zero => rfl
    | succ j' =>
      have hj' : j' < tsRest.length := by simp at hj; omega
      change t :: tsRest.take (j' + 1) = (t :: tsRest.take j') ++ [tsRest[j']'hj']
      rw [ih j' hj']
      rfl

private theorem getLastD_eq_getElem_last {α : Type} [Inhabited α] (l : List α) (m : Nat)
    (hlen : l.length = m + 1) :
    l.getLastD default = l[m]'(by omega) := by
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
        have hlen' : (y :: ys).length = m' + 1 := by simp only [List.length_cons] at hlen ⊢; omega
        exact ih m' hlen'

private theorem validGlobalTrace_exists (qs ts : List UInt8) :
    ∃ tr : Trace, ValidGlobalTrace qs ts tr := by
  have hv := (ValidGlobalTrace.empty_right_replicate qs).append
               (ValidGlobalTrace.empty_left_replicate ts)
  simp only [List.append_nil, List.nil_append] at hv
  exact ⟨_, hv⟩

private theorem validGlobalTrace_empty_left_eq {ts : List UInt8} {tr : Trace}
    (hv : ValidGlobalTrace [] ts tr) : tr = List.replicate ts.length .del := by
  generalize hq : ([] : List UInt8) = qs at hv
  induction hv with
  | nil => rfl
  | eq _ _ _ => cases hq
  | diff _ _ _ => cases hq
  | ins _ _ => cases hq
  | del _ ih => simp [List.replicate_succ, ih hq]

private theorem replicate_getLast_succ (op : EditOp) (k : Nat) :
    endsWithOp op (List.replicate (k + 1) op) = true := by
  induction k with
  | zero => simp [endsWithOp]
  | succ m ih =>
    have hcons : List.replicate (m + 2) op = op :: op :: List.replicate m op := rfl
    rw [hcons]
    unfold endsWithOp at ih ⊢
    rw [List.getLast?_cons_cons]
    exact ih

private theorem replicate_endsWith_diff_op {op₁ op₂ : EditOp} (hne : op₁ ≠ op₂) (n : Nat) :
    endsWithOp op₁ (List.replicate n op₂) = false := by
  cases n with
  | zero => rfl
  | succ k =>
    have h2 : endsWithOp op₂ (List.replicate (k + 1) op₂) = true := replicate_getLast_succ op₂ k
    unfold endsWithOp at h2 ⊢
    cases hgl : (List.replicate (k + 1) op₂).getLast? with
    | none => simp [hgl] at h2
    | some last =>
      rw [hgl] at h2
      have heq : last = op₂ := beq_iff_eq.mp h2
      subst heq
      exact beq_false_of_ne (Ne.symm hne)

theorem nwInitRow_optimal (sub : UInt8 → UInt8 → Int) (o e : Nat) (ts : List UInt8) :
    NWRowOptimal sub o e [] ts (nwInitRow o e ts.length) := by
  refine ⟨nwInitRow_length o e ts.length, ?_⟩
  intro j hj
  rw [nwInitRow_getElem o e ts.length j (by omega)]
  have htake_len : (ts.take j).length = j := List.length_take_of_le hj
  cases j with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, List.take_zero]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨[], .nil, by simp [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]⟩, ?_⟩
      intro tr hv
      rw [validGlobalTrace_empty_left_eq hv]
      simp [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]
    · intro tr ⟨hv, hend⟩
      rw [validGlobalTrace_empty_left_eq hv] at hend
      simp [endsWithOp] at hend
    · intro tr ⟨hv, hend⟩
      rw [validGlobalTrace_empty_left_eq hv] at hend
      simp [endsWithOp] at hend
  | succ k =>
    have hne : (k + 1 == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hscore : traceAffineScore sub o e [] (ts.take (k + 1))
        (List.replicate (k + 1) .del) = -(Int.ofNat (o + e * (k + 1))) := by
      have hsub0 : traceSubScore sub [] (ts.take (k + 1)) (List.replicate (k + 1) .del) = 0 := by
        simpa [htake_len] using traceSubScore_replicate_del sub (ts.take (k + 1))
      simp [traceAffineScore, hsub0, affineGapCost, hne]
    have hv_rep : ValidGlobalTrace [] (ts.take (k + 1)) (List.replicate (k + 1) .del) := by
      simpa [htake_len] using ValidGlobalTrace.empty_left_replicate (ts.take (k + 1))
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨List.replicate (k + 1) .del, hv_rep, hscore⟩, ?_⟩
      intro tr hv
      have heq := validGlobalTrace_empty_left_eq hv
      rw [htake_len] at heq
      rw [heq, hscore]
      exact Int.le_refl _
    · intro tr ⟨hv, hend⟩
      have heq := validGlobalTrace_empty_left_eq hv
      rw [htake_len] at heq
      rw [heq, replicate_endsWith_diff_op (by decide) (k + 1)] at hend
      cases hend
    · refine ⟨⟨List.replicate (k + 1) .del, ⟨hv_rep, replicate_getLast_succ .del k⟩, hscore⟩, ?_⟩
      intro tr ⟨hv, _⟩
      have heq := validGlobalTrace_empty_left_eq hv
      rw [htake_len] at heq
      rw [heq, hscore]
      exact Int.le_refl _

/-- Key Gotoh insertion transition lemma: valid at BOTH `j = 0` (`ts' = []`) and `j > 0`. -/
private theorem nw_ins_step_opt (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qs ts' : List UInt8) (x : UInt8) (up : GotohCell)
    (hUp : NWCellSpec sub o e qs ts' up) :
    IsOptScoreVal (fun tr' => ValidGlobalTrace (qs ++ [x]) ts' tr' ∧ endsWithOp .ins tr' = true)
      (traceAffineScore sub o e (qs ++ [x]) ts')
      (ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e)) := by
  rcases validGlobalTrace_exists qs ts' with ⟨trEx, hvEx⟩
  rcases hUp.hOpt.nonempty_val hvEx with ⟨vh, hvh⟩
  have hH := hUp.hOpt
  rw [hvh] at hH
  rcases hH with ⟨⟨trH, hvH, hsH⟩, hmaxH⟩
  have mkInsValid : ∀ {tr0}, ValidGlobalTrace qs ts' tr0 →
      ValidGlobalTrace (qs ++ [x]) ts' (tr0 ++ [.ins]) ∧ endsWithOp .ins (tr0 ++ [.ins]) = true := by
    intro tr0 hv0
    have hv' := hv0.append (.ins (x := x) .nil)
    simp only [List.append_nil] at hv'
    exact ⟨hv', by simp [endsWithOp_snoc]⟩
  have hmaxBound : ∀ tr', ValidGlobalTrace (qs ++ [x]) ts' tr' ∧ endsWithOp .ins tr' = true →
      ∀ vTarget, ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e) = .val vTarget →
        traceAffineScore sub o e (qs ++ [x]) ts' tr' ≤ vTarget := by
    intro tr' ⟨hv', hend'⟩ vTarget hTarget
    rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _⟩ |
        ⟨_, _, _, _, _, _, _, rfl, _, _⟩ | ⟨qs0, tr0, x0, hqEq, rfl, hv0⟩ | ⟨_, _, _, _, rfl, _⟩
    · simp [endsWithOp] at hend'
    · simp [endsWithOp_snoc] at hend'
    · simp [endsWithOp_snoc] at hend'
    · rcases snoc_inj hqEq with ⟨rfl, rfl⟩
      rw [traceAffineScore_snoc_ins sub o e hv0 x]
      by_cases he0 : endsWithOp .ins tr0 = true
      · simp only [he0, ↓reduceIte]
        have hI := hUp.insOpt
        rcases hI.nonempty_val ⟨hv0, he0⟩ with ⟨vi, hvi⟩
        rw [hvi] at hI
        have hleI := hI.2 tr0 ⟨hv0, he0⟩
        rw [hvh, hvi] at hTarget
        simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
        split at hTarget <;> simp only [Int.ofNat_eq_natCast] at * <;> omega
      · have he0f : endsWithOp .ins tr0 = false := Bool.eq_false_iff.mpr he0
        simp only [he0f, Bool.false_eq_true, ↓reduceIte]
        have hleH := hmaxH tr0 hv0
        rw [hvh] at hTarget
        cases hvi : up.ins with
        | negInf =>
          rw [hvi] at hTarget
          simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
          simp only [Int.ofNat_eq_natCast] at *; omega
        | val vi =>
          rw [hvi] at hTarget
          simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
          split at hTarget <;> simp only [Int.ofNat_eq_natCast] at * <;> omega
    · simp [endsWithOp_snoc] at hend'
  rw [hvh]
  cases hvi : up.ins with
  | negInf =>
    simp only [ScoreVal.subNat, ScoreVal.max, IsOptScoreVal]
    refine ⟨?_, fun tr' htr' => hmaxBound tr' htr' _ (by rw [hvh, hvi]; rfl)⟩
    have hnoIns : endsWithOp .ins trH = false := by
      have hI := hUp.insOpt; rw [hvi] at hI
      exact Bool.eq_false_iff.mpr (fun ht => hI trH ⟨hvH, ht⟩)
    refine ⟨trH ++ [.ins], mkInsValid hvH, ?_⟩
    rw [traceAffineScore_snoc_ins sub o e hvH x, hnoIns, hsH]
    rfl
  | val vi =>
    have hI := hUp.insOpt; rw [hvi] at hI
    rcases hI with ⟨⟨trI, ⟨hvI, heI⟩, hsI⟩, hmaxI⟩
    simp only [ScoreVal.subNat, ScoreVal.max]
    by_cases hcmp : vh - Int.ofNat (o + e) ≥ vi - Int.ofNat e
    · have hTargetEq : ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e) =
          .val (vh - Int.ofNat (o + e)) := by
        rw [hvh, hvi]; simp only [ScoreVal.subNat, ScoreVal.max, hcmp, ↓reduceIte]
      simp only [hcmp, ↓reduceIte, IsOptScoreVal]
      refine ⟨?_, fun tr' htr' => hmaxBound tr' htr' _ hTargetEq⟩
      by_cases heH : endsWithOp .ins trH = true
      · have hle := hmaxI trH ⟨hvH, heH⟩
        have ho0 : o = 0 := by simp only [Int.ofNat_eq_natCast] at hcmp; omega
        refine ⟨trI ++ [.ins], mkInsValid hvI, ?_⟩
        rw [traceAffineScore_snoc_ins sub o e hvI x, heI, hsI]
        simp only [↓reduceIte, Int.ofNat_eq_natCast, ho0] at hcmp ⊢
        omega
      · have heHf : endsWithOp .ins trH = false := Bool.eq_false_iff.mpr heH
        refine ⟨trH ++ [.ins], mkInsValid hvH, ?_⟩
        rw [traceAffineScore_snoc_ins sub o e hvH x, heHf, hsH]
        rfl
    · have hTargetEq : ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e) =
          .val (vi - Int.ofNat e) := by
        rw [hvh, hvi]; simp only [ScoreVal.subNat, ScoreVal.max, hcmp, ↓reduceIte]
      simp only [hcmp, ↓reduceIte, IsOptScoreVal]
      refine ⟨?_, fun tr' htr' => hmaxBound tr' htr' _ hTargetEq⟩
      refine ⟨trI ++ [.ins], mkInsValid hvI, ?_⟩
      rw [traceAffineScore_snoc_ins sub o e hvI x, heI, hsI]
      simp only [↓reduceIte]

/-- Key Gotoh deletion transition lemma (`ts ++ [y]`). -/
private theorem nw_del_step_opt (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qs' ts : List UInt8) (y : UInt8) (left : GotohCell)
    (hLeft : NWCellSpec sub o e qs' ts left) :
    IsOptScoreVal (fun tr' => ValidGlobalTrace qs' (ts ++ [y]) tr' ∧ endsWithOp .del tr' = true)
      (traceAffineScore sub o e qs' (ts ++ [y]))
      (ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e)) := by
  rcases validGlobalTrace_exists qs' ts with ⟨trEx, hvEx⟩
  rcases hLeft.hOpt.nonempty_val hvEx with ⟨vh, hvh⟩
  have hH := hLeft.hOpt
  rw [hvh] at hH
  rcases hH with ⟨⟨trH, hvH, hsH⟩, hmaxH⟩
  have mkDelValid : ∀ {tr0}, ValidGlobalTrace qs' ts tr0 →
      ValidGlobalTrace qs' (ts ++ [y]) (tr0 ++ [.del]) ∧ endsWithOp .del (tr0 ++ [.del]) = true := by
    intro tr0 hv0
    have hv' := hv0.append (.del (y := y) .nil)
    simp only [List.append_nil] at hv'
    exact ⟨hv', by simp [endsWithOp_snoc]⟩
  have hmaxBound : ∀ tr', ValidGlobalTrace qs' (ts ++ [y]) tr' ∧ endsWithOp .del tr' = true →
      ∀ vTarget, ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e) = .val vTarget →
        traceAffineScore sub o e qs' (ts ++ [y]) tr' ≤ vTarget := by
    intro tr' ⟨hv', hend'⟩ vTarget hTarget
    rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _⟩ |
        ⟨_, _, _, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨ts0, tr0, y0, htEq, rfl, hv0⟩
    · simp [endsWithOp] at hend'
    · simp [endsWithOp_snoc] at hend'
    · simp [endsWithOp_snoc] at hend'
    · simp [endsWithOp_snoc] at hend'
    · rcases snoc_inj htEq with ⟨rfl, rfl⟩
      rw [traceAffineScore_snoc_del sub o e hv0 y]
      by_cases hd0 : endsWithOp .del tr0 = true
      · simp only [hd0, ↓reduceIte]
        have hD := hLeft.delOpt
        rcases hD.nonempty_val ⟨hv0, hd0⟩ with ⟨vd, hvd⟩
        rw [hvd] at hD
        have hleD := hD.2 tr0 ⟨hv0, hd0⟩
        rw [hvh, hvd] at hTarget
        simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
        split at hTarget <;> simp only [Int.ofNat_eq_natCast] at * <;> omega
      · have hd0f : endsWithOp .del tr0 = false := Bool.eq_false_iff.mpr hd0
        simp only [hd0f, Bool.false_eq_true, ↓reduceIte]
        have hleH := hmaxH tr0 hv0
        rw [hvh] at hTarget
        cases hvd : left.del with
        | negInf =>
          rw [hvd] at hTarget
          simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
          simp only [Int.ofNat_eq_natCast] at *; omega
        | val vd =>
          rw [hvd] at hTarget
          simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
          split at hTarget <;> simp only [Int.ofNat_eq_natCast] at * <;> omega
  rw [hvh]
  cases hvd : left.del with
  | negInf =>
    simp only [ScoreVal.subNat, ScoreVal.max, IsOptScoreVal]
    refine ⟨?_, fun tr' htr' => hmaxBound tr' htr' _ (by rw [hvh, hvd]; rfl)⟩
    have hnoDel : endsWithOp .del trH = false := by
      have hD := hLeft.delOpt; rw [hvd] at hD
      exact Bool.eq_false_iff.mpr (fun ht => hD trH ⟨hvH, ht⟩)
    refine ⟨trH ++ [.del], mkDelValid hvH, ?_⟩
    rw [traceAffineScore_snoc_del sub o e hvH y, hnoDel, hsH]
    rfl
  | val vd =>
    have hD := hLeft.delOpt; rw [hvd] at hD
    rcases hD with ⟨⟨trD, ⟨hvD, hdD⟩, hsD⟩, hmaxD⟩
    simp only [ScoreVal.subNat, ScoreVal.max]
    by_cases hcmp : vh - Int.ofNat (o + e) ≥ vd - Int.ofNat e
    · have hTargetEq : ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e) =
          .val (vh - Int.ofNat (o + e)) := by
        rw [hvh, hvd]; simp only [ScoreVal.subNat, ScoreVal.max, hcmp, ↓reduceIte]
      simp only [hcmp, ↓reduceIte, IsOptScoreVal]
      refine ⟨?_, fun tr' htr' => hmaxBound tr' htr' _ hTargetEq⟩
      by_cases hdH : endsWithOp .del trH = true
      · have hle := hmaxD trH ⟨hvH, hdH⟩
        have ho0 : o = 0 := by simp only [Int.ofNat_eq_natCast] at hcmp; omega
        refine ⟨trD ++ [.del], mkDelValid hvD, ?_⟩
        rw [traceAffineScore_snoc_del sub o e hvD y, hdD, hsD]
        simp only [↓reduceIte, Int.ofNat_eq_natCast, ho0] at hcmp ⊢
        omega
      · have hdHf : endsWithOp .del trH = false := Bool.eq_false_iff.mpr hdH
        refine ⟨trH ++ [.del], mkDelValid hvH, ?_⟩
        rw [traceAffineScore_snoc_del sub o e hvH y, hdHf, hsH]
        rfl
    · have hTargetEq : ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e) =
          .val (vd - Int.ofNat e) := by
        rw [hvh, hvd]; simp only [ScoreVal.subNat, ScoreVal.max, hcmp, ↓reduceIte]
      simp only [hcmp, ↓reduceIte, IsOptScoreVal]
      refine ⟨?_, fun tr' htr' => hmaxBound tr' htr' _ hTargetEq⟩
      refine ⟨trD ++ [.del], mkDelValid hvD, ?_⟩
      rw [traceAffineScore_snoc_del sub o e hvD y, hdD, hsD]
      simp only [↓reduceIte]

/-- Key Gotoh diagonal substitution transition lemma (`qs ++ [x]`, `ts ++ [y]`). -/
private theorem nw_diag_step_opt (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qs ts : List UInt8) (x y : UInt8) (diag : GotohCell)
    (hDiag : NWCellSpec sub o e qs ts diag) :
    IsOptScoreVal (fun tr' => ValidGlobalTrace (qs ++ [x]) (ts ++ [y]) tr' ∧ endsWithDiag tr')
      (traceAffineScore sub o e (qs ++ [x]) (ts ++ [y]))
      (diag.h.addInt (sub x y)) := by
  rcases validGlobalTrace_exists qs ts with ⟨trEx, hvEx⟩
  rcases hDiag.hOpt.nonempty_val hvEx with ⟨vh, hvh⟩
  have hH := hDiag.hOpt
  rw [hvh] at hH ⊢
  rcases hH with ⟨⟨trH, hvH, hsH⟩, hmaxH⟩
  simp only [ScoreVal.addInt, IsOptScoreVal]
  refine ⟨?_, ?_⟩
  · by_cases hxy : x = y
    · refine ⟨trH ++ [.eq], ⟨hvH.append (.eq hxy .nil), Or.inl (by simp [endsWithOp_snoc])⟩, ?_⟩
      rw [traceAffineScore_snoc_diag sub o e hvH x y .eq (Or.inl rfl), hsH]
    · refine ⟨trH ++ [.diff], ⟨hvH.append (.diff hxy .nil), Or.inr (by simp [endsWithOp_snoc])⟩, ?_⟩
      rw [traceAffineScore_snoc_diag sub o e hvH x y .diff (Or.inr rfl), hsH]
  · intro tr' ⟨hv', hdiag'⟩
    rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨qs0, ts0, tr0, x0, y0, hqEq, htEq, rfl, _, hv0⟩ |
        ⟨qs0, ts0, tr0, x0, y0, hqEq, htEq, rfl, _, hv0⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
    · simp [endsWithDiag, endsWithOp] at hdiag'
    · rcases snoc_inj hqEq with ⟨rfl, rfl⟩
      rcases snoc_inj htEq with ⟨rfl, rfl⟩
      rw [traceAffineScore_snoc_diag sub o e hv0 x y .eq (Or.inl rfl)]
      have hle := hmaxH tr0 hv0
      omega
    · rcases snoc_inj hqEq with ⟨rfl, rfl⟩
      rcases snoc_inj htEq with ⟨rfl, rfl⟩
      rw [traceAffineScore_snoc_diag sub o e hv0 x y .diff (Or.inr rfl)]
      have hle := hmaxH tr0 hv0
      omega
    · simp [endsWithDiag, endsWithOp_snoc] at hdiag'
    · simp [endsWithDiag, endsWithOp_snoc] at hdiag'

theorem nwStepRow_optimal (sub : UInt8 → UInt8 → Int) (o e : Nat)
    {qsPrefix ts : List UInt8} {prevRow : List GotohCell}
    (qByte : UInt8) (hprev : NWRowOptimal sub o e qsPrefix ts prevRow) :
    NWRowOptimal sub o e (qsPrefix ++ [qByte]) ts (nwStepRow sub o e qByte ts prevRow) := by
  rcases hprev with ⟨hlen, hopt⟩
  have hcur_len := nwStepRow_length sub o e qByte ts prevRow hlen
  refine ⟨hcur_len, ?_⟩
  intro j hj
  induction j with
  | zero =>
    rw [nwStepRow_getElem_zero sub o e qByte ts prevRow hlen]
    simp only [List.take_zero]
    have h0 := hopt 0 (Nat.zero_le _)
    simp only [List.take_zero] at h0
    have hins := nw_ins_step_opt sub o e qsPrefix [] qByte (prevRow[0]'(by omega)) h0
    refine ⟨?_, hins, ?_⟩
    · refine IsOptScoreVal.congr ?_ hins
      intro tr'
      constructor
      · exact fun h => h.1
      · intro hv'
        refine ⟨hv', ?_⟩
        rcases snoc_cases hv' with ⟨hqEq, _, _⟩ | ⟨_, _, _, _, _, _, htEq, _, _, _⟩ |
            ⟨_, _, _, _, _, _, htEq, _, _, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, htEq, _, _⟩
        · simp at hqEq
        · simp at htEq
        · simp at htEq
        · simp [endsWithOp_snoc]
        · simp at htEq
    · intro tr' ⟨hv', hdel⟩
      rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, htEq, _, _, _⟩ |
          ⟨_, _, _, _, _, _, htEq, _, _, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, htEq, _, _⟩
      · simp [endsWithOp] at hdel
      · simp at htEq
      · simp at htEq
      · simp [endsWithOp_snoc] at hdel
      · simp at htEq
  | succ k ih =>
    have hk_lt : k < ts.length := by omega
    rw [nwStepRow_getElem_succ sub o e qByte ts prevRow hlen k hk_lt]
    rw [take_succ_snoc ts k hk_lt]
    have hDiag := hopt k (by omega)
    have hUp   := hopt (k + 1) hj
    rw [take_succ_snoc ts k hk_lt] at hUp
    have hLeft := ih (by omega)
    have hM := nw_diag_step_opt sub o e qsPrefix (ts.take k) qByte (ts[k]'hk_lt) _ hDiag
    have hI := nw_ins_step_opt  sub o e qsPrefix (ts.take k ++ [ts[k]'hk_lt]) qByte _ hUp
    have hD := nw_del_step_opt  sub o e (qsPrefix ++ [qByte]) (ts.take k) (ts[k]'hk_lt) _ hLeft
    refine ⟨?_, hI, hD⟩
    have hUnion := hM.union (hI.union hD)
    refine IsOptScoreVal.congr ?_ hUnion
    intro tr'
    constructor
    · rintro (⟨hv, _⟩ | ⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
    · intro hv'
      rcases snoc_cases hv' with ⟨hqEq, _, _⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _⟩ |
          ⟨_, _, _, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
      · simp at hqEq
      · exact Or.inl ⟨hv', Or.inl (by simp [endsWithOp_snoc])⟩
      · exact Or.inl ⟨hv', Or.inr (by simp [endsWithOp_snoc])⟩
      · exact Or.inr (Or.inl ⟨hv', by simp [endsWithOp_snoc]⟩)
      · exact Or.inr (Or.inr ⟨hv', by simp [endsWithOp_snoc]⟩)

private theorem foldl_nwStepRow_optimal (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsRem qsPrefix ts : List UInt8) (row : List GotohCell)
    (hrow : NWRowOptimal sub o e qsPrefix ts row) :
    NWRowOptimal sub o e (qsPrefix ++ qsRem) ts
      (qsRem.foldl (fun r q => nwStepRow sub o e q ts r) row) := by
  induction qsRem generalizing qsPrefix row with
  | nil => simpa using hrow
  | cons q rest ih =>
    simpa [List.append_assoc] using
      ih (qsPrefix ++ [q]) (nwStepRow sub o e q ts row) (nwStepRow_optimal sub o e q hrow)

theorem nwFinalRow_optimal (sub : UInt8 → UInt8 → Int) (o e : Nat) (qs ts : List UInt8) :
    NWRowOptimal sub o e qs ts (nwFinalRow sub o e qs ts) := by
  unfold nwFinalRow
  simpa using foldl_nwStepRow_optimal sub o e qs [] ts (nwInitRow o e ts.length)
    (nwInitRow_optimal sub o e ts)

/-- **First Refinement Theorem (Global `NW`)**:
    `refGotohGlobalScore` satisfies `IsOptimalAffineGlobal` for all sequences and parameters. -/
theorem refGotohGlobalScore_isOptimal (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qs ts : List UInt8) :
    IsOptimalAffineGlobal sub o e qs ts (refGotohGlobalScore sub o e qs ts) := by
  unfold refGotohGlobalScore
  have hfinal := nwFinalRow_optimal sub o e qs ts
  rw [getLastD_eq_getElem_last (nwFinalRow sub o e qs ts) ts.length hfinal.hlen]
  have hcell := hfinal.hopt ts.length (Nat.le_refl _)
  simp only [List.take_length] at hcell
  rcases validGlobalTrace_exists qs ts with ⟨trEx, hvEx⟩
  rcases hcell.hOpt.nonempty_val hvEx with ⟨v, hv⟩
  have hH := hcell.hOpt
  rw [hv] at hH ⊢
  exact hH

/-! ## Local Gotoh (`SW`) Pure-List Recurrence & First Refinement Proof (Part B) -/

/-- Row 0 initialization for local Smith-Waterman-Gotoh alignment (`qs = []`, `j = 0 .. m`). -/
def swInitRow (o e m : Nat) : List GotohCell :=
  (List.range (m + 1)).map fun j =>
    if j == 0 then
      { h := .val 0, ins := .negInf, del := .negInf }
    else
      { h := .val 0, ins := .negInf, del := .val (-(Int.ofNat (o + e))) }

/-- Inner horizontal Gotoh scan for local Smith-Waterman alignment (`j = 1 .. m`), floored at `0`. -/
def swStepRowAux (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8) :
    List UInt8 → GotohCell → List GotohCell → GotohCell → List GotohCell
  | tByte :: tsRest, diag, up :: prevRest, left =>
    let mVal   := diag.h.addInt (sub qByte tByte)
    let insVal := ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e)
    let delVal := ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e)
    let hVal   := ScoreVal.max (.val 0) (ScoreVal.max mVal (ScoreVal.max insVal delVal))
    let cur    := { h := hVal, ins := insVal, del := delVal }
    cur :: swStepRowAux sub o e qByte tsRest up prevRest cur
  | _, _, _, _ => []

/-- Advance one query byte `qByte` in local Smith-Waterman-Gotoh DP. -/
def swStepRow (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8) (ts : List UInt8) :
    List GotohCell → List GotohCell
  | [] => []
  | prev0 :: prevTail =>
    let ins0 := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
    let h0   := ScoreVal.max (.val 0) ins0
    let cur0 : GotohCell := { h := h0, ins := ins0, del := .negInf }
    cur0 :: swStepRowAux sub o e qByte ts prev0 prevTail cur0

/-- Maximum `h` score across a Gotoh row (floored at `0`). -/
def rowMaxH (row : List GotohCell) : Int :=
  row.foldl (fun best c => max best (c.h.getValD 0)) 0

/-- Scan all rows of `qs` while accumulating the global maximum local `h` score. -/
def swFoldRows (sub : UInt8 → UInt8 → Int) (o e : Nat) (qs ts : List UInt8) :
    List GotohCell × Int :=
  let row0 := swInitRow o e ts.length
  qs.foldl
    (fun acc qByte =>
      let nextRow := swStepRow sub o e qByte ts acc.1
      (nextRow, max acc.2 (rowMaxH nextRow)))
    (row0, rowMaxH row0)

/-- Pure-functional reference local Smith-Waterman-Gotoh optimal score. -/
def refGotohLocalScore (sub : UInt8 → UInt8 → Int) (o e : Nat) (qs ts : List UInt8) : Int :=
  (swFoldRows sub o e qs ts).2

/-! ### Structural Indexing Lemmas for `SW` -/

@[simp]
theorem swInitRow_length (o e m : Nat) : (swInitRow o e m).length = m + 1 := by
  simp [swInitRow]

theorem swInitRow_getElem (o e m j : Nat) (hj : j < m + 1) :
    (swInitRow o e m)[j]'(by simp [swInitRow]; exact hj) =
      (if j == 0 then
        { h := .val 0, ins := .negInf, del := .negInf }
      else
        { h := .val 0, ins := .negInf, del := .val (-(Int.ofNat (o + e))) }) := by
  simp [swInitRow]

theorem swStepRowAux_length (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (diag : GotohCell) (prevTail : List GotohCell) (left : GotohCell)
    (hlen : prevTail.length = ts.length) :
    (swStepRowAux sub o e qByte ts diag prevTail left).length = ts.length := by
  induction ts generalizing diag prevTail left with
  | nil => cases prevTail <;> simp [swStepRowAux]
  | cons tByte tsRest ih =>
    cases prevTail with
    | nil => simp at hlen
    | cons up prevRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp [swStepRowAux, ih up prevRest _ hlen]

theorem swStepRow_length (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (prevRow : List GotohCell) (hlen : prevRow.length = ts.length + 1) :
    (swStepRow sub o e qByte ts prevRow).length = ts.length + 1 := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp [swStepRow, swStepRowAux_length sub o e qByte ts prev0 prevTail _ hlen]

theorem swStepRow_getElem_zero (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (prevRow : List GotohCell) (hlen : prevRow.length = ts.length + 1) :
    (swStepRow sub o e qByte ts prevRow)[0]'(by rw [swStepRow_length _ _ _ _ _ _ hlen]; omega) =
      let prev0 := prevRow[0]'(by omega)
      let ins0 := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
      { h := ScoreVal.max (.val 0) ins0, ins := ins0, del := .negInf } := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail => rfl

private theorem swStepRowAux_recurrence (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (diag : GotohCell) (prevTail : List GotohCell) (left : GotohCell)
    (hlen : prevTail.length = ts.length) (k : Nat) (hk : k < ts.length) :
    let prev := diag :: prevTail
    let cur  := left :: swStepRowAux sub o e qByte ts diag prevTail left
    have hcur_len : cur.length = ts.length + 1 := by
      simp [cur, swStepRowAux_length sub o e qByte ts diag prevTail left hlen]
    cur[k + 1]'(by omega) =
      let dCell  := prev[k]'(by simp [prev]; omega)
      let uCell  := prev[k + 1]'(by simp [prev]; omega)
      let lCell  := cur[k]'(by omega)
      let mVal   := dCell.h.addInt (sub qByte (ts[k]'hk))
      let insVal := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
      let delVal := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
      let hVal   := ScoreVal.max (.val 0) (ScoreVal.max mVal (ScoreVal.max insVal delVal))
      { h := hVal, ins := insVal, del := delVal } := by
  induction ts generalizing diag prevTail left k with
  | nil => simp at hk
  | cons tByte tsRest ih =>
    cases prevTail with
    | nil => simp at hlen
    | cons up prevRest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases k with
      | zero => rfl
      | succ k' =>
        have hk' : k' < tsRest.length := by simp at hk; omega
        simpa [swStepRowAux] using ih up prevRest _ hlen k' hk'

theorem swStepRow_getElem_succ (sub : UInt8 → UInt8 → Int) (o e : Nat) (qByte : UInt8)
    (ts : List UInt8) (prevRow : List GotohCell) (hlen : prevRow.length = ts.length + 1)
    (j : Nat) (hj : j < ts.length) :
    let curRow := swStepRow sub o e qByte ts prevRow
    have hcur : curRow.length = ts.length + 1 := swStepRow_length sub o e qByte ts prevRow hlen
    curRow[j + 1]'(by omega) =
      let dCell  := prevRow[j]'(by omega)
      let uCell  := prevRow[j + 1]'(by omega)
      let lCell  := curRow[j]'(by omega)
      let mVal   := dCell.h.addInt (sub qByte (ts[j]'hj))
      let insVal := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
      let delVal := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
      let hVal   := ScoreVal.max (.val 0) (ScoreVal.max mVal (ScoreVal.max insVal delVal))
      { h := hVal, ins := insVal, del := delVal } := by
  cases prevRow with
  | nil => simp at hlen
  | cons prev0 prevTail =>
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simpa [swStepRow] using swStepRowAux_recurrence sub o e qByte ts prev0 prevTail _ hlen j hj

/-! ### Suffix-Alignment Invariant for Local Gotoh (`SW`) -/

/-- Witness `(qStart, tStart, tr)` for local alignments ending at `(qsP, tsP)`. -/
structure LocalSuffix where
  qStart : Nat
  tStart : Nat
  tr     : Trace
  deriving DecidableEq, Repr, Inhabited

def ValidSuffix (qsP tsP : List UInt8) (w : LocalSuffix) : Prop :=
  w.qStart ≤ qsP.length ∧ w.tStart ≤ tsP.length ∧
    ValidGlobalTrace (qsP.drop w.qStart) (tsP.drop w.tStart) w.tr

def suffixScore (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsP tsP : List UInt8) (w : LocalSuffix) : Int :=
  traceAffineScore sub o e (qsP.drop w.qStart) (tsP.drop w.tStart) w.tr

/-- Exact 3-state invariant for a Smith-Waterman-Gotoh cell at `(qsP, tsP)`. -/
structure SWCellSpec (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsP tsP : List UInt8) (cell : GotohCell) : Prop where
  hOpt   : IsOptScoreVal (ValidSuffix qsP tsP)
             (suffixScore sub o e qsP tsP) cell.h
  insOpt : IsOptScoreVal (fun w => ValidSuffix qsP tsP w ∧ endsWithOp .ins w.tr = true)
             (suffixScore sub o e qsP tsP) cell.ins
  delOpt : IsOptScoreVal (fun w => ValidSuffix qsP tsP w ∧ endsWithOp .del w.tr = true)
             (suffixScore sub o e qsP tsP) cell.del

structure SWRowOptimal (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsPrefix ts : List UInt8) (row : List GotohCell) : Prop where
  hlen : row.length = ts.length + 1
  hopt : ∀ j (hj : j ≤ ts.length),
    SWCellSpec sub o e qsPrefix (ts.take j) (row[j]'(by omega))

private theorem validSuffix_empty_exists (qsP tsP : List UInt8) :
    ValidSuffix qsP tsP ⟨qsP.length, tsP.length, []⟩ := by
  refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
  simpa using ValidGlobalTrace.nil

private theorem drop_snoc_of_nonempty {xs : List UInt8} {x : UInt8} {s : Nat}
    (hs : s ≤ (xs ++ [x]).length)
    (hne : (xs ++ [x]).drop s ≠ []) :
    s ≤ xs.length ∧ (xs ++ [x]).drop s = xs.drop s ++ [x] := by
  by_cases hs_le : s ≤ xs.length
  · exact ⟨hs_le, List.drop_append_of_le_length hs_le⟩
  · have hlen : (xs ++ [x]).length = xs.length + 1 := by simp
    have heq : s = (xs ++ [x]).length := by omega
    subst heq
    exact False.elim (hne List.drop_length)

theorem swInitRow_optimal (sub : UInt8 → UInt8 → Int) (o e : Nat) (ts : List UInt8) :
    SWRowOptimal sub o e [] ts (swInitRow o e ts.length) := by
  refine ⟨swInitRow_length o e ts.length, ?_⟩
  intro j hj
  rw [swInitRow_getElem o e ts.length j (by omega)]
  have htake_len : (ts.take j).length = j := List.length_take_of_le hj
  cases j with
  | zero =>
    simp only [beq_self_eq_true, ↓reduceIte, List.take_zero]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨⟨0, 0, []⟩, validSuffix_empty_exists [] [],
              by simp [suffixScore, traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]⟩, ?_⟩
      rintro ⟨qs0, ts0, tr⟩ ⟨_, _, hv⟩
      simp only [List.drop_nil] at hv
      rw [validGlobalTrace_empty_left_eq hv]
      simp [suffixScore, traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]
    · rintro ⟨qs0, ts0, tr⟩ ⟨⟨_, _, hv⟩, hend⟩
      simp only [List.drop_nil] at hv
      rw [validGlobalTrace_empty_left_eq hv] at hend
      simp [endsWithOp] at hend
    · rintro ⟨qs0, ts0, tr⟩ ⟨⟨_, _, hv⟩, hend⟩
      simp only [List.drop_nil] at hv
      rw [validGlobalTrace_empty_left_eq hv] at hend
      simp [endsWithOp] at hend
  | succ k =>
    have hne : (k + 1 == 0) = false := beq_false_of_ne (by omega)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨⟨⟨0, k + 1, []⟩, by simp [ValidSuffix, htake_len]; exact .nil,
              by simp [suffixScore, traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]⟩, ?_⟩
      rintro ⟨qs0, ts0, tr⟩ ⟨_, _, hv⟩
      simp only [List.drop_nil] at hv
      have heq := validGlobalTrace_empty_left_eq hv
      rw [heq]
      have hsub0 := traceSubScore_replicate_del sub ((ts.take (k + 1)).drop ts0)
      unfold suffixScore traceAffineScore
      simp only [List.drop_nil, hsub0, fsmGapPenalty_replicate_del, Int.zero_sub, Int.ofNat_eq_natCast]
      omega
    · rintro ⟨qs0, ts0, tr⟩ ⟨⟨_, _, hv⟩, hend⟩
      simp only [List.drop_nil] at hv
      rw [validGlobalTrace_empty_left_eq hv, replicate_endsWith_diff_op (by decide) _] at hend
      cases hend
    · have hdrop1_len : ((ts.take (k + 1)).drop k).length = 1 := by simp [htake_len]
      have hv1 : ValidGlobalTrace ([] : List UInt8) ((ts.take (k + 1)).drop k) [.del] := by
        simpa [hdrop1_len] using ValidGlobalTrace.empty_left_replicate ((ts.take (k + 1)).drop k)
      have hsc1 : suffixScore sub o e [] (ts.take (k + 1)) ⟨0, k, [.del]⟩ = -(Int.ofNat (o + e)) := by
        have hsub0 : traceSubScore sub [] ((ts.take (k + 1)).drop k) [.del] = 0 := by
          simpa [hdrop1_len] using traceSubScore_replicate_del sub ((ts.take (k + 1)).drop k)
        simp [suffixScore, traceAffineScore, hsub0, fsmGapPenalty, fsmGapPenaltyAux, stepGapCost]
      refine ⟨⟨⟨0, k, [.del]⟩, ⟨⟨Nat.le_refl 0, by dsimp only; rw [htake_len]; omega, hv1⟩, rfl⟩, hsc1⟩, ?_⟩
      rintro ⟨qs0, ts0, tr⟩ ⟨⟨_, hts0, hv⟩, hend⟩
      simp only [List.drop_nil] at hv
      have heq := validGlobalTrace_empty_left_eq hv
      have hrem_pos : ((ts.take (k + 1)).drop ts0).length ≥ 1 := by
        cases hlen_rem : ((ts.take (k + 1)).drop ts0).length with
        | zero =>
          rw [heq, hlen_rem] at hend
          simp [endsWithOp] at hend
        | succ m => omega
      unfold suffixScore traceAffineScore
      simp only [List.drop_nil]
      rw [heq]
      rw [traceSubScore_replicate_del, fsmGapPenalty_replicate_del]
      have hne_rem : (((ts.take (k + 1)).drop ts0).length == 0) = false :=
        beq_false_of_ne (by omega)
      simp only [affineGapCost, hne_rem, Bool.false_eq_true, ↓reduceIte, Int.zero_sub, Int.ofNat_eq_natCast]
      have hmul : e ≤ e * ((ts.take (k + 1)).drop ts0).length := by
        simpa using Nat.mul_le_mul_left e hrem_pos
      omega

private theorem sw_ins_step_opt (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsP tsP : List UInt8) (x : UInt8) (up : GotohCell)
    (hUp : SWCellSpec sub o e qsP tsP up) :
    IsOptScoreVal (fun w => ValidSuffix (qsP ++ [x]) tsP w ∧ endsWithOp .ins w.tr = true)
      (suffixScore sub o e (qsP ++ [x]) tsP)
      (ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e)) := by
  rcases hUp.hOpt.nonempty_val (validSuffix_empty_exists qsP tsP) with ⟨vh, hvh⟩
  have hH := hUp.hOpt; rw [hvh] at hH
  rcases hH with ⟨⟨wH, hwH, hsH⟩, hmaxH⟩
  have mkIns : ∀ {w0 : LocalSuffix}, ValidSuffix qsP tsP w0 →
      ValidSuffix (qsP ++ [x]) tsP ⟨w0.qStart, w0.tStart, w0.tr ++ [.ins]⟩ ∧
        endsWithOp .ins (w0.tr ++ [.ins]) = true := by
    rintro ⟨qs0, ts0, tr0⟩ ⟨hq0, ht0, hv0⟩
    dsimp only at hq0 ht0 hv0 ⊢
    have hv' := hv0.append (.ins (x := x) .nil)
    simp only [List.append_nil, ← List.drop_append_of_le_length hq0] at hv'
    exact ⟨⟨by simp; omega, ht0, hv'⟩, by simp [endsWithOp_snoc]⟩
  have hmaxBound : ∀ w', ValidSuffix (qsP ++ [x]) tsP w' ∧ endsWithOp .ins w'.tr = true →
      ∀ vTarget, ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e) = .val vTarget →
        suffixScore sub o e (qsP ++ [x]) tsP w' ≤ vTarget := by
    rintro ⟨qs0, ts0, tr'⟩ ⟨⟨hq0, ht0, hv'⟩, hend'⟩ vTarget hTarget
    dsimp only at hq0 ht0 hv' hend'
    rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _⟩ |
        ⟨_, _, _, _, _, _, _, rfl, _, _⟩ | ⟨qSub, tr0, x0, hqEq, rfl, hv0⟩ | ⟨_, _, _, _, rfl, _⟩
    · simp [endsWithOp] at hend'
    · simp [endsWithOp_snoc] at hend'
    · simp [endsWithOp_snoc] at hend'
    · have hne : (qsP ++ [x]).drop qs0 ≠ [] := by rw [hqEq]; simp
      rcases drop_snoc_of_nonempty hq0 hne with ⟨hq0_le, hdrop_eq⟩
      rw [hdrop_eq] at hqEq
      rcases snoc_inj hqEq with ⟨hqSub, hx0⟩
      subst hqSub; subst hx0
      have hw0 : ValidSuffix qsP tsP ⟨qs0, ts0, tr0⟩ := ⟨hq0_le, ht0, hv0⟩
      unfold suffixScore; dsimp only
      rw [hdrop_eq, traceAffineScore_snoc_ins sub o e hv0 x]
      by_cases he0 : endsWithOp .ins tr0 = true
      · simp only [he0, ↓reduceIte]
        have hI := hUp.insOpt
        rcases hI.nonempty_val ⟨hw0, he0⟩ with ⟨vi, hvi⟩
        rw [hvi] at hI
        have hleI := hI.2 ⟨qs0, ts0, tr0⟩ ⟨hw0, he0⟩
        unfold suffixScore at hleI; dsimp only at hleI
        rw [hvh, hvi] at hTarget
        simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
        split at hTarget <;> simp only [Int.ofNat_eq_natCast] at * <;> omega
      · have he0f : endsWithOp .ins tr0 = false := Bool.eq_false_iff.mpr he0
        simp only [he0f, Bool.false_eq_true, ↓reduceIte]
        have hleH := hmaxH ⟨qs0, ts0, tr0⟩ hw0
        unfold suffixScore at hleH; dsimp only at hleH
        rw [hvh] at hTarget
        cases hvi : up.ins with
        | negInf =>
          rw [hvi] at hTarget
          simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
          simp only [Int.ofNat_eq_natCast] at *; omega
        | val vi =>
          rw [hvi] at hTarget
          simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
          split at hTarget <;> simp only [Int.ofNat_eq_natCast] at * <;> omega
    · simp [endsWithOp_snoc] at hend'
  rw [hvh]
  rcases wH with ⟨qhH, thH, trH⟩
  cases hvi : up.ins with
  | negInf =>
    simp only [ScoreVal.subNat, ScoreVal.max, IsOptScoreVal]
    refine ⟨?_, fun w' hw' => hmaxBound w' hw' _ (by rw [hvh, hvi]; rfl)⟩
    have hnoIns : endsWithOp .ins trH = false := by
      have hI := hUp.insOpt; rw [hvi] at hI
      exact Bool.eq_false_iff.mpr (fun ht => hI ⟨qhH, thH, trH⟩ ⟨hwH, ht⟩)
    refine ⟨⟨qhH, thH, trH ++ [.ins]⟩, mkIns hwH, ?_⟩
    unfold suffixScore at hsH ⊢; dsimp only at hsH ⊢
    rw [List.drop_append_of_le_length hwH.1, traceAffineScore_snoc_ins sub o e hwH.2.2 x, hnoIns, hsH]
    rfl
  | val vi =>
    have hI := hUp.insOpt; rw [hvi] at hI
    rcases hI with ⟨⟨⟨qhI, thI, trI⟩, ⟨hwI, heI⟩, hsI⟩, hmaxI⟩
    dsimp only at heI
    simp only [ScoreVal.subNat, ScoreVal.max]
    by_cases hcmp : vh - Int.ofNat (o + e) ≥ vi - Int.ofNat e
    · have hTargetEq : ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e) =
          .val (vh - Int.ofNat (o + e)) := by
        rw [hvh, hvi]; simp only [ScoreVal.subNat, ScoreVal.max, hcmp, ↓reduceIte]
      simp only [hcmp, ↓reduceIte, IsOptScoreVal]
      refine ⟨?_, fun w' hw' => hmaxBound w' hw' _ hTargetEq⟩
      by_cases heH : endsWithOp .ins trH = true
      · have hle := hmaxI ⟨qhH, thH, trH⟩ ⟨hwH, heH⟩
        have ho0 : o = 0 := by simp only [Int.ofNat_eq_natCast] at hcmp; omega
        refine ⟨⟨qhI, thI, trI ++ [.ins]⟩, mkIns hwI, ?_⟩
        unfold suffixScore at hsI ⊢; dsimp only at hsI ⊢
        rw [List.drop_append_of_le_length hwI.1, traceAffineScore_snoc_ins sub o e hwI.2.2 x, heI, hsI]
        simp only [↓reduceIte, Int.ofNat_eq_natCast, ho0] at hcmp ⊢; omega
      · have heHf : endsWithOp .ins trH = false := Bool.eq_false_iff.mpr heH
        refine ⟨⟨qhH, thH, trH ++ [.ins]⟩, mkIns hwH, ?_⟩
        unfold suffixScore at hsH ⊢; dsimp only at hsH ⊢
        rw [List.drop_append_of_le_length hwH.1, traceAffineScore_snoc_ins sub o e hwH.2.2 x, heHf, hsH]
        rfl
    · have hTargetEq : ScoreVal.max (up.h.subNat (o + e)) (up.ins.subNat e) =
          .val (vi - Int.ofNat e) := by
        rw [hvh, hvi]; simp only [ScoreVal.subNat, ScoreVal.max, hcmp, ↓reduceIte]
      simp only [hcmp, ↓reduceIte, IsOptScoreVal]
      refine ⟨?_, fun w' hw' => hmaxBound w' hw' _ hTargetEq⟩
      refine ⟨⟨qhI, thI, trI ++ [.ins]⟩, mkIns hwI, ?_⟩
      unfold suffixScore at hsI ⊢; dsimp only at hsI ⊢
      rw [List.drop_append_of_le_length hwI.1, traceAffineScore_snoc_ins sub o e hwI.2.2 x, heI, hsI]
      simp only [↓reduceIte]

private theorem sw_del_step_opt (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsP tsP : List UInt8) (y : UInt8) (left : GotohCell)
    (hLeft : SWCellSpec sub o e qsP tsP left) :
    IsOptScoreVal (fun w => ValidSuffix qsP (tsP ++ [y]) w ∧ endsWithOp .del w.tr = true)
      (suffixScore sub o e qsP (tsP ++ [y]))
      (ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e)) := by
  rcases hLeft.hOpt.nonempty_val (validSuffix_empty_exists qsP tsP) with ⟨vh, hvh⟩
  have hH := hLeft.hOpt; rw [hvh] at hH
  rcases hH with ⟨⟨wH, hwH, hsH⟩, hmaxH⟩
  have mkDel : ∀ {w0 : LocalSuffix}, ValidSuffix qsP tsP w0 →
      ValidSuffix qsP (tsP ++ [y]) ⟨w0.qStart, w0.tStart, w0.tr ++ [.del]⟩ ∧
        endsWithOp .del (w0.tr ++ [.del]) = true := by
    rintro ⟨qs0, ts0, tr0⟩ ⟨hq0, ht0, hv0⟩
    dsimp only at hq0 ht0 hv0 ⊢
    have hv' := hv0.append (.del (y := y) .nil)
    simp only [List.append_nil, ← List.drop_append_of_le_length ht0] at hv'
    exact ⟨⟨hq0, by simp; omega, hv'⟩, by simp [endsWithOp_snoc]⟩
  have hmaxBound : ∀ w', ValidSuffix qsP (tsP ++ [y]) w' ∧ endsWithOp .del w'.tr = true →
      ∀ vTarget, ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e) = .val vTarget →
        suffixScore sub o e qsP (tsP ++ [y]) w' ≤ vTarget := by
    rintro ⟨qs0, ts0, tr'⟩ ⟨⟨hq0, ht0, hv'⟩, hend'⟩ vTarget hTarget
    dsimp only at hq0 ht0 hv' hend'
    rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _⟩ |
        ⟨_, _, _, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨tSub, tr0, y0, htEq, rfl, hv0⟩
    · simp [endsWithOp] at hend'
    · simp [endsWithOp_snoc] at hend'
    · simp [endsWithOp_snoc] at hend'
    · simp [endsWithOp_snoc] at hend'
    · have hne : (tsP ++ [y]).drop ts0 ≠ [] := by rw [htEq]; simp
      rcases drop_snoc_of_nonempty ht0 hne with ⟨ht0_le, hdrop_eq⟩
      rw [hdrop_eq] at htEq
      rcases snoc_inj htEq with ⟨htSub, hy0⟩
      subst htSub; subst hy0
      have hw0 : ValidSuffix qsP tsP ⟨qs0, ts0, tr0⟩ := ⟨hq0, ht0_le, hv0⟩
      unfold suffixScore; dsimp only
      rw [hdrop_eq, traceAffineScore_snoc_del sub o e hv0 y]
      by_cases hd0 : endsWithOp .del tr0 = true
      · simp only [hd0, ↓reduceIte]
        have hD := hLeft.delOpt
        rcases hD.nonempty_val ⟨hw0, hd0⟩ with ⟨vd, hvd⟩
        rw [hvd] at hD
        have hleD := hD.2 ⟨qs0, ts0, tr0⟩ ⟨hw0, hd0⟩
        unfold suffixScore at hleD; dsimp only at hleD
        rw [hvh, hvd] at hTarget
        simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
        split at hTarget <;> simp only [Int.ofNat_eq_natCast] at * <;> omega
      · have hd0f : endsWithOp .del tr0 = false := Bool.eq_false_iff.mpr hd0
        simp only [hd0f, Bool.false_eq_true, ↓reduceIte]
        have hleH := hmaxH ⟨qs0, ts0, tr0⟩ hw0
        unfold suffixScore at hleH; dsimp only at hleH
        rw [hvh] at hTarget
        cases hvd : left.del with
        | negInf =>
          rw [hvd] at hTarget
          simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
          simp only [Int.ofNat_eq_natCast] at *; omega
        | val vd =>
          rw [hvd] at hTarget
          simp only [ScoreVal.subNat, ScoreVal.max, ScoreVal.val.injEq] at hTarget
          split at hTarget <;> simp only [Int.ofNat_eq_natCast] at * <;> omega
  rw [hvh]
  rcases wH with ⟨qhH, thH, trH⟩
  cases hvd : left.del with
  | negInf =>
    simp only [ScoreVal.subNat, ScoreVal.max, IsOptScoreVal]
    refine ⟨?_, fun w' hw' => hmaxBound w' hw' _ (by rw [hvh, hvd]; rfl)⟩
    have hnoDel : endsWithOp .del trH = false := by
      have hD := hLeft.delOpt; rw [hvd] at hD
      exact Bool.eq_false_iff.mpr (fun ht => hD ⟨qhH, thH, trH⟩ ⟨hwH, ht⟩)
    refine ⟨⟨qhH, thH, trH ++ [.del]⟩, mkDel hwH, ?_⟩
    unfold suffixScore at hsH ⊢; dsimp only at hsH ⊢
    rw [List.drop_append_of_le_length hwH.2.1, traceAffineScore_snoc_del sub o e hwH.2.2 y, hnoDel, hsH]
    rfl
  | val vd =>
    have hD := hLeft.delOpt; rw [hvd] at hD
    rcases hD with ⟨⟨⟨qhD, thD, trD⟩, ⟨hwD, hdD⟩, hsD⟩, hmaxD⟩
    dsimp only at hdD
    simp only [ScoreVal.subNat, ScoreVal.max]
    by_cases hcmp : vh - Int.ofNat (o + e) ≥ vd - Int.ofNat e
    · have hTargetEq : ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e) =
          .val (vh - Int.ofNat (o + e)) := by
        rw [hvh, hvd]; simp only [ScoreVal.subNat, ScoreVal.max, hcmp, ↓reduceIte]
      simp only [hcmp, ↓reduceIte, IsOptScoreVal]
      refine ⟨?_, fun w' hw' => hmaxBound w' hw' _ hTargetEq⟩
      by_cases hdH : endsWithOp .del trH = true
      · have hle := hmaxD ⟨qhH, thH, trH⟩ ⟨hwH, hdH⟩
        have ho0 : o = 0 := by simp only [Int.ofNat_eq_natCast] at hcmp; omega
        refine ⟨⟨qhD, thD, trD ++ [.del]⟩, mkDel hwD, ?_⟩
        unfold suffixScore at hsD ⊢; dsimp only at hsD ⊢
        rw [List.drop_append_of_le_length hwD.2.1, traceAffineScore_snoc_del sub o e hwD.2.2 y, hdD, hsD]
        simp only [↓reduceIte, Int.ofNat_eq_natCast, ho0] at hcmp ⊢; omega
      · have hdHf : endsWithOp .del trH = false := Bool.eq_false_iff.mpr hdH
        refine ⟨⟨qhH, thH, trH ++ [.del]⟩, mkDel hwH, ?_⟩
        unfold suffixScore at hsH ⊢; dsimp only at hsH ⊢
        rw [List.drop_append_of_le_length hwH.2.1, traceAffineScore_snoc_del sub o e hwH.2.2 y, hdHf, hsH]
        rfl
    · have hTargetEq : ScoreVal.max (left.h.subNat (o + e)) (left.del.subNat e) =
          .val (vd - Int.ofNat e) := by
        rw [hvh, hvd]; simp only [ScoreVal.subNat, ScoreVal.max, hcmp, ↓reduceIte]
      simp only [hcmp, ↓reduceIte, IsOptScoreVal]
      refine ⟨?_, fun w' hw' => hmaxBound w' hw' _ hTargetEq⟩
      refine ⟨⟨qhD, thD, trD ++ [.del]⟩, mkDel hwD, ?_⟩
      unfold suffixScore at hsD ⊢; dsimp only at hsD ⊢
      rw [List.drop_append_of_le_length hwD.2.1, traceAffineScore_snoc_del sub o e hwD.2.2 y, hdD, hsD]
      simp only [↓reduceIte]

private theorem sw_diag_step_opt (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsP tsP : List UInt8) (x y : UInt8) (diag : GotohCell)
    (hDiag : SWCellSpec sub o e qsP tsP diag) :
    IsOptScoreVal (fun w => ValidSuffix (qsP ++ [x]) (tsP ++ [y]) w ∧ endsWithDiag w.tr)
      (suffixScore sub o e (qsP ++ [x]) (tsP ++ [y]))
      (diag.h.addInt (sub x y)) := by
  rcases hDiag.hOpt.nonempty_val (validSuffix_empty_exists qsP tsP) with ⟨vh, hvh⟩
  have hH := hDiag.hOpt; rw [hvh] at hH ⊢
  rcases hH with ⟨⟨⟨qh, th, trh⟩, hwH, hsH⟩, hmaxH⟩
  rcases hwH with ⟨hqh, hth, hvh_tr⟩
  dsimp only at hqh hth hvh_tr
  simp only [ScoreVal.addInt, IsOptScoreVal]
  refine ⟨?_, ?_⟩
  · by_cases hxy : x = y
    · have hv' := hvh_tr.append (.eq hxy .nil)
      simp only [← List.drop_append_of_le_length hqh, ← List.drop_append_of_le_length hth] at hv'
      refine ⟨⟨qh, th, trh ++ [.eq]⟩,
              ⟨⟨by dsimp only; simp; omega, by dsimp only; simp; omega, hv'⟩,
               Or.inl (by simp [endsWithOp_snoc])⟩, ?_⟩
      unfold suffixScore at hsH ⊢; dsimp only at hsH ⊢
      rw [List.drop_append_of_le_length hqh, List.drop_append_of_le_length hth,
          traceAffineScore_snoc_diag sub o e hvh_tr x y .eq (Or.inl rfl), hsH]
    · have hv' := hvh_tr.append (.diff hxy .nil)
      simp only [← List.drop_append_of_le_length hqh, ← List.drop_append_of_le_length hth] at hv'
      refine ⟨⟨qh, th, trh ++ [.diff]⟩,
              ⟨⟨by dsimp only; simp; omega, by dsimp only; simp; omega, hv'⟩,
               Or.inr (by simp [endsWithOp_snoc])⟩, ?_⟩
      unfold suffixScore at hsH ⊢; dsimp only at hsH ⊢
      rw [List.drop_append_of_le_length hqh, List.drop_append_of_le_length hth,
          traceAffineScore_snoc_diag sub o e hvh_tr x y .diff (Or.inr rfl), hsH]
  · rintro ⟨qs0, ts0, tr'⟩ ⟨⟨hq0, ht0, hv'⟩, hdiag'⟩
    dsimp only at hq0 ht0 hv' hdiag'
    rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨qSub, tSub, tr0, x0, y0, hqEq, htEq, rfl, _, hv0⟩ |
        ⟨qSub, tSub, tr0, x0, y0, hqEq, htEq, rfl, _, hv0⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
    · simp [endsWithDiag, endsWithOp] at hdiag'
    · rcases drop_snoc_of_nonempty hq0 (by rw [hqEq]; simp) with ⟨hq_le, hdq⟩
      rcases drop_snoc_of_nonempty ht0 (by rw [htEq]; simp) with ⟨ht_le, hdt⟩
      rw [hdq] at hqEq; rw [hdt] at htEq
      rcases snoc_inj hqEq with ⟨rfl, rfl⟩
      rcases snoc_inj htEq with ⟨rfl, rfl⟩
      unfold suffixScore; dsimp only
      rw [hdq, hdt, traceAffineScore_snoc_diag sub o e hv0 x y .eq (Or.inl rfl)]
      have hle := hmaxH ⟨qs0, ts0, tr0⟩ ⟨hq_le, ht_le, hv0⟩
      unfold suffixScore at hle; dsimp only at hle; omega
    · rcases drop_snoc_of_nonempty hq0 (by rw [hqEq]; simp) with ⟨hq_le, hdq⟩
      rcases drop_snoc_of_nonempty ht0 (by rw [htEq]; simp) with ⟨ht_le, hdt⟩
      rw [hdq] at hqEq; rw [hdt] at htEq
      rcases snoc_inj hqEq with ⟨rfl, rfl⟩
      rcases snoc_inj htEq with ⟨rfl, rfl⟩
      unfold suffixScore; dsimp only
      rw [hdq, hdt, traceAffineScore_snoc_diag sub o e hv0 x y .diff (Or.inr rfl)]
      have hle := hmaxH ⟨qs0, ts0, tr0⟩ ⟨hq_le, ht_le, hv0⟩
      unfold suffixScore at hle; dsimp only at hle; omega
    · simp [endsWithDiag, endsWithOp_snoc] at hdiag'
    · simp [endsWithDiag, endsWithOp_snoc] at hdiag'

private theorem sw_zero_step_opt (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsP tsP : List UInt8) :
    IsOptScoreVal (fun w => ValidSuffix qsP tsP w ∧ w.tr = [])
      (suffixScore sub o e qsP tsP) (.val 0) := by
  refine ⟨⟨⟨qsP.length, tsP.length, []⟩, ⟨validSuffix_empty_exists qsP tsP, rfl⟩,
          by simp [suffixScore, traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]⟩, ?_⟩
  rintro ⟨qs0, ts0, tr⟩ ⟨_, rfl⟩
  simp [suffixScore, traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]

theorem swStepRow_optimal (sub : UInt8 → UInt8 → Int) (o e : Nat)
    {qsPrefix ts : List UInt8} {prevRow : List GotohCell}
    (qByte : UInt8) (hprev : SWRowOptimal sub o e qsPrefix ts prevRow) :
    SWRowOptimal sub o e (qsPrefix ++ [qByte]) ts (swStepRow sub o e qByte ts prevRow) := by
  rcases hprev with ⟨hlen, hopt⟩
  have hcur_len := swStepRow_length sub o e qByte ts prevRow hlen
  refine ⟨hcur_len, ?_⟩
  intro j hj
  induction j with
  | zero =>
    rw [swStepRow_getElem_zero sub o e qByte ts prevRow hlen]
    simp only [List.take_zero]
    have h0 := hopt 0 (Nat.zero_le _)
    simp only [List.take_zero] at h0
    have hZ := sw_zero_step_opt sub o e (qsPrefix ++ [qByte]) []
    have hI := sw_ins_step_opt sub o e qsPrefix [] qByte (prevRow[0]'(by omega)) h0
    refine ⟨?_, hI, ?_⟩
    · refine IsOptScoreVal.congr ?_ (hZ.union hI)
      rintro ⟨qs0, ts0, tr'⟩
      constructor
      · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
      · intro hw
        rcases hw with ⟨hq0, ht0, hv'⟩
        rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, htEq, _, _, _⟩ |
            ⟨_, _, _, _, _, _, htEq, _, _, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, htEq, _, _⟩
        · exact Or.inl ⟨⟨hq0, ht0, hv'⟩, rfl⟩
        · simp at htEq
        · simp at htEq
        · exact Or.inr ⟨⟨hq0, ht0, hv'⟩, by simp [endsWithOp_snoc]⟩
        · simp at htEq
    · rintro ⟨qs0, ts0, tr'⟩ ⟨⟨_, _, hv'⟩, hdel⟩
      rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, htEq, _, _, _⟩ |
          ⟨_, _, _, _, _, _, htEq, _, _, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, htEq, _, _⟩
      · simp [endsWithOp] at hdel
      · simp at htEq
      · simp at htEq
      · simp [endsWithOp_snoc] at hdel
      · simp at htEq
  | succ k ih =>
    have hk_lt : k < ts.length := by omega
    rw [swStepRow_getElem_succ sub o e qByte ts prevRow hlen k hk_lt]
    rw [take_succ_snoc ts k hk_lt]
    have hDiag := hopt k (by omega)
    have hUp   := hopt (k + 1) hj
    rw [take_succ_snoc ts k hk_lt] at hUp
    have hLeft := ih (by omega)
    have hZ := sw_zero_step_opt sub o e (qsPrefix ++ [qByte]) (ts.take k ++ [ts[k]'hk_lt])
    have hM := sw_diag_step_opt sub o e qsPrefix (ts.take k) qByte (ts[k]'hk_lt) _ hDiag
    have hI := sw_ins_step_opt  sub o e qsPrefix (ts.take k ++ [ts[k]'hk_lt]) qByte _ hUp
    have hD := sw_del_step_opt  sub o e (qsPrefix ++ [qByte]) (ts.take k) (ts[k]'hk_lt) _ hLeft
    refine ⟨?_, hI, hD⟩
    refine IsOptScoreVal.congr ?_ (hZ.union (hM.union (hI.union hD)))
    rintro ⟨qs0, ts0, tr'⟩
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases hw with ⟨hq0, ht0, hv'⟩
      rcases snoc_cases hv' with ⟨_, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl, _, _⟩ |
          ⟨_, _, _, _, _, _, _, rfl, _, _⟩ | ⟨_, _, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
      · exact Or.inl ⟨⟨hq0, ht0, hv'⟩, rfl⟩
      · exact Or.inr (Or.inl ⟨⟨hq0, ht0, hv'⟩, Or.inl (by simp [endsWithOp_snoc])⟩)
      · exact Or.inr (Or.inl ⟨⟨hq0, ht0, hv'⟩, Or.inr (by simp [endsWithOp_snoc])⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨⟨hq0, ht0, hv'⟩, by simp [endsWithOp_snoc]⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨hq0, ht0, hv'⟩, by simp [endsWithOp_snoc]⟩))

/-! ### Prefix-Maximum Aggregation Across All Rows and Columns -/

private theorem foldl_max_ge_acc (cs : List GotohCell) (acc : Int) :
    acc ≤ cs.foldl (fun b c => max b (c.h.getValD 0)) acc := by
  induction cs generalizing acc with
  | nil => exact Int.le_refl _
  | cons c rest ih =>
    simp only [List.foldl_cons]
    have h1 : acc ≤ max acc (c.h.getValD 0) := by omega
    have h2 := ih (max acc (c.h.getValD 0))
    omega

private theorem foldl_max_ge_elem (cs : List GotohCell) (acc : Int) (j : Nat) (hj : j < cs.length) :
    (cs[j]'hj).h.getValD 0 ≤ cs.foldl (fun b c => max b (c.h.getValD 0)) acc := by
  induction cs generalizing acc j with
  | nil => simp at hj
  | cons c rest ih =>
    simp only [List.foldl_cons]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h1 : c.h.getValD 0 ≤ max acc (c.h.getValD 0) := by omega
      have h2 := foldl_max_ge_acc rest (max acc (c.h.getValD 0))
      omega
    | succ j' =>
      exact ih (max acc (c.h.getValD 0)) j' (by simp at hj; omega)

private theorem foldl_max_attained (cs : List GotohCell) (acc : Int) :
    let res := cs.foldl (fun b c => max b (c.h.getValD 0)) acc
    res = acc ∨ ∃ j : Nat, ∃ hj : j < cs.length, res = (cs[j]'hj).h.getValD 0 := by
  induction cs generalizing acc with
  | nil => exact Or.inl rfl
  | cons c rest ih =>
    rcases ih (max acc (c.h.getValD 0)) with heq | ⟨j', hj', heq⟩
    · by_cases hcmp : acc ≤ c.h.getValD 0
      · right
        refine ⟨0, by simp, ?_⟩
        have hm : max acc (c.h.getValD 0) = c.h.getValD 0 := by omega
        simpa [hm] using heq
      · left
        have hm : max acc (c.h.getValD 0) = acc := by omega
        simpa [hm] using heq
    · exact Or.inr ⟨j' + 1, by simp; omega, heq⟩

private theorem subslice_eq_take_drop {α : Type} (xs : List α) (start stop : Nat) :
    subslice xs start stop = (xs.take stop).drop start := by
  unfold subslice
  rw [List.drop_take]

private theorem subslice_append_left {α : Type} (xs ys : List α) (start stop : Nat)
    (hstop : stop ≤ xs.length) :
    subslice (xs ++ ys) start stop = subslice xs start stop := by
  rw [subslice_eq_take_drop, subslice_eq_take_drop, List.take_append_of_le_length hstop]

private theorem subslice_full_right {α : Type} (xs : List α) (start : Nat) :
    subslice xs start xs.length = xs.drop start := by
  rw [subslice_eq_take_drop, List.take_length]

/-- Prefix optimality invariant across rows `0 .. qsPrefix.length`. -/
def IsOptPrefixLocal (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsPrefix ts : List UInt8) (best : Int) : Prop :=
  (∃ (qStart qEnd tStart tEnd : Nat) (coreTr : Trace),
    qStart ≤ qEnd ∧ qEnd ≤ qsPrefix.length ∧
    tStart ≤ tEnd ∧ tEnd ≤ ts.length ∧
    ValidGlobalTrace (subslice qsPrefix qStart qEnd) (subslice ts tStart tEnd) coreTr ∧
    traceAffineScore sub o e (subslice qsPrefix qStart qEnd) (subslice ts tStart tEnd) coreTr = best) ∧
  (∀ (qStart qEnd tStart tEnd : Nat) (coreTr : Trace),
    qStart ≤ qEnd → qEnd ≤ qsPrefix.length →
    tStart ≤ tEnd → tEnd ≤ ts.length →
    ValidGlobalTrace (subslice qsPrefix qStart qEnd) (subslice ts tStart tEnd) coreTr →
    traceAffineScore sub o e (subslice qsPrefix qStart qEnd) (subslice ts tStart tEnd) coreTr ≤ best)

private theorem rowMaxH_spec (sub : UInt8 → UInt8 → Int) (o e : Nat)
    {qsP ts : List UInt8} {row : List GotohCell}
    (hrow : SWRowOptimal sub o e qsP ts row) :
    (∃ (qStart tStart tEnd : Nat) (coreTr : Trace),
      qStart ≤ qsP.length ∧ tStart ≤ tEnd ∧ tEnd ≤ ts.length ∧
      ValidGlobalTrace (qsP.drop qStart) (subslice ts tStart tEnd) coreTr ∧
      traceAffineScore sub o e (qsP.drop qStart) (subslice ts tStart tEnd) coreTr = rowMaxH row) ∧
    (∀ (qStart tStart tEnd : Nat) (coreTr : Trace),
      qStart ≤ qsP.length → tStart ≤ tEnd → tEnd ≤ ts.length →
      ValidGlobalTrace (qsP.drop qStart) (subslice ts tStart tEnd) coreTr →
      traceAffineScore sub o e (qsP.drop qStart) (subslice ts tStart tEnd) coreTr ≤ rowMaxH row) := by
  refine ⟨?_, ?_⟩
  · unfold rowMaxH
    rcases foldl_max_attained row 0 with h0 | ⟨j, hj, heq⟩
    · refine ⟨qsP.length, 0, 0, [], Nat.le_refl _, Nat.le_refl _, Nat.zero_le _, ?_, ?_⟩
      · simpa using ValidGlobalTrace.nil
      · rw [h0]; simp [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]
    · have hj_le : j ≤ ts.length := by have := hrow.hlen; omega
      have hcell := (hrow.hopt j hj_le).hOpt
      rcases hcell.nonempty_val (validSuffix_empty_exists qsP (ts.take j)) with ⟨vj, hvj⟩
      rw [hvj] at hcell heq
      rcases hcell with ⟨⟨⟨qs0, ts0, tr0⟩, ⟨hq0, ht0, hv0⟩, hs0⟩, _⟩
      dsimp only at hq0 ht0 hv0
      unfold suffixScore at hs0; dsimp only at hs0
      have ht0_le : ts0 ≤ j := by
        have htl : (ts.take j).length = j := List.length_take_of_le hj_le
        omega
      rw [← subslice_eq_take_drop] at hv0 hs0
      refine ⟨qs0, ts0, j, tr0, hq0, ht0_le, hj_le, hv0, ?_⟩
      have hvj_d : (ScoreVal.val vj).getValD 0 = vj := rfl
      rw [hvj_d] at heq
      rw [heq, hs0]
  · intro qStart tStart tEnd coreTr hq ht1 ht2 hvCore
    have hcell := (hrow.hopt tEnd ht2).hOpt
    rcases hcell.nonempty_val (validSuffix_empty_exists qsP (ts.take tEnd)) with ⟨vj, hvj⟩
    rw [hvj] at hcell
    have htl : (ts.take tEnd).length = tEnd := List.length_take_of_le ht2
    have hvCore' : ValidGlobalTrace (qsP.drop qStart) ((ts.take tEnd).drop tStart) coreTr := by
      rw [← subslice_eq_take_drop]; exact hvCore
    have hle_vj := hcell.2 ⟨qStart, tStart, coreTr⟩ ⟨hq, by dsimp only; omega, hvCore'⟩
    unfold suffixScore at hle_vj; dsimp only at hle_vj
    rw [← subslice_eq_take_drop] at hle_vj
    have hle_row := foldl_max_ge_elem row 0 tEnd (by have := hrow.hlen; omega)
    have hvj_d : (ScoreVal.val vj).getValD 0 = vj := rfl
    rw [hvj, hvj_d] at hle_row
    unfold rowMaxH
    omega

private theorem swFoldRows_loop_invariant (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qsRem qsPrefix ts : List UInt8) (row : List GotohCell) (best : Int)
    (hrow : SWRowOptimal sub o e qsPrefix ts row)
    (hbest : IsOptPrefixLocal sub o e qsPrefix ts best) :
    let res := qsRem.foldl
      (fun acc qByte =>
        let nextRow := swStepRow sub o e qByte ts acc.1
        (nextRow, max acc.2 (rowMaxH nextRow)))
      (row, best)
    SWRowOptimal sub o e (qsPrefix ++ qsRem) ts res.1 ∧
      IsOptPrefixLocal sub o e (qsPrefix ++ qsRem) ts res.2 := by
  induction qsRem generalizing qsPrefix row best with
  | nil => simpa using ⟨hrow, hbest⟩
  | cons qByte rest ih =>
    let nextRow := swStepRow sub o e qByte ts row
    have hnext : SWRowOptimal sub o e (qsPrefix ++ [qByte]) ts nextRow :=
      swStepRow_optimal sub o e qByte hrow
    have hnextBest : IsOptPrefixLocal sub o e (qsPrefix ++ [qByte]) ts
        (max best (rowMaxH nextRow)) := by
      rcases hbest with ⟨⟨qs1, qe1, ts1, te1, tr1, hq1a, hq1b, ht1a, ht1b, hv1, hs1⟩, hmax1⟩
      rcases rowMaxH_spec sub o e hnext with ⟨⟨qs2, ts2, te2, tr2, hq2, ht2a, ht2b, hv2, hs2⟩, hmax2⟩
      refine ⟨?_, ?_⟩
      · by_cases hcmp : best ≥ rowMaxH nextRow
        · have hm : max best (rowMaxH nextRow) = best := by omega
          rw [hm]
          rw [← subslice_append_left qsPrefix [qByte] qs1 qe1 hq1b] at hv1 hs1
          exact ⟨qs1, qe1, ts1, te1, tr1, hq1a, by simp; omega, ht1a, ht1b, hv1, hs1⟩
        · have hm : max best (rowMaxH nextRow) = rowMaxH nextRow := by omega
          rw [hm]
          rw [← subslice_full_right (qsPrefix ++ [qByte]) qs2] at hv2 hs2
          exact ⟨qs2, (qsPrefix ++ [qByte]).length, ts2, te2, tr2, hq2, Nat.le_refl _, ht2a, ht2b, hv2, hs2⟩
      · intro qStart qEnd tStart tEnd coreTr hq1 hq2 ht1 ht2 hvCore
        by_cases hqe_end : qEnd ≤ qsPrefix.length
        · rw [subslice_append_left qsPrefix [qByte] qStart qEnd hqe_end] at hvCore ⊢
          have hle := hmax1 qStart qEnd tStart tEnd coreTr hq1 hqe_end ht1 ht2 hvCore
          omega
        · have hqe_eq : qEnd = (qsPrefix ++ [qByte]).length := by simp at hq2 ⊢; omega
          subst hqe_eq
          rw [subslice_full_right] at hvCore ⊢
          have hle := hmax2 qStart tStart tEnd coreTr hq1 ht1 ht2 hvCore
          omega
    have hrec := ih (qsPrefix ++ [qByte]) nextRow (max best (rowMaxH nextRow)) hnext hnextBest
    simpa [List.append_assoc] using hrec

/-- **First Refinement Theorem (Local `SW`)**:
    `refGotohLocalScore` satisfies `IsOptimalAffineLocal` for all sequences and parameters. -/
theorem refGotohLocalScore_isOptimal (sub : UInt8 → UInt8 → Int) (o e : Nat)
    (qs ts : List UInt8) :
    IsOptimalAffineLocal sub o e qs ts (refGotohLocalScore sub o e qs ts) := by
  unfold refGotohLocalScore swFoldRows
  have hrow0 := swInitRow_optimal sub o e ts
  have hbest0 : IsOptPrefixLocal sub o e [] ts (rowMaxH (swInitRow o e ts.length)) := by
    rcases rowMaxH_spec sub o e hrow0 with ⟨⟨qs0, ts0, te0, tr0, hq0, ht0a, ht0b, hv0, hs0⟩, hmax0⟩
    refine ⟨?_, ?_⟩
    · have hq0z : qs0 = 0 := by simp at hq0; exact hq0
      subst hq0z
      exact ⟨0, 0, ts0, te0, tr0, Nat.le_refl 0, Nat.le_refl 0, ht0a, ht0b, hv0, hs0⟩
    · intro qStart qEnd tStart tEnd coreTr hq1 hq2 ht1 ht2 hvCore
      have hqz : qStart = 0 ∧ qEnd = 0 := by simp at hq2; omega
      rcases hqz with ⟨rfl, rfl⟩
      exact hmax0 0 tStart tEnd coreTr (Nat.le_refl 0) ht1 ht2 hvCore
  have hinv := swFoldRows_loop_invariant sub o e qs [] ts
    (swInitRow o e ts.length) (rowMaxH (swInitRow o e ts.length)) hrow0 hbest0
  simp only [List.nil_append] at hinv
  rcases hinv.2 with ⟨⟨qStart, qEnd, tStart, tEnd, coreTr, hq1, hq2, ht1, ht2, hvCore, hsCore⟩, hmaxCore⟩
  refine ⟨?_, ?_⟩
  · refine ⟨qStart, qEnd, tStart, tEnd, wrapSoftClips qs.length qStart qEnd coreTr,
            ⟨hq1, hq2, ht1, ht2, ⟨coreTr, hvCore, rfl⟩⟩, ?_⟩
    unfold localTraceScore
    rw [traceAffineScore_wrapSoftClips sub o e qs ts qStart qEnd tStart tEnd hq1 hq2 coreTr hvCore]
    exact hsCore
  · intro qStart' qEnd' tStart' tEnd' fullTr' hvLocal
    rcases hvLocal with ⟨hq1', hq2', ht1', ht2', ⟨coreTr', hvCore', rfl⟩⟩
    unfold localTraceScore
    rw [traceAffineScore_wrapSoftClips sub o e qs ts qStart' qEnd' tStart' tEnd' hq1' hq2' coreTr' hvCore']
    exact hmaxCore qStart' qEnd' tStart' tEnd' coreTr' hq1' hq2' ht1' ht2' hvCore'

end LeanAlign.RefDP
