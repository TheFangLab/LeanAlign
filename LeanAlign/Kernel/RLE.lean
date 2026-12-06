import LeanAlign.Kernel.Basic

namespace LeanAlign.Kernel

/-!
# Layer 0: Verified Run-Length Encoding (RLE) & Classic SAM `'M'` Projection

Provides verified run-length compression from `Trace` (`List EditOp`) to `List (CigarRun EditOp)`,
proving exact lossless decompression (`runsToTrace (traceToRuns tr) = tr`) and length-preserving
projection into Classic SAM `'M'` CIGAR format.
-/

/-- Run-length encoded CIGAR segment `(len, op)`. -/
structure CigarRun (α : Type) where
  len : Nat
  op  : α
  deriving DecidableEq, Repr, Inhabited

/-- Push a run onto a canonical RLE list, dropping zero-length runs and merging equal neighbors. -/
def pushRun {α : Type} [DecidableEq α] (r : CigarRun α) (acc : List (CigarRun α)) : List (CigarRun α) :=
  if r.len == 0 then
    acc
  else
    match acc with
    | [] => [r]
    | h :: tail =>
      if r.op == h.op then
        { len := r.len + h.len, op := h.op } :: tail
      else
        r :: h :: tail

/-- Canonicalize an arbitrary list of CIGAR runs. -/
def compressRuns {α : Type} [DecidableEq α] : List (CigarRun α) → List (CigarRun α)
  | [] => []
  | r :: rs => pushRun r (compressRuns rs)

/-- Compress an atomic `Trace` directly into canonical RLE runs. -/
def traceToRuns (tr : Trace) : List (CigarRun EditOp) :=
  tr.foldr (fun op acc => pushRun { len := 1, op := op } acc) []

/-- Expand RLE runs back into an atomic `Trace`. -/
def runsToTrace : List (CigarRun EditOp) → Trace
  | [] => []
  | r :: rs => List.replicate r.len r.op ++ runsToTrace rs

/-- Fold Extended CIGAR runs (`'='/'X'/'I'/'D'/'S'`) into canonical Classic SAM `'M'` runs. -/
def runsToClassic (runs : List (CigarRun EditOp)) : List (CigarRun ClassicOp) :=
  compressRuns (runs.map (fun r => { len := r.len, op := r.op.toClassic }))

/-- Total query bytes consumed by Extended CIGAR runs. -/
def extRunsQueryLen : List (CigarRun EditOp) → Nat
  | [] => 0
  | r :: rest => r.len * r.op.queryStep + extRunsQueryLen rest

/-- Total target bytes consumed by Extended CIGAR runs. -/
def extRunsTargetLen : List (CigarRun EditOp) → Nat
  | [] => 0
  | r :: rest => r.len * r.op.targetStep + extRunsTargetLen rest

/-- Total edit cost encoded by Extended CIGAR runs. -/
def extRunsEditCost : List (CigarRun EditOp) → Nat
  | [] => 0
  | r :: rest => r.len * r.op.editCost + extRunsEditCost rest

/-- Total query bytes consumed by Classic CIGAR runs. -/
def classicRunsQueryLen : List (CigarRun ClassicOp) → Nat
  | [] => 0
  | r :: rest => r.len * r.op.queryStep + classicRunsQueryLen rest

/-- Total target bytes consumed by Classic CIGAR runs. -/
def classicRunsTargetLen : List (CigarRun ClassicOp) → Nat
  | [] => 0
  | r :: rest => r.len * r.op.targetStep + classicRunsTargetLen rest

/-- Render Extended CIGAR runs to SAM string (e.g. `"4=1X2I"`). -/
def formatExtRuns (runs : List (CigarRun EditOp)) : String :=
  String.join (runs.map (fun r => s!"{r.len}{r.op.toChar}"))

/-- Render Classic CIGAR runs to SAM string (e.g. `"5M2I"`). -/
def formatClassicRuns (runs : List (CigarRun ClassicOp)) : String :=
  String.join (runs.map (fun r => s!"{r.len}{r.op.toChar}"))

/-- Render an atomic `Trace` as either Extended (`classic := false`) or Classic `'M'` (`classic := true`) SAM CIGAR. -/
def traceToCigar (tr : Trace) (classic : Bool := false) : String :=
  let extRuns := traceToRuns tr
  if classic then
    formatClassicRuns (runsToClassic extRuns)
  else
    formatExtRuns extRuns

private def parseExtChars : List Char → Nat → Bool → List (CigarRun EditOp) → Option (List (CigarRun EditOp))
  | [], _, false, acc => some acc.reverse
  | [], _, true, _ => none
  | c :: cs, cur, hasDigits, acc =>
    if '0' ≤ c && c ≤ '9' then
      let digit := c.toNat - '0'.toNat
      parseExtChars cs (cur * 10 + digit) true acc
    else if hasDigits && cur > 0 then
      match EditOp.ofChar? c with
      | some op => parseExtChars cs 0 false ({ len := cur, op := op } :: acc)
      | none => none
    else
      none

/-- Parse an Extended CIGAR string into runs, returning `none` if malformed. -/
def parseExtCigar (s : String) : Option (List (CigarRun EditOp)) :=
  parseExtChars s.toList 0 false []

/-- Convert a valid Extended CIGAR string into a canonical Classic `'M'` CIGAR string. -/
def cigarStringToClassic (s : String) : Option String :=
  (parseExtCigar s).map (fun runs => formatClassicRuns (runsToClassic runs))

/-! ## RLE & Classic `'M'` Projection Proofs -/

theorem runsToTrace_pushRun (r : CigarRun EditOp) (acc : List (CigarRun EditOp)) :
    runsToTrace (pushRun r acc) = List.replicate r.len r.op ++ runsToTrace acc := by
  unfold pushRun
  by_cases h0 : r.len == 0
  · have hz : r.len = 0 := beq_iff_eq.mp h0
    simp [hz]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    cases acc with
    | nil => simp [runsToTrace]
    | cons h tail =>
      by_cases hop : r.op == h.op
      · have heq : r.op = h.op := beq_iff_eq.mp hop
        simp [runsToTrace, heq, ← List.append_assoc]
      · simp [hop, runsToTrace]

theorem runsToTrace_compressRuns (runs : List (CigarRun EditOp)) :
    runsToTrace (compressRuns runs) = runsToTrace runs := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    simp [compressRuns, runsToTrace_pushRun, ih, runsToTrace]

/-- Lossless round-trip theorem: expanding `traceToRuns tr` recovers the exact original `Trace`. -/
@[simp]
theorem runsToTrace_traceToRuns (tr : Trace) :
    runsToTrace (traceToRuns tr) = tr := by
  unfold traceToRuns
  induction tr with
  | nil => rfl
  | cons op rest ih =>
    simp [runsToTrace_pushRun, ih]

theorem pushRun_extQueryLen (r : CigarRun EditOp) (acc : List (CigarRun EditOp)) :
    extRunsQueryLen (pushRun r acc) = r.len * r.op.queryStep + extRunsQueryLen acc := by
  unfold pushRun
  by_cases h0 : r.len == 0
  · have hz : r.len = 0 := beq_iff_eq.mp h0
    simp [hz]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    cases acc with
    | nil => simp [extRunsQueryLen]
    | cons h tail =>
      by_cases hop : r.op == h.op
      · have heq : r.op = h.op := beq_iff_eq.mp hop
        simp [extRunsQueryLen, heq, Nat.right_distrib, Nat.add_assoc]
      · simp [hop, extRunsQueryLen]

theorem pushRun_extTargetLen (r : CigarRun EditOp) (acc : List (CigarRun EditOp)) :
    extRunsTargetLen (pushRun r acc) = r.len * r.op.targetStep + extRunsTargetLen acc := by
  unfold pushRun
  by_cases h0 : r.len == 0
  · have hz : r.len = 0 := beq_iff_eq.mp h0
    simp [hz]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    cases acc with
    | nil => simp [extRunsTargetLen]
    | cons h tail =>
      by_cases hop : r.op == h.op
      · have heq : r.op = h.op := beq_iff_eq.mp hop
        simp [extRunsTargetLen, heq, Nat.right_distrib, Nat.add_assoc]
      · simp [hop, extRunsTargetLen]

theorem pushRun_extEditCost (r : CigarRun EditOp) (acc : List (CigarRun EditOp)) :
    extRunsEditCost (pushRun r acc) = r.len * r.op.editCost + extRunsEditCost acc := by
  unfold pushRun
  by_cases h0 : r.len == 0
  · have hz : r.len = 0 := beq_iff_eq.mp h0
    simp [hz]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    cases acc with
    | nil => simp [extRunsEditCost]
    | cons h tail =>
      by_cases hop : r.op == h.op
      · have heq : r.op = h.op := beq_iff_eq.mp hop
        simp [extRunsEditCost, heq, Nat.right_distrib, Nat.add_assoc]
      · simp [hop, extRunsEditCost]

theorem pushRun_classicQueryLen (r : CigarRun ClassicOp) (acc : List (CigarRun ClassicOp)) :
    classicRunsQueryLen (pushRun r acc) = r.len * r.op.queryStep + classicRunsQueryLen acc := by
  unfold pushRun
  by_cases h0 : r.len == 0
  · have hz : r.len = 0 := beq_iff_eq.mp h0
    simp [hz]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    cases acc with
    | nil => simp [classicRunsQueryLen]
    | cons h tail =>
      by_cases hop : r.op == h.op
      · have heq : r.op = h.op := beq_iff_eq.mp hop
        simp [classicRunsQueryLen, heq, Nat.right_distrib, Nat.add_assoc]
      · simp [hop, classicRunsQueryLen]

theorem pushRun_classicTargetLen (r : CigarRun ClassicOp) (acc : List (CigarRun ClassicOp)) :
    classicRunsTargetLen (pushRun r acc) = r.len * r.op.targetStep + classicRunsTargetLen acc := by
  unfold pushRun
  by_cases h0 : r.len == 0
  · have hz : r.len = 0 := beq_iff_eq.mp h0
    simp [hz]
  · simp only [h0, Bool.false_eq_true, ↓reduceIte]
    cases acc with
    | nil => simp [classicRunsTargetLen]
    | cons h tail =>
      by_cases hop : r.op == h.op
      · have heq : r.op = h.op := beq_iff_eq.mp hop
        simp [classicRunsTargetLen, heq, Nat.right_distrib, Nat.add_assoc]
      · simp [hop, classicRunsTargetLen]

theorem traceToRuns_queryLen (tr : Trace) :
    extRunsQueryLen (traceToRuns tr) = traceQueryLen tr := by
  unfold traceToRuns
  induction tr with
  | nil => rfl
  | cons op rest ih =>
    simp [pushRun_extQueryLen, ih, traceQueryLen]

theorem traceToRuns_targetLen (tr : Trace) :
    extRunsTargetLen (traceToRuns tr) = traceTargetLen tr := by
  unfold traceToRuns
  induction tr with
  | nil => rfl
  | cons op rest ih =>
    simp [pushRun_extTargetLen, ih, traceTargetLen]

theorem traceToRuns_editCost (tr : Trace) :
    extRunsEditCost (traceToRuns tr) = traceEditCost tr := by
  unfold traceToRuns
  induction tr with
  | nil => rfl
  | cons op rest ih =>
    simp [pushRun_extEditCost, ih, traceEditCost]

theorem compressRuns_classicQueryLen (runs : List (CigarRun ClassicOp)) :
    classicRunsQueryLen (compressRuns runs) = classicRunsQueryLen runs := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    simp [compressRuns, pushRun_classicQueryLen, ih, classicRunsQueryLen]

theorem compressRuns_classicTargetLen (runs : List (CigarRun ClassicOp)) :
    classicRunsTargetLen (compressRuns runs) = classicRunsTargetLen runs := by
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    simp [compressRuns, pushRun_classicTargetLen, ih, classicRunsTargetLen]

/-- Folding `'='` and `'X'` into Classic `'M'` preserves total query length. -/
theorem runsToClassic_queryLen (runs : List (CigarRun EditOp)) :
    classicRunsQueryLen (runsToClassic runs) = extRunsQueryLen runs := by
  unfold runsToClassic
  rw [compressRuns_classicQueryLen]
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    simp [classicRunsQueryLen, extRunsQueryLen, ih]

/-- Folding `'='` and `'X'` into Classic `'M'` preserves total target length. -/
theorem runsToClassic_targetLen (runs : List (CigarRun EditOp)) :
    classicRunsTargetLen (runsToClassic runs) = extRunsTargetLen runs := by
  unfold runsToClassic
  rw [compressRuns_classicTargetLen]
  induction runs with
  | nil => rfl
  | cons r rs ih =>
    simp [classicRunsTargetLen, extRunsTargetLen, ih]

end LeanAlign.Kernel
