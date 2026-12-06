import Lean
import Lean.Compiler.ImplementedByAttr
import Lean.Compiler.ExternAttr
import LeanAlign

open Lean

/-- Foundational kernel axioms permitted in Layers 0-2 (`Kernel`, `Spec`, `RefDP`). -/
private def pureKernelAxioms : List Name := [
  ``propext,
  ``Classical.choice,
  ``Quot.sound
]

/-- Explicit Gate 1 whitelist of `@[extern]` slice micro-kernels (`count = 12 <= 14`). -/
private def whitelistedExterns : List Name := [
  ``LeanAlign.Primitives.Simd.lcpSkip,
  ``LeanAlign.Primitives.Simd.hammingSlice,
  ``LeanAlign.Primitives.Simd.myersScore,
  ``LeanAlign.Primitives.Simd.myersEndScores,
  ``LeanAlign.Primitives.Simd.myersTraceWords,
  ``LeanAlign.Primitives.Simd.gotohSWNarrowScore,
  ``LeanAlign.Primitives.Simd.gotohNWScoreFast,
  ``LeanAlign.Primitives.Simd.lcsSkip,
  ``LeanAlign.Primitives.Simd.myersBandedScore,
  ``LeanAlign.Primitives.Simd.myersHirschbergSplit,
  ``LeanAlign.Primitives.Simd.wfaScoreSlice,
  ``LeanAlign.Primitives.Simd.wfaBiSplitSlice
]

private def isPureSpecLayer (n : Name) : Bool :=
  (`LeanAlign.Kernel).isPrefixOf n ||
  (`LeanAlign.Spec).isPrefixOf n ||
  (`LeanAlign.RefDP).isPrefixOf n

/-- Verify whether an axiom is a `bv_decide` certificate generated strictly inside `LeanAlign.Primitives.*`. -/
private def isPrimitivesBvDecideAxiom (ax : Name) : Bool :=
  let s := ax.toString
  let inPrimitives :=
    (`LeanAlign.Primitives).isPrefixOf ax ||
    (`_private.LeanAlign.Primitives).isPrefixOf ax
  let isBvDecide := (s.splitOn "._native.bv_decide.ax_").length == 2
  inPrimitives && isBvDecide

/-- Check whether `(declName, implName)` is Lean 4.37's compiler-synthesized enum `ctorIdx._impl`. -/
private def isAutoEnumCtorIdx (declName implName : Name) : Bool :=
  match declName with
  | .str _ "ctorIdx" => implName == Name.mkStr declName "_impl"
  | _                => false

def auditLeanAlignAxioms : CoreM Unit := do
  let env ← getEnv
  let mut checkedCount := 0
  let mut theoremCount := 0
  let mut bvAxiomSet : List Name := []
  let mut foundExterns : List Name := []
  let mut violations : List String := []

  if whitelistedExterns.length > 14 then
    violations := s!"Extern whitelist exceeds 14 primitives ({whitelistedExterns.length})" :: violations

  for (declName, cinfo) in env.constants.toList do
    if declName.getRoot == `LeanAlign && !declName.isInternalDetail then
      -- 1. Zero `unsafe` declarations
      if cinfo.isUnsafe then
        violations := s!"Unsafe declaration in LeanAlign: {declName}" :: violations

      -- 2. Zero user `@[implemented_by]` declarations
      if let some implName := Compiler.getImplementedBy? env declName then
        if !isAutoEnumCtorIdx declName implName then
          violations := s!"Forbidden @[implemented_by {implName}] on {declName}" :: violations

      -- 3. Strict `@[extern]` whitelist (`LeanAlign.Primitives.Simd.*` only, <= 14 total)
      if isExtern env declName then
        foundExterns := declName :: foundExterns
        if !whitelistedExterns.contains declName then
          violations := s!"Non-whitelisted @[extern] declaration: {declName}" :: violations

      if cinfo matches ConstantInfo.thmInfo _ then
        theoremCount := theoremCount + 1

      -- 4. Axiom audit:
      --    * Layers 0-2 (`Kernel`, `Spec`, `RefDP`): pure kernel axioms ONLY (`propext`, `Classical.choice`, `Quot.sound`).
      --    * Layers 3-4 & `Primitives`: pure kernel axioms + `bv_decide` certificates strictly from `LeanAlign.Primitives.*`.
      --    * Zero `sorryAx`, zero `Lean.trustCompiler`, zero `native_decide`, zero `bv_decide` outside `Primitives`.
      let axioms ← collectAxioms declName
      for ax in axioms do
        if isPureSpecLayer declName then
          if !pureKernelAxioms.contains ax then
            violations := s!"Disallowed axiom '{ax}' in pure spec/ref layer '{declName}'" :: violations
        else
          if pureKernelAxioms.contains ax then
            pure ()
          else if isPrimitivesBvDecideAxiom ax then
            if !bvAxiomSet.contains ax then
              bvAxiomSet := ax :: bvAxiomSet
          else
            violations := s!"Disallowed axiom '{ax}' used by '{declName}'" :: violations

      checkedCount := checkedCount + 1

  -- Verify every whitelisted extern actually exists in the compiled environment
  for extName in whitelistedExterns do
    if !foundExterns.contains extName then
      violations := s!"Expected whitelisted @[extern] '{extName}' not found in environment" :: violations

  if foundExterns.length > 14 then
    violations := s!"Total @[extern] count ({foundExterns.length}) exceeds limit of 14" :: violations

  if !violations.isEmpty then
    for v in violations do
      logError s!"AXIOM AUDIT FAILURE: {v}"
    throwError "Axiom audit failed."

  IO.println s!"Axiom audit passed: verified {checkedCount} declarations ({theoremCount} theorems), {foundExterns.length}/14 whitelisted @[extern] primitives, {bvAxiomSet.length} BitVecSimd bv_decide lemmas, zero sorryAx, zero trustCompiler, zero unsafe, zero user @[implemented_by], and Layers 0-2 strictly pure kernel axioms."

#eval auditLeanAlignAxioms
