import LeanAlign.Kernel.Affine

namespace LeanAlign.Kernel

/-!
# Layer 0 Extension: Prefix (`SHW`) & Infix (`HW`) Semi-Global Path Semantics

Formalizes Edlib-compatible semi-global path validity relations:
- `ValidPrefixTrace` (`SHW`): query `qs` aligned end-to-end against a target prefix `ts[0 .. tEnd)`
  (trailing target bases `ts[tEnd .. m)` are unpenalized).
- `ValidInfixTrace` (`HW`): query `qs` aligned end-to-end against a target substring `ts[tStart .. tEnd)`
  (both leading `ts[0 .. tStart)` and trailing `ts[tEnd .. m)` target bases are unpenalized).
-/

/-- Prefix semi-global validity (`SHW`): `qs` aligns globally against `ts.take tEnd` (`tEnd ≤ ts.length`). -/
structure ValidPrefixTrace (qs ts : List UInt8) (tEnd : Nat) (tr : Trace) : Prop where
  htBound : tEnd ≤ ts.length
  hGlobal : ValidGlobalTrace qs (ts.take tEnd) tr

/-- Infix semi-global validity (`HW`): `qs` aligns globally against `subslice ts tStart tEnd`. -/
structure ValidInfixTrace (qs ts : List UInt8) (tStart tEnd : Nat) (tr : Trace) : Prop where
  htOrder : tStart ≤ tEnd
  htBound : tEnd ≤ ts.length
  hGlobal : ValidGlobalTrace qs (subslice ts tStart tEnd) tr

theorem subslice_zero_eq_take {α : Type} (xs : List α) (stop : Nat) :
    subslice xs 0 stop = xs.take stop := by
  simp [subslice]

theorem subslice_eq_take_drop {α : Type} (xs : List α) (start stop : Nat) (_h : start ≤ stop) :
    subslice xs start stop = (xs.take stop).drop start := by
  unfold subslice
  rw [List.drop_take]

namespace ValidPrefixTrace

theorem of_global {qs ts : List UInt8} {tr : Trace} (hv : ValidGlobalTrace qs ts tr) :
    ValidPrefixTrace qs ts ts.length tr :=
  ⟨Nat.le_refl _, by simpa [List.take_length] using hv⟩

theorem empty_query (ts : List UInt8) : ValidPrefixTrace [] ts 0 [] :=
  ⟨Nat.zero_le _, ValidGlobalTrace.nil⟩

theorem queryLen_eq {qs ts : List UInt8} {tEnd : Nat} {tr : Trace}
    (hv : ValidPrefixTrace qs ts tEnd tr) : traceQueryLen tr = qs.length :=
  hv.hGlobal.queryLen_eq

theorem targetLen_eq {qs ts : List UInt8} {tEnd : Nat} {tr : Trace}
    (hv : ValidPrefixTrace qs ts tEnd tr) : traceTargetLen tr = tEnd := by
  rw [hv.hGlobal.targetLen_eq]
  exact List.length_take_of_le hv.htBound

end ValidPrefixTrace

namespace ValidInfixTrace

theorem of_prefix {qs ts : List UInt8} {tEnd : Nat} {tr : Trace}
    (hv : ValidPrefixTrace qs ts tEnd tr) :
    ValidInfixTrace qs ts 0 tEnd tr :=
  ⟨Nat.zero_le _, hv.htBound, by simpa [subslice_zero_eq_take] using hv.hGlobal⟩

theorem of_global {qs ts : List UInt8} {tr : Trace} (hv : ValidGlobalTrace qs ts tr) :
    ValidInfixTrace qs ts 0 ts.length tr :=
  of_prefix (ValidPrefixTrace.of_global hv)

theorem empty_query (ts : List UInt8) : ValidInfixTrace [] ts 0 0 [] :=
  ⟨Nat.le_refl 0, Nat.zero_le _, by simpa [subslice] using ValidGlobalTrace.nil⟩

theorem exact_substring {qs ts : List UInt8} {tStart tEnd : Nat}
    (h1 : tStart ≤ tEnd) (h2 : tEnd ≤ ts.length)
    (hsub : qs = subslice ts tStart tEnd) :
    ValidInfixTrace qs ts tStart tEnd (List.replicate qs.length .eq) := by
  refine ⟨h1, h2, ?_⟩
  rw [← hsub]
  exact ValidGlobalTrace.refl qs

theorem queryLen_eq {qs ts : List UInt8} {tStart tEnd : Nat} {tr : Trace}
    (hv : ValidInfixTrace qs ts tStart tEnd tr) : traceQueryLen tr = qs.length :=
  hv.hGlobal.queryLen_eq

theorem targetLen_eq {qs ts : List UInt8} {tStart tEnd : Nat} {tr : Trace}
    (hv : ValidInfixTrace qs ts tStart tEnd tr) : traceTargetLen tr = tEnd - tStart := by
  rw [hv.hGlobal.targetLen_eq]
  unfold subslice
  exact List.length_take_of_le (by simp; have := hv.htBound; omega)

end ValidInfixTrace

end LeanAlign.Kernel
