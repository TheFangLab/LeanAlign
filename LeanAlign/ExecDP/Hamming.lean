import LeanAlign.Kernel
import LeanAlign.Spec.Hamming
import LeanAlign.Primitives.Simd

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.Primitives.Simd

/-!
# Layer 3: Gap-Free Hamming Execution Kernel (`ExecDP` — Equal-Length Slices)
-/

structure HammingOutput where
  distance    : Nat
  queryStart  : Nat
  queryEnd    : Nat
  targetStart : Nat
  targetEnd   : Nat
  cigar       : String
  deriving DecidableEq, Repr, Inhabited

def hammingLoop (q t : @& ByteArray) (hq : q.size = t.size) :
    (rem : Nat) → rem ≤ q.size → Nat → Nat
  | 0, _, acc => acc
  | k + 1, hk, acc =>
    let idx := q.size - (k + 1)
    have h_lt_q : idx < q.size := by omega
    have h_lt_t : idx < t.size := by omega
    let step := if q[idx]'h_lt_q == t[idx]'h_lt_t then 0 else 1
    hammingLoop q t hq k (by omega) (acc + step)

def hammingDistance (q t : @& ByteArray) : Option Nat :=
  if h : q.size = t.size then
    some (hammingLoop q t h q.size (Nat.le_refl _) 0)
  else
    none

def hammingRunsFromIndex (q t : @& ByteArray) (hq : q.size = t.size) :
    (rem : Nat) → rem ≤ q.size → List (CigarRun EditOp)
  | 0, _ => []
  | k + 1, hk =>
    let idx := q.size - (k + 1)
    have h_lt_q : idx < q.size := by omega
    have h_lt_t : idx < t.size := by omega
    let op := if q[idx]'h_lt_q == t[idx]'h_lt_t then EditOp.eq else EditOp.diff
    pushRun { len := 1, op := op } (hammingRunsFromIndex q t hq k (by omega))

def hammingAlign (q t : @& ByteArray) (classicCigar : Bool := false) : Option HammingOutput :=
  if h : q.size = t.size then
    let dist := hammingLoop q t h q.size (Nat.le_refl _) 0
    let extRuns := hammingRunsFromIndex q t h q.size (Nat.le_refl _)
    let cigarStr :=
      if classicCigar then
        formatClassicRuns (runsToClassic extRuns)
      else
        formatExtRuns extRuns
    some {
      distance    := dist
      queryStart  := 0
      queryEnd    := q.size
      targetStart := 0
      targetEnd   := t.size
      cigar       := cigarStr
    }
  else
    none

theorem hammingRunsFromIndex_queryLen (q t : ByteArray) (hq : q.size = t.size)
    (rem : Nat) (hrem : rem ≤ q.size) :
    extRunsQueryLen (hammingRunsFromIndex q t hq rem hrem) = rem := by
  induction rem with
  | zero => rfl
  | succ k ih =>
    unfold hammingRunsFromIndex
    rw [pushRun_extQueryLen, ih (by omega)]
    by_cases heq : q[q.size - (k + 1)]'(by omega) == t[q.size - (k + 1)]'(by omega) <;>
      simp [heq, EditOp.queryStep] <;> omega

theorem hammingRunsFromIndex_targetLen (q t : ByteArray) (hq : q.size = t.size)
    (rem : Nat) (hrem : rem ≤ q.size) :
    extRunsTargetLen (hammingRunsFromIndex q t hq rem hrem) = rem := by
  induction rem with
  | zero => rfl
  | succ k ih =>
    unfold hammingRunsFromIndex
    rw [pushRun_extTargetLen, ih (by omega)]
    by_cases heq : q[q.size - (k + 1)]'(by omega) == t[q.size - (k + 1)]'(by omega) <;>
      simp [heq, EditOp.targetStep] <;> omega

/-! ### SIMD-Accelerated Hamming Distance (`Simd.hammingSlice`) & Equivalence Proof -/

private theorem hammingSliceLoop_eq_hammingLoop (q t : ByteArray) (hq : q.size = t.size)
    (_hBound : q.size < UInt64.size)
    (rem : Nat) (hrem : rem ≤ q.size)
    (acc64 : UInt64) (hAcc : acc64.toNat + rem < UInt64.size) :
    (hammingSliceLoop q t q.size (q.size - rem) acc64).toNat =
      hammingLoop q t hq rem hrem acc64.toNat := by
  induction rem generalizing acc64 with
  | zero =>
    unfold hammingSliceLoop hammingLoop
    simp
  | succ k ih =>
    have hlt_q : q.size - (k + 1) < q.size := by omega
    have hlt_t : q.size - (k + 1) < t.size := by omega
    unfold hammingSliceLoop hammingLoop
    simp only [hlt_q, hlt_t, ↓reduceDIte]
    let stepNat : Nat := if q[q.size - (k + 1)]'hlt_q == t[q.size - (k + 1)]'hlt_t then 0 else 1
    let step64 : UInt64 := if q[q.size - (k + 1)]'hlt_q == t[q.size - (k + 1)]'hlt_t then 0 else 1
    have hstep_le : stepNat ≤ 1 := by dsimp only [stepNat]; split <;> omega
    have hstep_toNat : step64.toNat = stepNat := by
      dsimp only [step64, stepNat]; split <;> rfl
    have hu64Sz : UInt64.size = 18446744073709551616 := rfl
    have hadd_toNat : (acc64 + step64).toNat = acc64.toNat + stepNat := by
      rw [UInt64.toNat_add, hstep_toNat, Nat.mod_eq_of_lt (by omega)]
    have hidx_next : q.size - (k + 1) + 1 = q.size - k := by omega
    rw [hidx_next]
    have hAccNext : (acc64 + step64).toNat + k < UInt64.size := by
      rw [hadd_toNat]; omega
    have hrec := ih (by omega) (acc64 + step64) hAccNext
    rw [hadd_toNat] at hrec
    exact hrec

/-- SIMD-accelerated Hamming distance with unconditional exactness across all slice lengths. -/
@[inline]
def execHammingDistance (q t : @& ByteArray) : Option Nat :=
  if h : q.size = t.size then
    if q.size < UInt64.size then
      some (hammingSlice q t).toNat
    else
      some (hammingLoop q t h q.size (Nat.le_refl _) 0)
  else
    none

theorem execHammingDistance_eq_hammingDistance (q t : ByteArray) :
    execHammingDistance q t = hammingDistance q t := by
  unfold execHammingDistance hammingDistance
  by_cases h : q.size = t.size
  · simp only [h, ↓reduceDIte]
    by_cases h64 : t.size < UInt64.size
    · simp only [h64, ↓reduceIte, Option.some.injEq]
      unfold hammingSlice
      have hmin : min q.size t.size = t.size := by omega
      rw [hmin]
      have hq64 : q.size < UInt64.size := by omega
      have h0 := hammingSliceLoop_eq_hammingLoop q t h hq64 q.size (Nat.le_refl _) 0 (by simpa using hq64)
      simpa [h] using h0
    · simp only [h64, ↓reduceIte]
  · simp only [h, ↓reduceDIte]

end LeanAlign.ExecDP
