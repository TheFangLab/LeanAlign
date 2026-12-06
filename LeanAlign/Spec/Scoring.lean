namespace LeanAlign.Spec

/-!
# Layer 1: Affine Gap Scoring Specification

Defines the affine gap penalty model aligned with `ksw2`, `minimap2`, and `WFA2-lib`:
`g(0) = 0` and `g(k) = gapOpen + gapExtend * k` for `k >= 1`.
-/

structure AffineScoring where
  matchScore      : Int := 2
  mismatchPenalty : Nat := 4
  gapOpen         : Nat := 4
  gapExtend       : Nat := 2
  deriving DecidableEq, Repr, Inhabited

def affineGapPenalty (gapOpen gapExtend k : Nat) : Nat :=
  if k == 0 then 0 else gapOpen + gapExtend * k

def affineGapScore (cfg : AffineScoring) (k : Nat) : Int :=
  - (Int.ofNat (affineGapPenalty cfg.gapOpen cfg.gapExtend k))

theorem affineGapPenalty_zero (o e : Nat) :
    affineGapPenalty o e 0 = 0 := rfl

theorem affineGapPenalty_pos (o e k : Nat) (hk : k ≥ 1) :
    affineGapPenalty o e k = o + e * k := by
  unfold affineGapPenalty
  have hne : (k == 0) = false := beq_false_of_ne (by omega)
  rw [hne]
  rfl

theorem affineGapPenalty_mono (o e k₁ k₂ : Nat) (h : k₁ ≤ k₂) :
    affineGapPenalty o e k₁ ≤ affineGapPenalty o e k₂ := by
  unfold affineGapPenalty
  cases k₁ with
  | zero => simp
  | succ m₁ =>
    cases k₂ with
    | zero => omega
    | succ m₂ =>
      simp only [beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte]
      have hmul : e * (m₁ + 1) ≤ e * (m₂ + 1) := Nat.mul_le_mul_left e h
      omega

theorem affineGapPenalty_subadd (o e k₁ k₂ : Nat) :
    affineGapPenalty o e (k₁ + k₂) ≤ affineGapPenalty o e k₁ + affineGapPenalty o e k₂ := by
  cases k₁ with
  | zero => simp [affineGapPenalty]
  | succ m₁ =>
    cases k₂ with
    | zero => simp [affineGapPenalty]
    | succ m₂ =>
      have hne : (m₁ + 1 + (m₂ + 1) == 0) = false := beq_false_of_ne (by omega)
      simp [affineGapPenalty, hne, Nat.left_distrib]
      omega

end LeanAlign.Spec
