import LeanAlign.Kernel

namespace LeanAlign.Spec

open LeanAlign.Kernel

/-!
# Layer 1: Gap-Free Hamming Specification & Metric Meta-Theorems
-/

def hammingList : List UInt8 → List UInt8 → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x == y then 0 else 1) + hammingList xs ys
  | _, _ => 0

def hammingSpec (xs ys : List UInt8) : Option Nat :=
  if xs.length == ys.length then
    some (hammingList xs ys)
  else
    none

inductive ValidFixedTrace : List UInt8 → List UInt8 → Trace → Prop where
  | nil : ValidFixedTrace [] [] []
  | eq {x y : UInt8} {xs ys : List UInt8} {tr : Trace} :
      x = y →
      ValidFixedTrace xs ys tr →
      ValidFixedTrace (x :: xs) (y :: ys) (.eq :: tr)
  | diff {x y : UInt8} {xs ys : List UInt8} {tr : Trace} :
      x ≠ y →
      ValidFixedTrace xs ys tr →
      ValidFixedTrace (x :: xs) (y :: ys) (.diff :: tr)

theorem hammingList_self (xs : List UInt8) :
    hammingList xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [hammingList, ih]

theorem hammingList_eq_zero_iff {xs ys : List UInt8} (hlen : xs.length = ys.length) :
    hammingList xs ys = 0 ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [hammingList]
    | cons _ _ => simp at hlen
  | cons x rest ih =>
    cases ys with
    | nil => simp at hlen
    | cons y yrest =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [hammingList]
      by_cases hxy : x = y
      · subst hxy; simp [ih hlen]
      · simp [beq_false_of_ne hxy, hxy]

theorem hammingList_symm (xs ys : List UInt8) :
    hammingList xs ys = hammingList ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x rest ih =>
    cases ys with
    | nil => rfl
    | cons y yrest =>
      simp only [hammingList, ih yrest]
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [beq_false_of_ne hxy, beq_false_of_ne (Ne.symm hxy)]

theorem hammingList_triangle {xs ys zs : List UInt8}
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    hammingList xs zs ≤ hammingList xs ys + hammingList ys zs := by
  induction xs generalizing ys zs with
  | nil =>
    cases ys with
    | nil =>
      cases zs with
      | nil => simp [hammingList]
      | cons _ _ => simp at hyz
    | cons _ _ => simp at hxy
  | cons x xrest ih =>
    cases ys with
    | nil => simp at hxy
    | cons y yrest =>
      cases zs with
      | nil => simp at hyz
      | cons z zrest =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hxy hyz
        have hrec := ih hxy hyz
        simp only [hammingList]
        by_cases hxz : x = z
        · subst hxz; simp; omega
        · simp only [beq_false_of_ne hxz, Bool.false_eq_true, ↓reduceIte]
          by_cases hxy_eq : x = y
          · subst hxy_eq; simp [beq_false_of_ne hxz]; omega
          · simp [beq_false_of_ne hxy_eq]; omega

end LeanAlign.Spec
