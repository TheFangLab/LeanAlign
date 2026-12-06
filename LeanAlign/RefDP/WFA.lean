import LeanAlign.Spec
import LeanAlign.RefDP.Gotoh

namespace LeanAlign.RefDP

open LeanAlign.Kernel
open LeanAlign.Spec

/-!
# Layer 2 Extension: Exact Gap-Affine Wavefront Alignment (WFA) & BiWFA Theory

Establishes the complete machine-checked mathematical theory of Gap-Affine WFA and BiWFA
using strictly pure Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Eizenga / Marco-Sola Exact Score-to-Penalty Duality (`eizenga_marco_sola_duality`)**:
   For any `ValidGlobalTrace qs ts tr` under uniform match/mismatch scoring `(M, X, O, E)`:
   `2 * traceAffineScore(tr) = M * (|q| + |t|) - (2*(M+X)*n_X + 2*O*n_go + (2*E+M)*n_ge)`,
   plus GCD reduction `(tx, to, te) = (x'/g, o'/g, e'/g)` establishing an exact order-reversing
   bijection between minimizing WFA integer penalty `wfaPenalty` and `IsOptimalAffineGlobal`.
2. **Exact 3-State Wavefront Recurrence (`wfStateAt`) & First-Arrival Optimality**:
   Proves universal diagonal monotonicity (`wfaGridH_diag_mono_steps`) on the sentinel-padded grid,
   exact Gotoh-penalty refinement (`wfaGridH_isOptimalPenalty`), wavefront soundness (`wf_sound`),
   completeness (`wf_complete`), and first-arrival optimality (`wfaFirstArrival_isOptimal`).
3. **BiWFA Forward-Reverse `(M, I, D)` Overlap & Gap-Open Coalescing (`biwfa_penalty_join_coalesce`)**:
   Proves that concatenating forward and reverse traces deducts `to` (`+ gapOpen` in similarity
   score) iff both directions meet in `.ins` or both meet in `.del`.
-/

/-! ## 1. Operation Counts & Eizenga / Marco-Sola Exact Duality -/

/-- Uniform match/mismatch substitution function (`+M` on match, `-X` on mismatch). -/
def uniformSubFn (M X : Nat) (a b : UInt8) : Int :=
  if a == b then Int.ofNat M else -(Int.ofNat X)

def countEq : Trace → Nat
  | [] => 0
  | .eq :: rest => 1 + countEq rest
  | _ :: rest   => countEq rest

def countDiff : Trace → Nat
  | [] => 0
  | .diff :: rest => 1 + countDiff rest
  | _ :: rest     => countDiff rest

def countGapExt : Trace → Nat
  | [] => 0
  | .ins :: rest => 1 + countGapExt rest
  | .del :: rest => 1 + countGapExt rest
  | _ :: rest    => countGapExt rest

def stepGapOpen (st : GapState) : EditOp → Nat
  | .ins => if st == .ins then 0 else 1
  | .del => if st == .del then 0 else 1
  | _    => 0

def countGapOpenAux (st : GapState) : Trace → Nat
  | [] => 0
  | op :: rest => stepGapOpen st op + countGapOpenAux (opNextGapState op) rest

def countGapOpen (tr : Trace) : Nat :=
  countGapOpenAux .none tr

/-- Path length conservation law for every valid global trace:
    `2 * (n_= + n_X) + n_ge = |qs| + |ts|`. -/
theorem validGlobalTrace_length_identity {qs ts : List UInt8} {tr : Trace}
    (hv : ValidGlobalTrace qs ts tr) :
    2 * (countEq tr + countDiff tr) + countGapExt tr = qs.length + ts.length := by
  induction hv with
  | nil => rfl
  | eq _ _ ih => simp only [countEq, countDiff, countGapExt, List.length_cons]; omega
  | diff _ _ ih => simp only [countEq, countDiff, countGapExt, List.length_cons]; omega
  | ins _ ih => simp only [countEq, countDiff, countGapExt, List.length_cons]; omega
  | del _ ih => simp only [countEq, countDiff, countGapExt, List.length_cons]; omega

private theorem fsmGapPenaltyAux_eq_counts (O E : Nat) (st : GapState) (tr : Trace) :
    fsmGapPenaltyAux O E st tr = O * countGapOpenAux st tr + E * countGapExt tr := by
  induction tr generalizing st with
  | nil => simp [fsmGapPenaltyAux, countGapOpenAux, countGapExt]
  | cons op rest ih =>
    cases st <;> cases op <;>
      simp [fsmGapPenaltyAux, countGapOpenAux, countGapExt, ih, stepGapCost, stepGapOpen,
            opNextGapState, Nat.left_distrib] <;> omega

/-- Exact decomposition of `fsmGapPenalty` into `O * n_go + E * n_ge`. -/
theorem fsmGapPenalty_eq_counts (O E : Nat) (tr : Trace) :
    fsmGapPenalty O E tr = O * countGapOpen tr + E * countGapExt tr :=
  fsmGapPenaltyAux_eq_counts O E .none tr

/-- Exact evaluation of `traceSubScore` under `uniformSubFn M X` on any `ValidGlobalTrace`. -/
theorem traceSubScore_uniform_eq {qs ts : List UInt8} {tr : Trace}
    (M X : Nat) (hv : ValidGlobalTrace qs ts tr) :
    traceSubScore (uniformSubFn M X) qs ts tr =
      Int.ofNat (M * countEq tr) - Int.ofNat (X * countDiff tr) := by
  induction hv with
  | nil => simp [traceSubScore, countEq, countDiff]
  | @eq x y _ _ tr' hxy _ ih =>
    subst hxy
    simp only [traceSubScore, uniformSubFn, beq_self_eq_true, ↓reduceIte, countEq, countDiff, ih,
               Nat.left_distrib, Nat.mul_one, Int.ofNat_eq_natCast]
    omega
  | @diff x y _ _ tr' hxy _ ih =>
    simp only [traceSubScore, uniformSubFn, beq_false_of_ne hxy, Bool.false_eq_true, ↓reduceIte,
               countEq, countDiff, ih, Nat.left_distrib, Nat.mul_one, Int.ofNat_eq_natCast]
    omega
  | ins _ ih => simp [traceSubScore, countEq, countDiff, ih]
  | del _ ih => simp [traceSubScore, countEq, countDiff, ih]

/-- General linear WFA penalty `tx * n_X + to * n_go + te * n_ge` (starting from precursor state `st`). -/
def wfaPenaltyAux (tx to te : Nat) (st : GapState) (tr : Trace) : Nat :=
  tx * countDiff tr + to * countGapOpenAux st tr + te * countGapExt tr

def wfaPenalty (tx to te : Nat) (tr : Trace) : Nat :=
  wfaPenaltyAux tx to te .none tr

/-- Unreduced Eizenga / Marco-Sola WFA penalty (`x' = 2(M+X), o' = 2O, e' = 2E + M`). -/
def wfaRawPenalty (M X O E : Nat) (tr : Trace) : Nat :=
  wfaPenalty (2 * (M + X)) (2 * O) (2 * E + M) tr

/-- **Eizenga / Marco-Sola Exact Duality Theorem**:
    For every `M, X, O, E : Nat` and every `ValidGlobalTrace qs ts tr`:
    `2 * traceAffineScore = M * (|qs| + |ts|) - wfaRawPenalty M X O E tr`. -/
theorem eizenga_marco_sola_duality {qs ts : List UInt8} {tr : Trace}
    (M X O E : Nat) (hv : ValidGlobalTrace qs ts tr) :
    2 * traceAffineScore (uniformSubFn M X) O E qs ts tr =
      Int.ofNat (M * (qs.length + ts.length)) - Int.ofNat (wfaRawPenalty M X O E tr) := by
  have hlen := validGlobalTrace_length_identity hv
  have hmul_len : M * (2 * (countEq tr + countDiff tr) + countGapExt tr) =
      M * (qs.length + ts.length) := congrArg (M * ·) hlen
  have hexpand_len : 2 * (M * countEq tr) + 2 * (M * countDiff tr) + M * countGapExt tr =
      M * (qs.length + ts.length) := by
    calc
      2 * (M * countEq tr) + 2 * (M * countDiff tr) + M * countGapExt tr
        = M * (2 * countEq tr) + M * (2 * countDiff tr) + M * countGapExt tr := by
            rw [Nat.mul_left_comm 2 M (countEq tr), Nat.mul_left_comm 2 M (countDiff tr)]
      _ = M * (2 * (countEq tr + countDiff tr) + countGapExt tr) := by
            simp only [Nat.left_distrib]
      _ = M * (qs.length + ts.length) := hmul_len
  unfold traceAffineScore wfaRawPenalty wfaPenalty wfaPenaltyAux
  rw [traceSubScore_uniform_eq M X hv, fsmGapPenalty_eq_counts O E tr]
  unfold countGapOpen
  have hx_exp : 2 * (M + X) * countDiff tr = 2 * (M * countDiff tr) + 2 * (X * countDiff tr) := by
    calc
      2 * (M + X) * countDiff tr = (2 * M + 2 * X) * countDiff tr := by rw [Nat.left_distrib]
      _ = 2 * M * countDiff tr + 2 * X * countDiff tr := Nat.right_distrib _ _ _
      _ = 2 * (M * countDiff tr) + 2 * (X * countDiff tr) := by
            rw [Nat.mul_assoc 2 M, Nat.mul_assoc 2 X]
  have ho_exp : 2 * O * countGapOpenAux .none tr = 2 * (O * countGapOpenAux .none tr) :=
    Nat.mul_assoc 2 O _
  have he_exp : (2 * E + M) * countGapExt tr = 2 * (E * countGapExt tr) + M * countGapExt tr := by
    rw [Nat.right_distrib, Nat.mul_assoc 2 E]
  rw [hx_exp, ho_exp, he_exp]
  simp only [Int.ofNat_eq_natCast] at hexpand_len ⊢
  omega

/-- Reduced WFA penalty weights `(tx, to, te, g)`. -/
structure WFAReducedParams where
  tx : Nat
  to : Nat
  te : Nat
  g  : Nat
  deriving DecidableEq, Repr

def computeWFAParams (M X O E : Nat) : WFAReducedParams :=
  let xp := 2 * (M + X)
  let op := 2 * O
  let ep := 2 * E + M
  let g := Nat.gcd xp (Nat.gcd op ep)
  if g == 0 then
    { tx := 0, to := 0, te := 0, g := 1 }
  else
    { tx := xp / g, to := op / g, te := ep / g, g := g }

theorem computeWFAParams_g_pos (M X O E : Nat) : 0 < (computeWFAParams M X O E).g := by
  unfold computeWFAParams
  dsimp only
  by_cases hg : Nat.gcd (2 * (M + X)) (Nat.gcd (2 * O) (2 * E + M)) = 0
  · simp [hg]
  · have hb : (Nat.gcd (2 * (M + X)) (Nat.gcd (2 * O) (2 * E + M)) == 0) = false :=
      beq_false_of_ne hg
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    omega

theorem wfaRawPenalty_eq_gcd_mul (M X O E : Nat) (tr : Trace) :
    let p := computeWFAParams M X O E
    wfaRawPenalty M X O E tr = p.g * wfaPenalty p.tx p.to p.te tr := by
  intro p
  unfold p computeWFAParams wfaRawPenalty wfaPenalty wfaPenaltyAux
  dsimp only
  by_cases hg0 : Nat.gcd (2 * (M + X)) (Nat.gcd (2 * O) (2 * E + M)) = 0
  · have hxp0 : 2 * (M + X) = 0 := Nat.eq_zero_of_gcd_eq_zero_left hg0
    have hop_ep0 : Nat.gcd (2 * O) (2 * E + M) = 0 := Nat.eq_zero_of_gcd_eq_zero_right hg0
    have hop0 : 2 * O = 0 := Nat.eq_zero_of_gcd_eq_zero_left hop_ep0
    have hep0 : 2 * E + M = 0 := Nat.eq_zero_of_gcd_eq_zero_right hop_ep0
    simp [hxp0, hop0, hep0]
  · have hb : (Nat.gcd (2 * (M + X)) (Nat.gcd (2 * O) (2 * E + M)) == 0) = false :=
      beq_false_of_ne hg0
    simp only [hb, Bool.false_eq_true, ↓reduceIte]
    let xp := 2 * (M + X)
    let op := 2 * O
    let ep := 2 * E + M
    let g := Nat.gcd xp (Nat.gcd op ep)
    have hdvd_xp : g ∣ xp := Nat.gcd_dvd_left xp (Nat.gcd op ep)
    have hdvd_rest : g ∣ Nat.gcd op ep := Nat.gcd_dvd_right xp (Nat.gcd op ep)
    have hdvd_op : g ∣ op := Nat.dvd_trans hdvd_rest (Nat.gcd_dvd_left op ep)
    have hdvd_ep : g ∣ ep := Nat.dvd_trans hdvd_rest (Nat.gcd_dvd_right op ep)
    have h1 : g * (xp / g * countDiff tr) = xp * countDiff tr := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdvd_xp]
    have h2 : g * (op / g * countGapOpenAux .none tr) = op * countGapOpenAux .none tr := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdvd_op]
    have h3 : g * (ep / g * countGapExt tr) = ep * countGapExt tr := by
      rw [← Nat.mul_assoc, Nat.mul_div_cancel' hdvd_ep]
    change xp * countDiff tr + op * countGapOpenAux .none tr + ep * countGapExt tr =
      g * (xp / g * countDiff tr + op / g * countGapOpenAux .none tr + ep / g * countGapExt tr)
    rw [Nat.left_distrib, Nat.left_distrib, h1, h2, h3]

/-- **Exact Penalty-Minimization to Score-Maximization Bijection Theorem**:
    Minimizing `wfaPenalty p.tx p.to p.te` over `ValidGlobalTrace qs ts` is 100% equivalent to
    maximizing `traceAffineScore (uniformSubFn M X) O E qs ts`, yielding the exact integer
    optimal global affine score `(M * (|qs| + |ts|) - p.g * sMin) / 2`. -/
theorem isOptimalAffineGlobal_of_min_wfaPenalty {qs ts : List UInt8}
    (M X O E sMin : Nat)
    (hMin : (∃ tr : Trace, ValidGlobalTrace qs ts tr ∧
              wfaPenalty (computeWFAParams M X O E).tx (computeWFAParams M X O E).to
                         (computeWFAParams M X O E).te tr = sMin) ∧
            (∀ tr' : Trace, ValidGlobalTrace qs ts tr' →
              sMin ≤ wfaPenalty (computeWFAParams M X O E).tx (computeWFAParams M X O E).to
                                (computeWFAParams M X O E).te tr')) :
    let p := computeWFAParams M X O E
    let sOpt : Int := (Int.ofNat (M * (qs.length + ts.length)) - Int.ofNat (p.g * sMin)) / 2
    IsOptimalAffineGlobal (uniformSubFn M X) O E qs ts sOpt ∧
    ∀ tr : Trace, ValidGlobalTrace qs ts tr →
      (wfaPenalty p.tx p.to p.te tr = sMin ↔
        traceAffineScore (uniformSubFn M X) O E qs ts tr = sOpt) := by
  intro p sOpt
  have hg_pos : 0 < p.g := computeWFAParams_g_pos M X O E
  rcases hMin with ⟨⟨tr₀, hv₀, hp₀⟩, hlb⟩
  have hdual₀ := eizenga_marco_sola_duality M X O E hv₀
  have hraw₀ := wfaRawPenalty_eq_gcd_mul M X O E tr₀
  dsimp only at hraw₀
  change wfaRawPenalty M X O E tr₀ = p.g * wfaPenalty p.tx p.to p.te tr₀ at hraw₀
  rw [hp₀] at hraw₀
  rw [hraw₀] at hdual₀
  have hs₀ : traceAffineScore (uniformSubFn M X) O E qs ts tr₀ = sOpt := by
    unfold sOpt
    simp only [Int.ofNat_eq_natCast] at hdual₀ ⊢
    omega
  refine ⟨⟨⟨tr₀, hv₀, hs₀⟩, ?_⟩, ?_⟩
  · intro tr' hv'
    have hdual' := eizenga_marco_sola_duality M X O E hv'
    have hraw' := wfaRawPenalty_eq_gcd_mul M X O E tr'
    dsimp only at hraw'
    change wfaRawPenalty M X O E tr' = p.g * wfaPenalty p.tx p.to p.te tr' at hraw'
    rw [hraw'] at hdual'
    have hle_p : p.g * sMin ≤ p.g * wfaPenalty p.tx p.to p.te tr' :=
      Nat.mul_le_mul_left p.g (hlb tr' hv')
    simp only [Int.ofNat_eq_natCast] at hdual₀ hdual' hs₀ ⊢
    omega
  · intro tr hv
    have hdual := eizenga_marco_sola_duality M X O E hv
    have hraw := wfaRawPenalty_eq_gcd_mul M X O E tr
    dsimp only at hraw
    change wfaRawPenalty M X O E tr = p.g * wfaPenalty p.tx p.to p.te tr at hraw
    rw [hraw] at hdual
    constructor
    · intro hpeq
      rw [hpeq] at hdual
      simp only [Int.ofNat_eq_natCast] at hdual hdual₀ hs₀ ⊢
      omega
    · intro hseq
      have hmul_eq : p.g * wfaPenalty p.tx p.to p.te tr = p.g * sMin := by
        simp only [Int.ofNat_eq_natCast] at hdual hdual₀ hs₀ hseq
        omega
      exact Nat.eq_of_mul_eq_mul_left hg_pos hmul_eq

/-- BiWFA penalty-space coalescing theorem (dual to `traceAffineScore_biwfa_join`). -/
theorem biwfa_penalty_join_coalesce (tx to te : Nat) (trFwd trBwd : Trace) :
    let sameGap :=
      (endsWithOp .ins trFwd && endsWithOp .ins trBwd) ||
      (endsWithOp .del trFwd && endsWithOp .del trBwd)
    wfaPenalty tx to te (trFwd ++ trBwd.reverse) + (if sameGap then to else 0) =
      wfaPenalty tx to te trFwd + wfaPenalty tx to te trBwd := by
  intro sameGap
  have hDiffApp : ∀ a b : Trace, countDiff (a ++ b) = countDiff a + countDiff b := by
    intro a b; induction a with
    | nil => simp [countDiff]
    | cons op rs ih => cases op <;> simp [countDiff, ih, Nat.add_assoc]
  have hDiffRev : ∀ a : Trace, countDiff a.reverse = countDiff a := by
    intro a; induction a with
    | nil => rfl
    | cons op rs ih => cases op <;> simp [List.reverse_cons, hDiffApp, countDiff, ih, Nat.add_comm]
  have hExtApp : ∀ a b : Trace, countGapExt (a ++ b) = countGapExt a + countGapExt b := by
    intro a b; induction a with
    | nil => simp [countGapExt]
    | cons op rs ih => cases op <;> simp [countGapExt, ih, Nat.add_assoc]
  have hExtRev : ∀ a : Trace, countGapExt a.reverse = countGapExt a := by
    intro a; induction a with
    | nil => rfl
    | cons op rs ih => cases op <;> simp [List.reverse_cons, hExtApp, countGapExt, ih, Nat.add_comm]
  have hOpenEq : ∀ a : Trace, fsmGapPenalty to 0 a = to * countGapOpen a := by
    intro a; simpa using fsmGapPenalty_eq_counts to 0 a
  have hCoal := fsmGapPenalty_append_coalesce to 0 trFwd trBwd.reverse
  dsimp only at hCoal
  have hHeadRev : trBwd.reverse.head? = trBwd.getLast? := List.head?_reverse
  have hSameEq :
      ((endsWithOp .ins trFwd && (trBwd.reverse.head? == some .ins)) ||
       (endsWithOp .del trFwd && (trBwd.reverse.head? == some .del))) = sameGap := by
    unfold sameGap endsWithOp
    rw [hHeadRev]
    cases trBwd.getLast? with
    | none => simp
    | some op => cases op <;> simp
  rw [hSameEq, fsmGapPenalty_reverse, hOpenEq, hOpenEq, hOpenEq] at hCoal
  unfold wfaPenalty wfaPenaltyAux
  change tx * countDiff (trFwd ++ trBwd.reverse) + to * countGapOpen (trFwd ++ trBwd.reverse) +
      te * countGapExt (trFwd ++ trBwd.reverse) + (if sameGap then to else 0) =
    (tx * countDiff trFwd + to * countGapOpen trFwd + te * countGapExt trFwd) +
    (tx * countDiff trBwd + to * countGapOpen trBwd + te * countGapExt trBwd)
  rw [hDiffApp, hDiffRev, hExtApp, hExtRev, Nat.left_distrib, Nat.left_distrib]
  omega

theorem wfaPenalty_snoc_eq (tx to te : Nat) (tr : Trace) :
    wfaPenalty tx to te (tr ++ [.eq]) = wfaPenalty tx to te tr := by
  have h := biwfa_penalty_join_coalesce tx to te tr [.eq]
  dsimp only at h
  have hsg : (((endsWithOp .ins tr && endsWithOp .ins [.eq]) ||
               (endsWithOp .del tr && endsWithOp .del [.eq]))) = false := by
    simp [endsWithOp]
  rw [hsg] at h
  have heq0 : wfaPenalty tx to te [.eq] = 0 := by
    simp [wfaPenalty, wfaPenaltyAux, countDiff, countGapOpenAux, stepGapOpen, countGapExt]
  simp only [List.reverse_singleton, Bool.false_eq_true, ↓reduceIte, heq0, Nat.add_zero] at h
  exact h

theorem wfaPenalty_snoc_diff (tx to te : Nat) (tr : Trace) :
    wfaPenalty tx to te (tr ++ [.diff]) = wfaPenalty tx to te tr + tx := by
  have h := biwfa_penalty_join_coalesce tx to te tr [.diff]
  dsimp only at h
  have hsg : (((endsWithOp .ins tr && endsWithOp .ins [.diff]) ||
               (endsWithOp .del tr && endsWithOp .del [.diff]))) = false := by
    simp [endsWithOp]
  rw [hsg] at h
  have hd : wfaPenalty tx to te [.diff] = tx := by
    simp [wfaPenalty, wfaPenaltyAux, countDiff, countGapOpenAux, stepGapOpen, countGapExt]
  simp only [List.reverse_singleton, Bool.false_eq_true, ↓reduceIte, hd, Nat.add_zero] at h
  exact h

theorem wfaPenalty_snoc_ins (tx to te : Nat) (tr : Trace) :
    wfaPenalty tx to te (tr ++ [.ins]) =
      wfaPenalty tx to te tr + (if endsWithOp .ins tr then te else to + te) := by
  have h := biwfa_penalty_join_coalesce tx to te tr [.ins]
  dsimp only at h
  have hi : wfaPenalty tx to te [.ins] = to + te := by
    simp [wfaPenalty, wfaPenaltyAux, countDiff, countGapOpenAux, stepGapOpen, countGapExt]
  have he1 : endsWithOp .ins [.ins] = true := rfl
  have he2 : endsWithOp .del [.ins] = false := rfl
  rw [he1, he2, hi] at h
  simp only [List.reverse_singleton, Bool.and_true, Bool.and_false, Bool.or_false] at h
  cases hEnd : endsWithOp .ins tr <;> simp [hEnd] at h ⊢ <;> omega

theorem wfaPenalty_snoc_del (tx to te : Nat) (tr : Trace) :
    wfaPenalty tx to te (tr ++ [.del]) =
      wfaPenalty tx to te tr + (if endsWithOp .del tr then te else to + te) := by
  have h := biwfa_penalty_join_coalesce tx to te tr [.del]
  dsimp only at h
  have hd : wfaPenalty tx to te [.del] = to + te := by
    simp [wfaPenalty, wfaPenaltyAux, countDiff, countGapOpenAux, stepGapOpen, countGapExt]
  have he1 : endsWithOp .ins [.del] = false := rfl
  have he2 : endsWithOp .del [.del] = true := rfl
  rw [he1, he2, hd] at h
  simp only [List.reverse_singleton, Bool.and_true, Bool.and_false, Bool.false_or] at h
  cases hEnd : endsWithOp .del tr <;> simp [hEnd] at h ⊢ <;> omega

/-! ## 2. Virtual Sentinel-Padded Penalty Grid & Universal Diagonal Monotonicity -/

def virtualMatch (qs ts : List UInt8) (i j : Nat) : Bool :=
  if hi : i < qs.length then
    if hj : j < ts.length then
      qs[i]'hi == ts[j]'hj
    else
      false
  else
    false

/-- Exact Gap-Affine penalty recurrences `(H, E, F)` over `ℕ × ℕ`, defined cleanly via row iteration
    so step equations reduce by `rfl` without recursive equation blowup! -/
def wfaInitRowF (to te : Nat) : Nat → Option Nat
  | 0     => none
  | j + 1 => some (to + te * (j + 1))

def wfaInitRowH (to te : Nat) (j : Nat) : Nat :=
  if j == 0 then 0 else to + te * j

def wfaStepCellLoop (qs ts : List UInt8) (tx to te i : Nat)
    (prevH : Nat → Nat) (prevE : Nat → Option Nat) :
    Nat → (Nat × Option Nat × Option Nat)
  | 0 =>
    let e0 := match prevE 0 with
      | none    => prevH 0 + (to + te)
      | some eu => min (prevH 0 + (to + te)) (eu + te)
    (e0, some e0, none)
  | j + 1 =>
    let (leftH, _, leftF) := wfaStepCellLoop qs ts tx to te i prevH prevE j
    let eCur := match prevE (j + 1) with
      | none    => prevH (j + 1) + (to + te)
      | some eu => min (prevH (j + 1) + (to + te)) (eu + te)
    let fCur := match leftF with
      | none    => leftH + (to + te)
      | some fl => min (leftH + (to + te)) (fl + te)
    let sub := if virtualMatch qs ts i j then 0 else tx
    let hCur := min (prevH j + sub) (min eCur fCur)
    (hCur, some eCur, some fCur)

def wfaGridRow : List UInt8 → List UInt8 → Nat → Nat → Nat → Nat →
    (Nat → Nat × Option Nat × Option Nat)
  | _, _, _, to, te, 0 =>
    fun j => (wfaInitRowH to te j, none, wfaInitRowF to te j)
  | qs, ts, tx, to, te, i + 1 =>
    let prev := wfaGridRow qs ts tx to te i
    wfaStepCellLoop qs ts tx to te i (fun c => (prev c).1) (fun c => (prev c).2.1)

def wfaGridH (qs ts : List UInt8) (tx to te i j : Nat) : Nat :=
  (wfaGridRow qs ts tx to te i j).1

def wfaGridE (qs ts : List UInt8) (tx to te i j : Nat) : Option Nat :=
  (wfaGridRow qs ts tx to te i j).2.1

def wfaGridF (qs ts : List UInt8) (tx to te i j : Nat) : Option Nat :=
  (wfaGridRow qs ts tx to te i j).2.2

@[simp]
theorem wfaGridH_zero (qs ts : List UInt8) (tx to te j : Nat) :
    wfaGridH qs ts tx to te 0 j = if j == 0 then 0 else to + te * j := rfl

@[simp]
theorem wfaGridE_zero (qs ts : List UInt8) (tx to te j : Nat) :
    wfaGridE qs ts tx to te 0 j = none := rfl

@[simp]
theorem wfaGridF_zero_zero (qs ts : List UInt8) (tx to te : Nat) :
    wfaGridF qs ts tx to te 0 0 = none := rfl

@[simp]
theorem wfaGridF_zero_succ (qs ts : List UInt8) (tx to te j : Nat) :
    wfaGridF qs ts tx to te 0 (j + 1) = some (to + te * (j + 1)) := rfl

@[simp]
theorem wfaGridF_succ_zero (qs ts : List UInt8) (tx to te i : Nat) :
    wfaGridF qs ts tx to te (i + 1) 0 = none := rfl

theorem wfaGridE_succ (qs ts : List UInt8) (tx to te i j : Nat) :
    wfaGridE qs ts tx to te (i + 1) j =
      some (match wfaGridE qs ts tx to te i j with
            | none    => wfaGridH qs ts tx to te i j + (to + te)
            | some eu => min (wfaGridH qs ts tx to te i j + (to + te)) (eu + te)) := by
  cases j <;> rfl

def wfaGridENat (qs ts : List UInt8) (tx to te i j : Nat) : Nat :=
  match wfaGridE qs ts tx to te i j with
  | none    => wfaGridH qs ts tx to te i j + (to + te)
  | some eu => min (wfaGridH qs ts tx to te i j + (to + te)) (eu + te)

theorem wfaGridE_succ_eq (qs ts : List UInt8) (tx to te i j : Nat) :
    wfaGridE qs ts tx to te (i + 1) j = some (wfaGridENat qs ts tx to te i j) :=
  wfaGridE_succ qs ts tx to te i j

theorem wfaGridENat_zero (qs ts : List UInt8) (tx to te j : Nat) :
    wfaGridENat qs ts tx to te 0 j = wfaGridH qs ts tx to te 0 j + (to + te) := rfl

theorem wfaGridENat_succ (qs ts : List UInt8) (tx to te i j : Nat) :
    wfaGridENat qs ts tx to te (i + 1) j =
      min (wfaGridH qs ts tx to te (i + 1) j + (to + te))
          (wfaGridENat qs ts tx to te i j + te) := by
  conv => lhs; unfold wfaGridENat
  rw [wfaGridE_succ_eq]

def wfaGridFNat (qs ts : List UInt8) (tx to te i j : Nat) : Nat :=
  match wfaGridF qs ts tx to te i j with
  | none    => wfaGridH qs ts tx to te i j + (to + te)
  | some fl => min (wfaGridH qs ts tx to te i j + (to + te)) (fl + te)

theorem wfaGridF_succ_succ (qs ts : List UInt8) (tx to te i j : Nat) :
    wfaGridF qs ts tx to te (i + 1) (j + 1) = some (wfaGridFNat qs ts tx to te (i + 1) j) := rfl

theorem wfaGridF_zero_succ_eq_FNat (qs ts : List UInt8) (tx to te j : Nat) :
    wfaGridF qs ts tx to te 0 (j + 1) = some (wfaGridFNat qs ts tx to te 0 j) := by
  cases j with
  | zero => simp [wfaGridFNat]
  | succ j' =>
    have hnz : (j' + 1 == 0) = false := rfl
    simp only [wfaGridF_zero_succ, wfaGridFNat, wfaGridH_zero, hnz, Bool.false_eq_true, ↓reduceIte,
               Nat.left_distrib]
    congr 1; omega

theorem wfaGridF_all_succ (qs ts : List UInt8) (tx to te i j : Nat) :
    wfaGridF qs ts tx to te i (j + 1) = some (wfaGridFNat qs ts tx to te i j) := by
  cases i with
  | zero => exact wfaGridF_zero_succ_eq_FNat qs ts tx to te j
  | succ _ => rfl

theorem wfaGridFNat_zero_col (qs ts : List UInt8) (tx to te i : Nat) :
    wfaGridFNat qs ts tx to te i 0 = wfaGridH qs ts tx to te i 0 + (to + te) := by
  cases i <;> rfl

theorem wfaGridFNat_succ_col (qs ts : List UInt8) (tx to te i j : Nat) :
    wfaGridFNat qs ts tx to te i (j + 1) =
      min (wfaGridH qs ts tx to te i (j + 1) + (to + te))
          (wfaGridFNat qs ts tx to te i j + te) := by
  conv => lhs; unfold wfaGridFNat
  rw [wfaGridF_all_succ]

theorem wfaGridH_succ_zero (qs ts : List UInt8) (tx to te i : Nat) :
    wfaGridH qs ts tx to te (i + 1) 0 = wfaGridENat qs ts tx to te i 0 := rfl

theorem wfaGridH_col0_closed (qs ts : List UInt8) (tx to te i : Nat) :
    wfaGridH qs ts tx to te i 0 = if i == 0 then 0 else to + te * i := by
  induction i with
  | zero => rfl
  | succ i' ih =>
    cases i' with
    | zero =>
      simp [wfaGridH_succ_zero, wfaGridENat]
    | succ i'' =>
      rw [wfaGridH_succ_zero]
      unfold wfaGridENat
      rw [wfaGridE_succ_eq]
      have h1 : wfaGridH qs ts tx to te (i'' + 1) 0 = wfaGridENat qs ts tx to te i'' 0 := rfl
      rw [← h1, ih]
      have hnz1 : (i'' + 1 == 0) = false := rfl
      have hnz2 : (i'' + 1 + 1 == 0) = false := rfl
      simp only [hnz1, hnz2, Bool.false_eq_true, ↓reduceIte, Nat.left_distrib]
      omega

theorem wfaGridH_succ_succ (qs ts : List UInt8) (tx to te i j : Nat) :
    wfaGridH qs ts tx to te (i + 1) (j + 1) =
      min (wfaGridH qs ts tx to te i j + (if virtualMatch qs ts i j then 0 else tx))
          (min (wfaGridENat qs ts tx to te i (j + 1))
               (wfaGridFNat qs ts tx to te (i + 1) j)) := rfl

/-- **Universal Diagonal Monotonicity Theorem**:
    `H[i, j] ≤ H[i+1, j+1]`, `E[i+1, j] ≤ E[i+2, j+1]`, and `F[i, j+1] ≤ F[i+1, j+2]` for all `(i, j)`. -/
theorem wfaGrid_diag_mono_all (qs ts : List UInt8) (tx to te : Nat) :
    ∀ (s i j : Nat), i + j = s →
      (wfaGridH qs ts tx to te i j ≤ wfaGridH qs ts tx to te (i + 1) (j + 1)) ∧
      (wfaGridENat qs ts tx to te i j ≤ wfaGridENat qs ts tx to te (i + 1) (j + 1)) ∧
      (wfaGridFNat qs ts tx to te i j ≤ wfaGridFNat qs ts tx to te (i + 1) (j + 1)) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro i j hs
    -- First show `H[i, j] ≤ H[i+1, j+1]` using IH on `(i-1, j)` and `(i, j-1)`!
    have hE_prev : ∀ i', i = i' + 1 →
        wfaGridENat qs ts tx to te i' j ≤ wfaGridENat qs ts tx to te (i' + 1) (j + 1) := by
      intro i' hi_eq
      exact (ih (i' + j) (by omega) i' j rfl).2.1
    have hF_prev : ∀ j', j = j' + 1 →
        wfaGridFNat qs ts tx to te i j' ≤ wfaGridFNat qs ts tx to te (i + 1) (j' + 1) := by
      intro j' hj_eq
      exact (ih (i + j') (by omega) i j' rfl).2.2
    have hH_le_ENxt : wfaGridH qs ts tx to te i j ≤ wfaGridENat qs ts tx to te i (j + 1) := by
      cases i with
      | zero =>
        unfold wfaGridENat
        simp only [wfaGridE_zero, wfaGridH_zero]
        cases j <;> simp [Nat.left_distrib] <;> omega
      | succ i' =>
        have hstepE := hE_prev i' rfl
        have hH_le_E : wfaGridH qs ts tx to te (i' + 1) j ≤ wfaGridENat qs ts tx to te i' j := by
          cases j with
          | zero => rw [wfaGridH_succ_zero]; exact Nat.le_refl _
          | succ j' => rw [wfaGridH_succ_succ]; omega
        omega
    have hH_le_FNxt : wfaGridH qs ts tx to te i j ≤ wfaGridFNat qs ts tx to te (i + 1) j := by
      cases j with
      | zero =>
        unfold wfaGridFNat
        rw [wfaGridF_succ_zero, wfaGridH_col0_closed, wfaGridH_col0_closed]
        cases i <;> simp [Nat.left_distrib] <;> omega
      | succ j' =>
        have hstepF := hF_prev j' rfl
        have hH_le_F : wfaGridH qs ts tx to te i (j' + 1) ≤ wfaGridFNat qs ts tx to te i j' := by
          cases i with
          | zero =>
            have hf := wfaGridF_zero_succ_eq_FNat qs ts tx to te j'
            rw [wfaGridF_zero_succ] at hf; injection hf with hf_eq
            simp [wfaGridH_zero, ← hf_eq]
          | succ i' => rw [wfaGridH_succ_succ]; omega
        omega
    have hH : wfaGridH qs ts tx to te i j ≤ wfaGridH qs ts tx to te (i + 1) (j + 1) := by
      rw [wfaGridH_succ_succ]
      omega
    have hE : wfaGridENat qs ts tx to te i j ≤ wfaGridENat qs ts tx to te (i + 1) (j + 1) := by
      cases i with
      | zero =>
        rw [wfaGridENat_zero, wfaGridENat_succ, wfaGridENat_zero]
        have hr0 : wfaGridH qs ts tx to te 0 j ≤ wfaGridH qs ts tx to te 0 (j + 1) + te := by
          simp only [wfaGridH_zero]
          cases j <;> simp [Nat.left_distrib] <;> omega
        omega
      | succ i' =>
        have hprev := hE_prev i' rfl
        rw [wfaGridENat_succ, wfaGridENat_succ]
        omega
    have hF : wfaGridFNat qs ts tx to te i j ≤ wfaGridFNat qs ts tx to te (i + 1) (j + 1) := by
      cases j with
      | zero =>
        rw [wfaGridFNat_zero_col, wfaGridFNat_succ_col, wfaGridFNat_zero_col]
        have hc0 : wfaGridH qs ts tx to te i 0 ≤ wfaGridH qs ts tx to te (i + 1) 0 + te := by
          rw [wfaGridH_col0_closed, wfaGridH_col0_closed]
          cases i <;> simp [Nat.left_distrib] <;> omega
        omega
      | succ j' =>
        have hprev := hF_prev j' rfl
        rw [wfaGridFNat_succ_col, wfaGridFNat_succ_col]
        omega
    exact ⟨hH, hE, hF⟩

theorem wfaGridH_diag_mono_steps (qs ts : List UInt8) (tx to te i j d : Nat) :
    wfaGridH qs ts tx to te i j ≤ wfaGridH qs ts tx to te (i + d) (j + d) := by
  induction d with
  | zero => simp
  | succ d' ih =>
    have hstep := (wfaGrid_diag_mono_all qs ts tx to te ((i + d') + (j + d')) (i + d') (j + d') rfl).1
    have h1 : i + (d' + 1) = (i + d') + 1 := by omega
    have h2 : j + (d' + 1) = (j + d') + 1 := by omega
    rw [h1, h2]
    omega

/-! ## 3. Exact Refinement Between `wfaGridH` and `ValidGlobalTrace` Penalties -/

def IsMinWfaPen (P : Trace → Prop) (tx to te : Nat) : Option Nat → Prop
  | none   => ∀ tr, ¬ P tr
  | some v => (∃ tr, P tr ∧ wfaPenalty tx to te tr = v) ∧ (∀ tr, P tr → v ≤ wfaPenalty tx to te tr)

private theorem wfaPenalty_replicate_del (tx to te n : Nat) :
    wfaPenalty tx to te (List.replicate (n + 1) .del) = to + te * (n + 1) := by
  induction n with
  | zero => simp [wfaPenalty, wfaPenaltyAux, countDiff, countGapOpenAux, stepGapOpen, countGapExt]
  | succ m ihm =>
    have hsnoc : List.replicate (m + 2) EditOp.del = List.replicate (m + 1) EditOp.del ++ [.del] :=
      List.replicate_succ'
    rw [hsnoc, wfaPenalty_snoc_del, ihm]
    have hend : endsWithOp .del (List.replicate (m + 1) .del) = true := by
      have hsn : List.replicate (m + 1) EditOp.del = List.replicate m .del ++ [.del] :=
        List.replicate_succ'
      rw [hsn, endsWithOp_snoc]; rfl
    simp [hend, Nat.left_distrib]; omega

private theorem wfaPenalty_replicate_ins (tx to te n : Nat) :
    wfaPenalty tx to te (List.replicate (n + 1) .ins) = to + te * (n + 1) := by
  induction n with
  | zero => simp [wfaPenalty, wfaPenaltyAux, countDiff, countGapOpenAux, stepGapOpen, countGapExt]
  | succ m ihm =>
    have hsnoc : List.replicate (m + 2) EditOp.ins = List.replicate (m + 1) EditOp.ins ++ [.ins] :=
      List.replicate_succ'
    rw [hsnoc, wfaPenalty_snoc_ins, ihm]
    have hend : endsWithOp .ins (List.replicate (m + 1) .ins) = true := by
      have hsn : List.replicate (m + 1) EditOp.ins = List.replicate m .ins ++ [.ins] :=
        List.replicate_succ'
      rw [hsn, endsWithOp_snoc]; rfl
    simp [hend, Nat.left_distrib]; omega

private theorem wfaGrid_cell_optimal (qs ts : List UInt8) (tx to te : Nat) :
    ∀ (i j : Nat), i ≤ qs.length → j ≤ ts.length →
      IsMinWfaPen (ValidGlobalTrace (qs.take i) (ts.take j)) tx to te (some (wfaGridH qs ts tx to te i j)) ∧
      IsMinWfaPen (fun tr => ValidGlobalTrace (qs.take i) (ts.take j) tr ∧ endsWithOp .ins tr = true)
        tx to te (wfaGridE qs ts tx to te i j) ∧
      IsMinWfaPen (fun tr => ValidGlobalTrace (qs.take i) (ts.take j) tr ∧ endsWithOp .del tr = true)
        tx to te (wfaGridF qs ts tx to te i j) := by
  intro i
  induction i with
  | zero =>
    intro j _ hj
    induction j with
    | zero =>
      refine ⟨⟨⟨[], .nil, by simp [wfaPenalty, wfaPenaltyAux, countDiff, countGapOpenAux, countGapExt]⟩, ?_⟩, ?_, ?_⟩
      · intro _ _; exact Nat.zero_le _
      · intro tr ⟨hv, hend⟩
        generalize hq : ([] : List UInt8) = q0 at hv
        generalize ht : ([] : List UInt8) = t0 at hv
        cases hv with
        | nil => simp [endsWithOp] at hend
        | _ => cases hq <;> cases ht
      · intro tr ⟨hv, hend⟩
        generalize hq : ([] : List UInt8) = q0 at hv
        generalize ht : ([] : List UInt8) = t0 at hv
        cases hv with
        | nil => simp [endsWithOp] at hend
        | _ => cases hq <;> cases ht
    | succ j' _ihj =>
      have hj_lt : j' < ts.length := by omega
      have hrep_pen : wfaPenalty tx to te (List.replicate (j' + 1) .del) = to + te * (j' + 1) :=
        wfaPenalty_replicate_del tx to te j'
      have hv_rep : ValidGlobalTrace ([] : List UInt8) (ts.take (j' + 1)) (List.replicate (j' + 1) .del) := by
        have h := ValidGlobalTrace.empty_left_replicate (ts.take (j' + 1))
        simpa [List.length_take_of_le hj] using h
      have hend_rep : endsWithOp .del (List.replicate (j' + 1) .del) = true := by
        have hsn : List.replicate (j' + 1) EditOp.del = List.replicate j' .del ++ [.del] :=
          List.replicate_succ'
        rw [hsn, endsWithOp_snoc]; rfl
      have huniq : ∀ tr, ValidGlobalTrace ([] : List UInt8) (ts.take (j' + 1)) tr →
          tr = List.replicate (j' + 1) .del := by
        intro tr hv
        have h : ∀ (ys : List UInt8) (c : Trace), ValidGlobalTrace [] ys c → c = List.replicate ys.length .del := by
          intro ys c hvc
          generalize hq : ([] : List UInt8) = q0 at hvc
          induction hvc with
          | nil => rfl
          | eq _ _ _ => cases hq
          | diff _ _ _ => cases hq
          | ins _ _ => cases hq
          | del _ ihc => simp [List.replicate_succ, ihc hq]
        simpa [List.length_take_of_le hj] using h (ts.take (j' + 1)) tr hv
      refine ⟨?_, ?_, ?_⟩
      · have hnz : (j' + 1 == 0) = false := rfl
        simp only [List.take_zero, wfaGridH_zero, hnz, Bool.false_eq_true, ↓reduceIte, IsMinWfaPen]
        refine ⟨⟨List.replicate (j' + 1) .del, hv_rep, hrep_pen⟩, ?_⟩
        intro tr hv; rw [huniq tr hv, hrep_pen]; exact Nat.le_refl _
      · intro tr ⟨hv, hend⟩
        simp only [List.take_zero] at hv
        rw [huniq tr hv] at hend
        have hsn : List.replicate (j' + 1) EditOp.del = List.replicate j' .del ++ [.del] :=
          List.replicate_succ'
        rw [hsn, endsWithOp_snoc] at hend
        cases hend
      · simp only [List.take_zero, wfaGridF_zero_succ, IsMinWfaPen]
        refine ⟨⟨List.replicate (j' + 1) .del, ⟨hv_rep, hend_rep⟩, hrep_pen⟩, ?_⟩
        intro tr ⟨hv, _⟩; rw [huniq tr hv, hrep_pen]; exact Nat.le_refl _
  | succ i' ihi =>
    intro j hi hj
    have hi_lt : i' < qs.length := by omega
    have hq_snoc : qs.take (i' + 1) = qs.take i' ++ [qs[i']'hi_lt] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hi_lt, Option.toList_some]
    induction j with
    | zero =>
      rcases ihi 0 (by omega) (Nat.zero_le _) with ⟨hH_up, hE_up, _⟩
      -- Helper proving `wfaGridENat` is optimal for traces ending in `.ins`
      have hE_cur : IsMinWfaPen (fun tr => ValidGlobalTrace (qs.take (i' + 1)) [] tr ∧ endsWithOp .ins tr = true)
          tx to te (some (wfaGridENat qs ts tx to te i' 0)) := by
        have huniq : ∀ tr, ValidGlobalTrace (qs.take (i' + 1)) [] tr →
            tr = List.replicate (i' + 1) .ins := by
          intro tr hv
          have h : ∀ (xs : List UInt8) (c : Trace), ValidGlobalTrace xs [] c → c = List.replicate xs.length .ins := by
            intro xs c hvc
            generalize ht : ([] : List UInt8) = t0 at hvc
            induction hvc with
            | nil => rfl
            | eq _ _ _ => cases ht
            | diff _ _ _ => cases ht
            | ins _ ihc => simp [List.replicate_succ, ihc ht]
            | del _ _ => cases ht
          simpa [List.length_take_of_le hi] using h (qs.take (i' + 1)) tr hv
        have hrep_pen : wfaPenalty tx to te (List.replicate (i' + 1) .ins) = to + te * (i' + 1) :=
          wfaPenalty_replicate_ins tx to te i'
        have hv_rep : ValidGlobalTrace (qs.take (i' + 1)) [] (List.replicate (i' + 1) .ins) := by
          simpa [List.length_take_of_le hi] using ValidGlobalTrace.empty_right_replicate (qs.take (i' + 1))
        have hend_rep : endsWithOp .ins (List.replicate (i' + 1) .ins) = true := by
          have hsn : List.replicate (i' + 1) EditOp.ins = List.replicate i' .ins ++ [.ins] :=
            List.replicate_succ'
          rw [hsn, endsWithOp_snoc]; rfl
        have henat_val : wfaGridENat qs ts tx to te i' 0 = to + te * (i' + 1) := by
          rw [← wfaGridH_succ_zero, wfaGridH_col0_closed]
          simp
        rw [henat_val]
        refine ⟨⟨List.replicate (i' + 1) .ins, ⟨hv_rep, hend_rep⟩, hrep_pen⟩, ?_⟩
        intro tr ⟨hv, _⟩; rw [huniq tr hv, hrep_pen]; exact Nat.le_refl _
      refine ⟨?_, ?_, ?_⟩
      · simp only [List.take_zero, wfaGridH_succ_zero]
        rcases hE_cur with ⟨⟨tr₀, ⟨hv₀, _⟩, hp₀⟩, hmin₀⟩
        refine ⟨⟨tr₀, hv₀, hp₀⟩, ?_⟩
        intro tr hv
        have hend : endsWithOp .ins tr = true := by
          have hv' := hv
          generalize hq1 : qs.take (i' + 1) = q1 at hv'
          generalize ht : ([] : List UInt8) = t0 at hv'
          rcases hv'.snocView with (_ | @⟨_, _, _, _, _, _, _⟩ | @⟨_, _, _, _, _, _, _⟩ | @⟨_, _, trSub, _, _⟩ | @⟨_, _, _, _, _⟩)
          · have hlen := congrArg List.length hq1; rw [List.length_take_of_le hi] at hlen; cases hlen
          · simp at ht
          · simp at ht
          · rw [endsWithOp_snoc]; rfl
          · simp at ht
        exact hmin₀ tr ⟨hv, hend⟩
      · simpa [List.take_zero, wfaGridE_succ_eq] using hE_cur
      · intro tr ⟨hv, hend⟩
        simp only [List.take_zero] at hv
        generalize hq1 : qs.take (i' + 1) = q1 at hv
        generalize ht : ([] : List UInt8) = t0 at hv
        rcases hv.snocView with (_ | _ | _ | @⟨_, _, trSub, _, _⟩ | _)
        · have hlen := congrArg List.length hq1; rw [List.length_take_of_le hi] at hlen; cases hlen
        · simp at ht
        · simp at ht
        · rw [endsWithOp_snoc] at hend; cases hend
        · simp at ht
    | succ j' ihj =>
      have hj_lt : j' < ts.length := by omega
      have ht_snoc : ts.take (j' + 1) = ts.take j' ++ [ts[j']'hj_lt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
      rcases ihi j' (by omega) (by omega) with ⟨hH_diag, _, _⟩
      rcases ihi (j' + 1) (by omega) hj with ⟨hH_up, hE_up, _⟩
      rcases ihj (by omega) with ⟨hH_left, _, hF_left⟩
      -- 1. Prove `E` optimality at `(i' + 1, j' + 1)`
      have hE_opt : IsMinWfaPen
          (fun tr => ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) tr ∧ endsWithOp .ins tr = true)
          tx to te (some (wfaGridENat qs ts tx to te i' (j' + 1))) := by
        rcases hH_up with ⟨⟨trHu, hvHu, hpHu⟩, hminHu⟩
        have hvOpen : ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) (trHu ++ [.ins]) := by
          rw [hq_snoc, ← List.append_nil (ts.take (j' + 1))]
          exact hvHu.append (.ins .nil)
        have hpOpen_le : wfaPenalty tx to te (trHu ++ [.ins]) ≤ wfaGridH qs ts tx to te i' (j' + 1) + (to + te) := by
          rw [wfaPenalty_snoc_ins, hpHu]
          cases endsWithOp .ins trHu <;> simp <;> omega
        unfold wfaGridENat
        cases hEu_eq : wfaGridE qs ts tx to te i' (j' + 1) with
        | none =>
          rw [hEu_eq] at hE_up
          have hno_ins : endsWithOp .ins trHu = false := by
            cases h : endsWithOp .ins trHu with
            | false => rfl
            | true => exact False.elim (hE_up trHu ⟨hvHu, h⟩)
          have hpOpen_eq : wfaPenalty tx to te (trHu ++ [.ins]) = wfaGridH qs ts tx to te i' (j' + 1) + (to + te) := by
            rw [wfaPenalty_snoc_ins, hpHu, hno_ins]; rfl
          refine ⟨⟨trHu ++ [.ins], ⟨hvOpen, by rw [endsWithOp_snoc]; rfl⟩, hpOpen_eq⟩, ?_⟩
          intro tr ⟨hv, hend⟩
          generalize hq1 : qs.take (i' + 1) = q1 at hv
          generalize ht1 : ts.take (j' + 1) = t1 at hv
          rcases hv.snocView with (_ | @⟨_, _, trSub, _, _, _, _⟩ | @⟨_, _, trSub, _, _, _, _⟩ | @⟨qSub, _, trSub, x, hvSub⟩ | @⟨_, _, trSub, _, _⟩)
          · simp [endsWithOp] at hend
          · rw [endsWithOp_snoc] at hend; cases hend
          · rw [endsWithOp_snoc] at hend; cases hend
          · rw [hq_snoc] at hq1; rcases snoc_inj hq1 with ⟨rfl, rfl⟩; subst ht1
            have hno_sub : endsWithOp .ins trSub = false := by
              cases h : endsWithOp .ins trSub with
              | false => rfl
              | true => exact False.elim (hE_up trSub ⟨hvSub, h⟩)
            have hlb := hminHu trSub hvSub
            rw [wfaPenalty_snoc_ins, hno_sub]; simp; omega
          · rw [endsWithOp_snoc] at hend; cases hend
        | some eu =>
          rw [hEu_eq] at hE_up
          rcases hE_up with ⟨⟨trEu, ⟨hvEu, hendEu⟩, hpEu⟩, hminEu⟩
          have hvExt : ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) (trEu ++ [.ins]) := by
            rw [hq_snoc, ← List.append_nil (ts.take (j' + 1))]
            exact hvEu.append (.ins .nil)
          have hpExt_eq : wfaPenalty tx to te (trEu ++ [.ins]) = eu + te := by
            rw [wfaPenalty_snoc_ins, hendEu, hpEu]; rfl
          dsimp only
          have hminAll : ∀ tr, ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) tr ∧ endsWithOp .ins tr = true →
              min (wfaGridH qs ts tx to te i' (j' + 1) + (to + te)) (eu + te) ≤ wfaPenalty tx to te tr := by
            intro tr ⟨hv, hend⟩
            generalize hq1 : qs.take (i' + 1) = q1 at hv
            generalize ht1 : ts.take (j' + 1) = t1 at hv
            rcases hv.snocView with (_ | _ | _ | @⟨qSub, _, trSub, x, hvSub⟩ | _)
            · simp [endsWithOp] at hend
            · rw [endsWithOp_snoc] at hend; cases hend
            · rw [endsWithOp_snoc] at hend; cases hend
            · rw [hq_snoc] at hq1; rcases snoc_inj hq1 with ⟨rfl, rfl⟩; subst ht1
              rw [wfaPenalty_snoc_ins]
              cases h : endsWithOp .ins trSub with
              | false => have := hminHu trSub hvSub; simp; omega
              | true => have := hminEu trSub ⟨hvSub, h⟩; simp; omega
            · rw [endsWithOp_snoc] at hend; cases hend
          by_cases hcmp : wfaGridH qs ts tx to te i' (j' + 1) + (to + te) ≤ eu + te
          · have hge := hminAll (trHu ++ [.ins]) ⟨hvOpen, by rw [endsWithOp_snoc]; rfl⟩
            refine ⟨⟨trHu ++ [.ins], ⟨hvOpen, by rw [endsWithOp_snoc]; rfl⟩, by omega⟩, hminAll⟩
          · refine ⟨⟨trEu ++ [.ins], ⟨hvExt, by rw [endsWithOp_snoc]; rfl⟩, by omega⟩, hminAll⟩
      -- 2. Prove `F` optimality at `(i' + 1, j' + 1)`
      have hF_opt : IsMinWfaPen
          (fun tr => ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) tr ∧ endsWithOp .del tr = true)
          tx to te (some (wfaGridFNat qs ts tx to te (i' + 1) j')) := by
        rcases hH_left with ⟨⟨trHl, hvHl, hpHl⟩, hminHl⟩
        have hvOpen : ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) (trHl ++ [.del]) := by
          rw [ht_snoc, ← List.append_nil (qs.take (i' + 1))]
          exact hvHl.append (.del .nil)
        have hpOpen_le : wfaPenalty tx to te (trHl ++ [.del]) ≤ wfaGridH qs ts tx to te (i' + 1) j' + (to + te) := by
          rw [wfaPenalty_snoc_del, hpHl]
          cases endsWithOp .del trHl <;> simp <;> omega
        unfold wfaGridFNat
        cases hFl_eq : wfaGridF qs ts tx to te (i' + 1) j' with
        | none =>
          rw [hFl_eq] at hF_left
          have hno_del : endsWithOp .del trHl = false := by
            cases h : endsWithOp .del trHl with
            | false => rfl
            | true => exact False.elim (hF_left trHl ⟨hvHl, h⟩)
          have hpOpen_eq : wfaPenalty tx to te (trHl ++ [.del]) = wfaGridH qs ts tx to te (i' + 1) j' + (to + te) := by
            rw [wfaPenalty_snoc_del, hpHl, hno_del]; rfl
          refine ⟨⟨trHl ++ [.del], ⟨hvOpen, by rw [endsWithOp_snoc]; rfl⟩, hpOpen_eq⟩, ?_⟩
          intro tr ⟨hv, hend⟩
          generalize hq1 : qs.take (i' + 1) = q1 at hv
          generalize ht1 : ts.take (j' + 1) = t1 at hv
          rcases hv.snocView with (_ | _ | _ | _ | @⟨_, tSub, trSub, y, hvSub⟩)
          · simp [endsWithOp] at hend
          · rw [endsWithOp_snoc] at hend; cases hend
          · rw [endsWithOp_snoc] at hend; cases hend
          · rw [endsWithOp_snoc] at hend; cases hend
          · rw [ht_snoc] at ht1; rcases snoc_inj ht1 with ⟨rfl, rfl⟩; subst hq1
            have hno_sub : endsWithOp .del trSub = false := by
              cases h : endsWithOp .del trSub with
              | false => rfl
              | true => exact False.elim (hF_left trSub ⟨hvSub, h⟩)
            have hlb := hminHl trSub hvSub
            rw [wfaPenalty_snoc_del, hno_sub]; simp; omega
        | some fl =>
          rw [hFl_eq] at hF_left
          rcases hF_left with ⟨⟨trFl, ⟨hvFl, hendFl⟩, hpFl⟩, hminFl⟩
          have hvExt : ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) (trFl ++ [.del]) := by
            rw [ht_snoc, ← List.append_nil (qs.take (i' + 1))]
            exact hvFl.append (.del .nil)
          have hpExt_eq : wfaPenalty tx to te (trFl ++ [.del]) = fl + te := by
            rw [wfaPenalty_snoc_del, hendFl, hpFl]; rfl
          dsimp only
          have hminAll : ∀ tr, ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) tr ∧ endsWithOp .del tr = true →
              min (wfaGridH qs ts tx to te (i' + 1) j' + (to + te)) (fl + te) ≤ wfaPenalty tx to te tr := by
            intro tr ⟨hv, hend⟩
            generalize hq1 : qs.take (i' + 1) = q1 at hv
            generalize ht1 : ts.take (j' + 1) = t1 at hv
            rcases hv.snocView with (_ | _ | _ | _ | @⟨_, tSub, trSub, y, hvSub⟩)
            · simp [endsWithOp] at hend
            · rw [endsWithOp_snoc] at hend; cases hend
            · rw [endsWithOp_snoc] at hend; cases hend
            · rw [endsWithOp_snoc] at hend; cases hend
            · rw [ht_snoc] at ht1; rcases snoc_inj ht1 with ⟨rfl, rfl⟩; subst hq1
              rw [wfaPenalty_snoc_del]
              cases h : endsWithOp .del trSub with
              | false => have := hminHl trSub hvSub; simp; omega
              | true => have := hminFl trSub ⟨hvSub, h⟩; simp; omega
          by_cases hcmp : wfaGridH qs ts tx to te (i' + 1) j' + (to + te) ≤ fl + te
          · have hge := hminAll (trHl ++ [.del]) ⟨hvOpen, by rw [endsWithOp_snoc]; rfl⟩
            refine ⟨⟨trHl ++ [.del], ⟨hvOpen, by rw [endsWithOp_snoc]; rfl⟩, by omega⟩, hminAll⟩
          · refine ⟨⟨trFl ++ [.del], ⟨hvExt, by rw [endsWithOp_snoc]; rfl⟩, by omega⟩, hminAll⟩
      -- 3. Combine diagonal, `E`, and `F` for `H` at `(i' + 1, j' + 1)`
      have hE_cell : IsMinWfaPen
          (fun tr => ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) tr ∧ endsWithOp .ins tr = true)
          tx to te (wfaGridE qs ts tx to te (i' + 1) (j' + 1)) := by
        simpa [wfaGridE_succ_eq] using hE_opt
      have hF_cell : IsMinWfaPen
          (fun tr => ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) tr ∧ endsWithOp .del tr = true)
          tx to te (wfaGridF qs ts tx to te (i' + 1) (j' + 1)) := by
        simpa [wfaGridF_succ_succ] using hF_opt
      rcases hH_diag with ⟨⟨trHd, hvHd, hpHd⟩, hminHd⟩
      rcases hE_opt with ⟨⟨trE, ⟨hvE, _⟩, hpE⟩, hminE⟩
      rcases hF_opt with ⟨⟨trF, ⟨hvF, _⟩, hpF⟩, hminF⟩
      have hvm_eq : virtualMatch qs ts i' j' = (qs[i']'hi_lt == ts[j']'hj_lt) := by
        unfold virtualMatch; simp [hi_lt, hj_lt]
      have hDiagWitness : ∃ trD, ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) trD ∧
          wfaPenalty tx to te trD =
            wfaGridH qs ts tx to te i' j' + (if virtualMatch qs ts i' j' then 0 else tx) := by
        rw [hvm_eq]
        by_cases hxy : qs[i']'hi_lt = ts[j']'hj_lt
        · refine ⟨trHd ++ [.eq], ?_, ?_⟩
          · rw [hq_snoc, ht_snoc]; exact hvHd.append (.eq hxy .nil)
          · rw [wfaPenalty_snoc_eq, hpHd]; simp [hxy]
        · refine ⟨trHd ++ [.diff], ?_, ?_⟩
          · rw [hq_snoc, ht_snoc]; exact hvHd.append (.diff hxy .nil)
          · rw [wfaPenalty_snoc_diff, hpHd]; simp [beq_false_of_ne hxy]
      rcases hDiagWitness with ⟨trD, hvD, hpD⟩
      refine ⟨?_, hE_cell, hF_cell⟩
      rw [wfaGridH_succ_succ]
      have hminAllH : ∀ tr, ValidGlobalTrace (qs.take (i' + 1)) (ts.take (j' + 1)) tr →
          min (wfaGridH qs ts tx to te i' j' + (if virtualMatch qs ts i' j' then 0 else tx))
              (min (wfaGridENat qs ts tx to te i' (j' + 1))
                   (wfaGridFNat qs ts tx to te (i' + 1) j')) ≤ wfaPenalty tx to te tr := by
        intro tr hv
        generalize hq1 : qs.take (i' + 1) = q1 at hv
        generalize ht1 : ts.take (j' + 1) = t1 at hv
        rcases hv.snocView with
          (_ | @⟨qSub, tSub, trSub, x, y, hxy, hvSub⟩ |
               @⟨qSub, tSub, trSub, x, y, hxy, hvSub⟩ |
               @⟨qSub, _, trSub, x, hvSub⟩ |
               @⟨_, tSub, trSub, y, hvSub⟩)
        · have hlen := congrArg List.length hq1; rw [List.length_take_of_le hi] at hlen; cases hlen
        · rw [hq_snoc] at hq1; rw [ht_snoc] at ht1
          rcases snoc_inj hq1 with ⟨rfl, rfl⟩; rcases snoc_inj ht1 with ⟨rfl, rfl⟩
          have hlb := hminHd trSub hvSub
          rw [wfaPenalty_snoc_eq, hvm_eq]; simp [hxy]; omega
        · rw [hq_snoc] at hq1; rw [ht_snoc] at ht1
          rcases snoc_inj hq1 with ⟨rfl, rfl⟩; rcases snoc_inj ht1 with ⟨rfl, rfl⟩
          have hlb := hminHd trSub hvSub
          rw [wfaPenalty_snoc_diff, hvm_eq]; simp [beq_false_of_ne hxy]; omega
        · rw [← hq1, ← ht1] at hv
          have hlb := hminE (trSub ++ [.ins]) ⟨hv, by rw [endsWithOp_snoc]; rfl⟩
          omega
        · rw [← hq1, ← ht1] at hv
          have hlb := hminF (trSub ++ [.del]) ⟨hv, by rw [endsWithOp_snoc]; rfl⟩
          omega
      let vD := wfaGridH qs ts tx to te i' j' + (if virtualMatch qs ts i' j' then 0 else tx)
      let vE := wfaGridENat qs ts tx to te i' (j' + 1)
      let vF := wfaGridFNat qs ts tx to te (i' + 1) j'
      have hcases : min vD (min vE vF) = vD ∨
                    min vD (min vE vF) = vE ∨
                    min vD (min vE vF) = vF := by omega
      rcases hcases with h1 | h2 | h3
      · exact ⟨⟨trD, hvD, by dsimp only [vD, vE, vF] at h1; omega⟩, hminAllH⟩
      · exact ⟨⟨trE, hvE, by dsimp only [vD, vE, vF] at h2; omega⟩, hminAllH⟩
      · exact ⟨⟨trF, hvF, by dsimp only [vD, vE, vF] at h3; omega⟩, hminAllH⟩

/-- Exact refinement theorem: `wfaGridH qs ts tx to te qs.length ts.length` equals the minimum
    `wfaPenalty tx to te` over all `ValidGlobalTrace qs ts`. -/
theorem wfaGridH_isOptimalPenalty (qs ts : List UInt8) (tx to te : Nat) :
    IsMinWfaPen (ValidGlobalTrace qs ts) tx to te
      (some (wfaGridH qs ts tx to te qs.length ts.length)) := by
  have h := (wfaGrid_cell_optimal qs ts tx to te qs.length ts.length (Nat.le_refl _) (Nat.le_refl _)).1
  simpa [List.take_length] using h

/-! ## 4. Exact 3-State Wavefront (`wfStateAt`) Soundness, Completeness & First-Arrival Theorem -/

abbrev WfOff := Option Nat

namespace WfOff

def inc : WfOff → WfOff
  | none   => none
  | some j => some (j + 1)

def max : WfOff → WfOff → WfOff
  | none, y        => y
  | x, none        => x
  | some a, some b => some (Max.max a b)

end WfOff

def wfExtendLoop (qs ts : List UInt8) (k : Int) (j : Nat) : Nat :=
  if 0 ≤ Int.ofNat j - k then
    let i := (Int.ofNat j - k).toNat
    if hi : i < qs.length then
      if hj : j < ts.length then
        if qs[i]'hi == ts[j]'hj then
          wfExtendLoop qs ts k (j + 1)
        else
          j
      else
        j
    else
      j
  else
    j
termination_by ts.length - j

theorem wfExtendLoop_ge (qs ts : List UInt8) (k : Int) (j : Nat) :
    j ≤ wfExtendLoop qs ts k j := by
  induction hrem : ts.length - j generalizing j with
  | zero =>
    have hn : ¬(j < ts.length) := by omega
    unfold wfExtendLoop
    dsimp only
    by_cases hnn : 0 ≤ Int.ofNat j - k
    · simp only [hnn, ↓reduceIte]
      by_cases hi : (Int.ofNat j - k).toNat < qs.length
      · simp only [hi, hn, ↓reduceDIte]; exact Nat.le_refl _
      · simp only [hi, ↓reduceDIte]; exact Nat.le_refl _
    · simp only [hnn, ↓reduceIte]; exact Nat.le_refl _
  | succ r ih =>
    unfold wfExtendLoop
    dsimp only
    by_cases hnn : 0 ≤ Int.ofNat j - k
    · simp only [hnn, ↓reduceIte]
      by_cases hi : (Int.ofNat j - k).toNat < qs.length
      · simp only [hi, ↓reduceDIte]
        by_cases hj : j < ts.length
        · simp only [hj, ↓reduceDIte]
          by_cases hq : (qs[(Int.ofNat j - k).toNat]'hi == ts[j]'hj) = true
          · simp only [hq, ↓reduceIte]
            have hrec := ih (j + 1) (by omega)
            omega
          · have hqf : (qs[(Int.ofNat j - k).toNat]'hi == ts[j]'hj) = false :=
              Bool.eq_false_iff.mpr hq
            simp only [hqf, Bool.false_eq_true, ↓reduceIte]; exact Nat.le_refl _
        · simp only [hj, ↓reduceDIte]; exact Nat.le_refl _
      · simp only [hi, ↓reduceDIte]; exact Nat.le_refl _
    · simp only [hnn, ↓reduceIte]; exact Nat.le_refl _

theorem wfExtendLoop_stops_mismatch (qs ts : List UInt8) (k : Int) (j : Nat)
    (hNonNeg : 0 ≤ Int.ofNat j - k) :
    let jEnd := wfExtendLoop qs ts k j
    virtualMatch qs ts (Int.ofNat jEnd - k).toNat jEnd = false := by
  induction hrem : ts.length - j generalizing j with
  | zero =>
    have hn : ¬(j < ts.length) := by omega
    have heq : wfExtendLoop qs ts k j = j := by
      unfold wfExtendLoop; dsimp only; simp only [hNonNeg, ↓reduceIte]
      by_cases hi : (Int.ofNat j - k).toNat < qs.length
      · simp only [hi, hn, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
    dsimp only; rw [heq]; unfold virtualMatch
    by_cases hi : (Int.ofNat j - k).toNat < qs.length
    · simp only [hi, hn, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
  | succ r ih =>
    unfold wfExtendLoop; dsimp only; simp only [hNonNeg, ↓reduceIte]
    by_cases hi : (Int.ofNat j - k).toNat < qs.length
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j < ts.length
      · simp only [hj, ↓reduceDIte]
        by_cases hq : (qs[(Int.ofNat j - k).toNat]'hi == ts[j]'hj) = true
        · simp only [hq, ↓reduceIte]
          exact ih (j + 1) (by simp only [Int.ofNat_eq_natCast] at hNonNeg ⊢; omega) (by omega)
        · have hqf : (qs[(Int.ofNat j - k).toNat]'hi == ts[j]'hj) = false :=
            Bool.eq_false_iff.mpr hq
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]
          unfold virtualMatch; simp only [hi, hj, ↓reduceDIte]; exact hqf
      · simp only [hj, ↓reduceDIte]
        unfold virtualMatch; simp only [hi, hj, ↓reduceDIte]
    · simp only [hi, ↓reduceDIte]
      unfold virtualMatch; simp only [hi, ↓reduceDIte]

theorem wfExtendLoop_preserves_H_bound (qs ts : List UInt8) (tx to te s : Nat) (k : Int) (j : Nat)
    (hNonNeg : 0 ≤ Int.ofNat j - k)
    (hH : wfaGridH qs ts tx to te (Int.ofNat j - k).toNat j ≤ s) :
    let jEnd := wfExtendLoop qs ts k j
    0 ≤ Int.ofNat jEnd - k ∧
    wfaGridH qs ts tx to te (Int.ofNat jEnd - k).toNat jEnd ≤ s := by
  induction hrem : ts.length - j generalizing j with
  | zero =>
    have hn : ¬(j < ts.length) := by omega
    have heq : wfExtendLoop qs ts k j = j := by
      unfold wfExtendLoop; dsimp only; simp only [hNonNeg, ↓reduceIte]
      by_cases hi : (Int.ofNat j - k).toNat < qs.length
      · simp only [hi, hn, ↓reduceDIte]
      · simp only [hi, ↓reduceDIte]
    dsimp only; rw [heq]; exact ⟨hNonNeg, hH⟩
  | succ r ih =>
    unfold wfExtendLoop; dsimp only; simp only [hNonNeg, ↓reduceIte]
    by_cases hi : (Int.ofNat j - k).toNat < qs.length
    · simp only [hi, ↓reduceDIte]
      by_cases hj : j < ts.length
      · simp only [hj, ↓reduceDIte]
        by_cases hq : (qs[(Int.ofNat j - k).toNat]'hi == ts[j]'hj) = true
        · simp only [hq, ↓reduceIte]
          let iCur := (Int.ofNat j - k).toNat
          have hvm : virtualMatch qs ts iCur j = true := by
            unfold virtualMatch; dsimp only [iCur]; simp only [hi, hj, ↓reduceDIte]; exact hq
          have hInext : (Int.ofNat (j + 1) - k).toNat = iCur + 1 := by
            dsimp only [iCur]; simp only [Int.ofNat_eq_natCast] at hNonNeg ⊢; omega
          have hStep : wfaGridH qs ts tx to te (iCur + 1) (j + 1) ≤ s := by
            rw [wfaGridH_succ_succ]; simp only [hvm, ↓reduceIte, Nat.add_zero]
            dsimp only [iCur] at *; omega
          exact ih (j + 1)
            (by simp only [Int.ofNat_eq_natCast] at hNonNeg ⊢; omega)
            (by rw [hInext]; exact hStep)
            (by omega)
        · have hqf : (qs[(Int.ofNat j - k).toNat]'hi == ts[j]'hj) = false :=
            Bool.eq_false_iff.mpr hq
          simp only [hqf, Bool.false_eq_true, ↓reduceIte]; exact ⟨hNonNeg, hH⟩
      · simp only [hj, ↓reduceDIte]; exact ⟨hNonNeg, hH⟩
    · simp only [hi, ↓reduceDIte]; exact ⟨hNonNeg, hH⟩

/-- Single-step simultaneous 3-state Wavefront update `(M[sc, k], I[sc, k], D[sc, k])`. -/
def wfStepAt (qs ts : List UInt8) (tx to te : Nat)
    (prev : Nat → Int → WfOff × WfOff × WfOff) (sc : Nat) (k : Int) :
    WfOff × WfOff × WfOff :=
  let iOpen : WfOff :=
    if sc ≥ to + te then (prev (sc - (to + te)) (k + 1)).1 else none
  let iExt : WfOff :=
    if sc ≥ te then (prev (sc - te) (k + 1)).2.1 else none
  let iv_raw := WfOff.max iOpen iExt
  let iv : WfOff := match iv_raw with
    | none   => none
    | some j => if 1 ≤ Int.ofNat j - k then some j else none
  let dOpen : WfOff :=
    if sc ≥ to + te then WfOff.inc (prev (sc - (to + te)) (k - 1)).1 else none
  let dExt : WfOff :=
    if sc ≥ te then WfOff.inc (prev (sc - te) (k - 1)).2.2 else none
  let dv_raw := WfOff.max dOpen dExt
  let dv : WfOff := match dv_raw with
    | none   => none
    | some j => if 0 ≤ Int.ofNat j - k ∧ 1 ≤ j then some j else none
  let mSub : WfOff :=
    if sc ≥ tx then WfOff.inc (prev (sc - tx) k).1 else none
  let m0 := WfOff.max mSub (WfOff.max iv dv)
  let mv : WfOff :=
    match m0 with
    | none    => none
    | some j0 =>
      if 0 ≤ Int.ofNat j0 - k then
        some (wfExtendLoop qs ts k j0)
      else
        none
  (mv, iv, dv)

/-- Structural wavefront history table up to penalty `n`. -/
def wfHist (qs ts : List UInt8) (tx to te : Nat) :
    Nat → (Nat → Int → WfOff × WfOff × WfOff)
  | 0 => fun _ k =>
    if k == 0 then
      (some (wfExtendLoop qs ts 0 0), none, none)
    else
      (none, none, none)
  | n + 1 =>
    let prev := wfHist qs ts tx to te n
    fun r k => if r ≤ n then prev r k else wfStepAt qs ts tx to te prev (n + 1) k

/-- Simultaneous 3-state Wavefront `(M[s, k], I[s, k], D[s, k])` for `tx ≥ 1` and `te ≥ 1`. -/
def wfStateAt (qs ts : List UInt8) (tx to te : Nat) (_htx : 1 ≤ tx) (_hte : 1 ≤ te)
    (s : Nat) (k : Int) : WfOff × WfOff × WfOff :=
  wfHist qs ts tx to te s s k

theorem wfStateAt_zero (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te)
    (k : Int) :
    wfStateAt qs ts tx to te htx hte 0 k =
      if k == 0 then (some (wfExtendLoop qs ts 0 0), none, none) else (none, none, none) :=
  rfl

private theorem wfHist_eq_of_le (qs ts : List UInt8) (tx to te n r : Nat) (k : Int) (hr : r ≤ n) :
    wfHist qs ts tx to te n r k = wfHist qs ts tx to te r r k := by
  induction n with
  | zero =>
    have hr0 : r = 0 := by omega
    subst hr0; rfl
  | succ n' ih =>
    by_cases hr' : r ≤ n'
    · simp only [wfHist, hr', ↓reduceIte]
      exact ih hr'
    · have hreq : r = n' + 1 := by omega
      subst hreq
      simp only [wfHist, hr', ↓reduceIte]

theorem wfStateAt_succ (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te)
    (s : Nat) (k : Int) :
    wfStateAt qs ts tx to te htx hte (s + 1) k =
      wfStepAt qs ts tx to te (wfStateAt qs ts tx to te htx hte) (s + 1) k := by
  unfold wfStateAt
  have hnle : ¬(s + 1 ≤ s) := by omega
  simp only [wfHist, hnle, ↓reduceIte]
  unfold wfStepAt
  have h1 : (if s + 1 ≥ to + te then (wfHist qs ts tx to te s (s + 1 - (to + te)) (k + 1)).1 else none) =
      (if s + 1 ≥ to + te then (wfHist qs ts tx to te (s + 1 - (to + te)) (s + 1 - (to + te)) (k + 1)).1 else none) := by
    by_cases h : s + 1 ≥ to + te
    · simp only [h, ↓reduceIte]; rw [wfHist_eq_of_le _ _ _ _ _ _ _ _ (by omega)]
    · simp [h]
  have h2 : (if s + 1 ≥ te then (wfHist qs ts tx to te s (s + 1 - te) (k + 1)).2.1 else none) =
      (if s + 1 ≥ te then (wfHist qs ts tx to te (s + 1 - te) (s + 1 - te) (k + 1)).2.1 else none) := by
    by_cases h : s + 1 ≥ te
    · simp only [h, ↓reduceIte]; rw [wfHist_eq_of_le _ _ _ _ _ _ _ _ (by omega)]
    · simp [h]
  have h3 : (if s + 1 ≥ to + te then WfOff.inc (wfHist qs ts tx to te s (s + 1 - (to + te)) (k - 1)).1 else none) =
      (if s + 1 ≥ to + te then WfOff.inc (wfHist qs ts tx to te (s + 1 - (to + te)) (s + 1 - (to + te)) (k - 1)).1 else none) := by
    by_cases h : s + 1 ≥ to + te
    · simp only [h, ↓reduceIte]; rw [wfHist_eq_of_le _ _ _ _ _ _ _ _ (by omega)]
    · simp [h]
  have h4 : (if s + 1 ≥ te then WfOff.inc (wfHist qs ts tx to te s (s + 1 - te) (k - 1)).2.2 else none) =
      (if s + 1 ≥ te then WfOff.inc (wfHist qs ts tx to te (s + 1 - te) (s + 1 - te) (k - 1)).2.2 else none) := by
    by_cases h : s + 1 ≥ te
    · simp only [h, ↓reduceIte]; rw [wfHist_eq_of_le _ _ _ _ _ _ _ _ (by omega)]
    · simp [h]
  have h5 : (if s + 1 ≥ tx then WfOff.inc (wfHist qs ts tx to te s (s + 1 - tx) k).1 else none) =
      (if s + 1 ≥ tx then WfOff.inc (wfHist qs ts tx to te (s + 1 - tx) (s + 1 - tx) k).1 else none) := by
    by_cases h : s + 1 ≥ tx
    · simp only [h, ↓reduceIte]; rw [wfHist_eq_of_le _ _ _ _ _ _ _ _ (by omega)]
    · simp [h]
  dsimp only
  rw [h1, h2, h3, h4, h5]

private theorem wfStateAt_succ_I (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te)
    (s : Nat) (k : Int) :
    (wfStateAt qs ts tx to te htx hte (s + 1) k).2.1 =
      (let iOpen := if s + 1 ≥ to + te then (wfStateAt qs ts tx to te htx hte (s + 1 - (to + te)) (k + 1)).1 else none
       let iExt := if s + 1 ≥ te then (wfStateAt qs ts tx to te htx hte (s + 1 - te) (k + 1)).2.1 else none
       match WfOff.max iOpen iExt with
       | none => none
       | some jr => if 1 ≤ Int.ofNat jr - k then some jr else none) := by
  simp only [wfStateAt_succ, wfStepAt]

private theorem wfStateAt_succ_D (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te)
    (s : Nat) (k : Int) :
    (wfStateAt qs ts tx to te htx hte (s + 1) k).2.2 =
      (let dOpen := if s + 1 ≥ to + te then WfOff.inc (wfStateAt qs ts tx to te htx hte (s + 1 - (to + te)) (k - 1)).1 else none
       let dExt := if s + 1 ≥ te then WfOff.inc (wfStateAt qs ts tx to te htx hte (s + 1 - te) (k - 1)).2.2 else none
       match WfOff.max dOpen dExt with
       | none => none
       | some jr => if 0 ≤ Int.ofNat jr - k ∧ 1 ≤ jr then some jr else none) := by
  simp only [wfStateAt_succ, wfStepAt]

theorem wfStateAt_succ_M (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te)
    (s : Nat) (k : Int) :
    (wfStateAt qs ts tx to te htx hte (s + 1) k).1 =
      (let iv := (wfStateAt qs ts tx to te htx hte (s + 1) k).2.1
       let dv := (wfStateAt qs ts tx to te htx hte (s + 1) k).2.2
       let mSub := if s + 1 ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s + 1 - tx) k).1 else none
       match WfOff.max mSub (WfOff.max iv dv) with
       | none => none
       | some j0 => if 0 ≤ Int.ofNat j0 - k then some (wfExtendLoop qs ts k j0) else none) := by
  simp only [wfStateAt_succ, wfStepAt]

private theorem wfMax_eq_some_iff {a b : WfOff} {j : Nat} :
    WfOff.max a b = some j →
    a = some j ∨ b = some j := by
  cases a with
  | none => intro h; exact Or.inr h
  | some ja =>
    cases b with
    | none => intro h; exact Or.inl h
    | some jb =>
      simp only [WfOff.max, Option.some.injEq]
      intro h
      by_cases hab : ja ≤ jb
      · right; congr 1; omega
      · left; congr 1; omega

/-- **Wavefront Soundness Theorem (`wfStateAt_sound`)**:
    Every offset reached by `(M[s, k], I[s, k], D[s, k])` has exact grid penalty `≤ s`. -/
theorem wfStateAt_sound (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te) :
    ∀ (s : Nat) (k : Int),
      (∀ j, (wfStateAt qs ts tx to te htx hte s k).1 = some j →
        0 ≤ Int.ofNat j - k ∧ wfaGridH qs ts tx to te (Int.ofNat j - k).toNat j ≤ s) ∧
      (∀ j, (wfStateAt qs ts tx to te htx hte s k).2.1 = some j →
        1 ≤ Int.ofNat j - k ∧ wfaGridENat qs ts tx to te ((Int.ofNat j - k).toNat - 1) j ≤ s) ∧
      (∀ j, (wfStateAt qs ts tx to te htx hte s k).2.2 = some j →
        0 ≤ Int.ofNat j - k ∧ 1 ≤ j ∧ wfaGridFNat qs ts tx to te (Int.ofNat j - k).toNat (j - 1) ≤ s) := by
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro k
    cases s with
    | zero =>
      rw [wfStateAt_zero]
      by_cases hk0 : (k == 0) = true
      · have hkeq : k = 0 := beq_iff_eq.mp hk0
        subst hkeq
        refine ⟨?_, fun _ h => by simp at h, fun _ h => by simp at h⟩
        intro j hj
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hj
        subst hj
        exact wfExtendLoop_preserves_H_bound qs ts tx to te 0 0 0 (by simp) (by simp)
      · simp [hk0]
    | succ s' =>
      let sc := s' + 1
      -- Prove I soundness first, then D soundness, then M soundness
      have hISound : ∀ j, (wfStateAt qs ts tx to te htx hte (s' + 1) k).2.1 = some j →
          1 ≤ Int.ofNat j - k ∧ wfaGridENat qs ts tx to te ((Int.ofNat j - k).toNat - 1) j ≤ s' + 1 := by
        intro j hEq
        rw [wfStateAt_succ_I] at hEq
        dsimp only at hEq
        revert hEq
        generalize hraw :
          WfOff.max
            (if s' + 1 ≥ to + te then (wfStateAt qs ts tx to te htx hte (s' + 1 - (to + te)) (k + 1)).1 else none)
            (if s' + 1 ≥ te then (wfStateAt qs ts tx to te htx hte (s' + 1 - te) (k + 1)).2.1 else none) = iv_raw
        cases iv_raw with
        | none => intro h; cases h
        | some j' =>
          simp only
          split
          · rename_i hge1
            simp only [Option.some.injEq]
            intro hjj'; subst j'
            refine ⟨hge1, ?_⟩
            rcases wfMax_eq_some_iff hraw with hOpen | hExt
            · by_cases hge_oe : s' + 1 ≥ to + te
              · simp only [hge_oe, ↓reduceIte] at hOpen
                rcases (ih (s' + 1 - (to + te)) (by omega) (k + 1)).1 j hOpen with ⟨hnn, hHprev⟩
                have hidx : (Int.ofNat j - (k + 1)).toNat = (Int.ofNat j - k).toNat - 1 := by
                  simp only [Int.ofNat_eq_natCast] at hge1 hnn ⊢; omega
                rw [hidx] at hHprev
                unfold wfaGridENat
                cases wfaGridE qs ts tx to te ((Int.ofNat j - k).toNat - 1) j <;> dsimp only <;> omega
              · simp [hge_oe] at hOpen
            · by_cases hge_e : s' + 1 ≥ te
              · simp only [hge_e, ↓reduceIte] at hExt
                rcases (ih (s' + 1 - te) (by omega) (k + 1)).2.1 j hExt with ⟨hge_p, hEprev⟩
                have hidx : (Int.ofNat j - (k + 1)).toNat = (Int.ofNat j - k).toNat - 1 := by
                  simp only [Int.ofNat_eq_natCast] at hge1 hge_p ⊢; omega
                cases hIp : (Int.ofNat j - (k + 1)).toNat with
                | zero => simp only [Int.ofNat_eq_natCast] at hge_p hIp; omega
                | succ ip =>
                  have hip_eq : (Int.ofNat j - k).toNat - 1 = ip + 1 := by omega
                  rw [hIp, Nat.add_sub_cancel] at hEprev
                  rw [hip_eq, wfaGridENat_succ]
                  omega
              · simp [hge_e] at hExt
          · intro h; cases h
      have hDSound : ∀ j, (wfStateAt qs ts tx to te htx hte (s' + 1) k).2.2 = some j →
          0 ≤ Int.ofNat j - k ∧ 1 ≤ j ∧ wfaGridFNat qs ts tx to te (Int.ofNat j - k).toNat (j - 1) ≤ s' + 1 := by
        intro j hEq
        rw [wfStateAt_succ_D] at hEq
        dsimp only at hEq
        revert hEq
        generalize hraw :
          WfOff.max
            (if s' + 1 ≥ to + te then WfOff.inc (wfStateAt qs ts tx to te htx hte (s' + 1 - (to + te)) (k - 1)).1 else none)
            (if s' + 1 ≥ te then WfOff.inc (wfStateAt qs ts tx to te htx hte (s' + 1 - te) (k - 1)).2.2 else none) = dv_raw
        cases dv_raw with
        | none => intro h; cases h
        | some j' =>
          simp only
          split
          · rename_i hcond
            simp only [Option.some.injEq]
            intro hjj'; subst j'
            rcases hcond with ⟨hnn, hj1⟩
            refine ⟨hnn, hj1, ?_⟩
            rcases wfMax_eq_some_iff hraw with hOpen | hExt
            · by_cases hge_oe : s' + 1 ≥ to + te
              · simp only [hge_oe, ↓reduceIte] at hOpen
                cases hm : (wfStateAt qs ts tx to te htx hte (s' + 1 - (to + te)) (k - 1)).1 with
                | none => rw [hm] at hOpen; cases hOpen
                | some jp =>
                  rw [hm] at hOpen; simp only [WfOff.inc, Option.some.injEq] at hOpen
                  have hjp_eq : jp = j - 1 := by omega
                  subst hjp_eq
                  rcases (ih (s' + 1 - (to + te)) (by omega) (k - 1)).1 (j - 1) hm with ⟨hnn_p, hHprev⟩
                  have hidx : (Int.ofNat (j - 1) - (k - 1)).toNat = (Int.ofNat j - k).toNat := by
                    simp only [Int.ofNat_eq_natCast] at hnn hj1 hnn_p ⊢; omega
                  rw [hidx] at hHprev
                  unfold wfaGridFNat
                  cases wfaGridF qs ts tx to te (Int.ofNat j - k).toNat (j - 1) <;> dsimp only <;> omega
              · simp [hge_oe] at hOpen
            · by_cases hge_e : s' + 1 ≥ te
              · simp only [hge_e, ↓reduceIte] at hExt
                cases hd : (wfStateAt qs ts tx to te htx hte (s' + 1 - te) (k - 1)).2.2 with
                | none => rw [hd] at hExt; cases hExt
                | some jp =>
                  rw [hd] at hExt; simp only [WfOff.inc, Option.some.injEq] at hExt
                  have hjp_eq : jp = j - 1 := by omega
                  subst hjp_eq
                  rcases (ih (s' + 1 - te) (by omega) (k - 1)).2.2 (j - 1) hd with ⟨hnn_p, hj1_p, hFprev⟩
                  have hidx : (Int.ofNat (j - 1) - (k - 1)).toNat = (Int.ofNat j - k).toNat := by
                    simp only [Int.ofNat_eq_natCast] at hnn hj1 hnn_p ⊢; omega
                  rw [hidx] at hFprev
                  have hsub2 : j - 1 - 1 = j - 2 := by omega
                  rw [hsub2] at hFprev
                  have hjp_succ : j - 1 = (j - 2) + 1 := by omega
                  rw [hjp_succ, wfaGridFNat_succ_col]
                  omega
              · simp [hge_e] at hExt
          · intro h; cases h
      refine ⟨?_, hISound, hDSound⟩
      intro j hEq
      have hM0_sound : ∀ j0,
          (let iv := (wfStateAt qs ts tx to te htx hte (s' + 1) k).2.1
           let dv := (wfStateAt qs ts tx to te htx hte (s' + 1) k).2.2
           let mSub := if s' + 1 ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s' + 1 - tx) k).1 else none
           WfOff.max mSub (WfOff.max iv dv)) = some j0 →
          0 ≤ Int.ofNat j0 - k →
          wfaGridH qs ts tx to te (Int.ofNat j0 - k).toNat j0 ≤ s' + 1 := by
        intro j0 hm0 hnn0
        rcases wfMax_eq_some_iff hm0 with hSub | hID
        · by_cases hge_x : s' + 1 ≥ tx
          · simp only [hge_x, ↓reduceIte] at hSub
            cases hm : (wfStateAt qs ts tx to te htx hte (s' + 1 - tx) k).1 with
            | none => rw [hm] at hSub; cases hSub
            | some jp =>
              rw [hm] at hSub; simp only [WfOff.inc, Option.some.injEq] at hSub
              subst hSub
              rcases (ih (s' + 1 - tx) (by omega) k).1 jp hm with ⟨hnn_p, hHprev⟩
              have hidx : (Int.ofNat (jp + 1) - k).toNat = (Int.ofNat jp - k).toNat + 1 := by
                simp only [Int.ofNat_eq_natCast] at hnn_p ⊢; omega
              rw [hidx, wfaGridH_succ_succ]
              cases virtualMatch qs ts (Int.ofNat jp - k).toNat jp <;>
                simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
          · simp [hge_x] at hSub
        · rcases wfMax_eq_some_iff hID with hI | hD
          · rcases hISound j0 hI with ⟨hge1, hEbnd⟩
            have hi_pos : ∃ i', (Int.ofNat j0 - k).toNat = i' + 1 := by
              refine ⟨(Int.ofNat j0 - k).toNat - 1, ?_⟩
              simp only [Int.ofNat_eq_natCast] at hge1 ⊢; omega
            rcases hi_pos with ⟨i', hi'_eq⟩
            rw [hi'_eq]
            have hi'_sub : (Int.ofNat j0 - k).toNat - 1 = i' := by omega
            rw [hi'_sub] at hEbnd
            cases j0 with
            | zero => rw [wfaGridH_succ_zero]; exact hEbnd
            | succ j0' => rw [wfaGridH_succ_succ]; omega
          · rcases hDSound j0 hD with ⟨_, hj1, hFbnd⟩
            have hj_pos : ∃ j0', j0 = j0' + 1 := ⟨j0 - 1, by omega⟩
            rcases hj_pos with ⟨j0', hj0'_eq⟩
            subst hj0'_eq
            simp only [Nat.add_sub_cancel] at hFbnd
            cases hi_c : (Int.ofNat (j0' + 1) - k).toNat with
            | zero =>
              rw [hi_c] at hFbnd
              have hf := wfaGridF_zero_succ_eq_FNat qs ts tx to te j0'
              rw [wfaGridF_zero_succ] at hf; injection hf with hf_eq
              have hnz : (j0' + 1 == 0) = false := rfl
              rw [wfaGridH_zero]; simp only [hnz, Bool.false_eq_true, ↓reduceIte]; omega
            | succ i' =>
              rw [hi_c] at hFbnd
              rw [wfaGridH_succ_succ]; omega
      -- Unpack `mv` from `wfStateAt (s' + 1) k`
      rw [wfStateAt_succ_M] at hEq
      dsimp only at hEq
      generalize hm0_eq :
        WfOff.max
          (if s' + 1 ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s' + 1 - tx) k).1 else none)
          (WfOff.max (wfStateAt qs ts tx to te htx hte (s' + 1) k).2.1
                     (wfStateAt qs ts tx to te htx hte (s' + 1) k).2.2) = m0_val at hEq
      cases m0_val with
      | none => cases hEq
      | some j0 =>
        dsimp only at hEq
        by_cases hnn0 : 0 ≤ Int.ofNat j0 - k
        · simp only [hnn0, ↓reduceIte] at hEq
          injection hEq with hjeq; subst j
          have h0 := hM0_sound j0 hm0_eq hnn0
          exact wfExtendLoop_preserves_H_bound qs ts tx to te (s' + 1) k j0 hnn0 h0
        · simp only [hnn0, ↓reduceIte] at hEq; cases hEq

private theorem wfMax_ge_left {a b : WfOff} {ja : Nat} (ha : a = some ja) :
    ∃ jr, WfOff.max a b = some jr ∧ ja ≤ jr := by
  subst ha
  cases b with
  | none => exact ⟨ja, rfl, Nat.le_refl _⟩
  | some jb => exact ⟨max ja jb, rfl, Nat.le_max_left ja jb⟩

private theorem wfMax_ge_right {a b : WfOff} {jb : Nat} (hb : b = some jb) :
    ∃ jr, WfOff.max a b = some jr ∧ jb ≤ jr := by
  subst hb
  cases a with
  | none => exact ⟨jb, rfl, Nat.le_refl _⟩
  | some ja => exact ⟨max ja jb, rfl, Nat.le_max_right ja jb⟩

/-- **Wavefront Completeness Theorem (`wfStateAt_complete`)**:
    For every grid coordinate `(i, j)`, `M[H[i, j], j - i] ≥ some j`, `I[ENat[i, j], j - (i+1)] ≥ some j`,
    and `D[FNat[i, j], (j+1) - i] ≥ some (j + 1)`. -/
theorem wfStateAt_complete (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te) :
    ∀ (sum i j : Nat), i + j = sum →
      (∃ jm, (wfStateAt qs ts tx to te htx hte (wfaGridH qs ts tx to te i j) (Int.ofNat j - Int.ofNat i)).1 = some jm ∧ j ≤ jm) ∧
      (∃ ji, (wfStateAt qs ts tx to te htx hte (wfaGridENat qs ts tx to te i j) (Int.ofNat j - Int.ofNat (i + 1))).2.1 = some ji ∧ j ≤ ji) ∧
      (∃ jd, (wfStateAt qs ts tx to te htx hte (wfaGridFNat qs ts tx to te i j) (Int.ofNat (j + 1) - Int.ofNat i)).2.2 = some jd ∧ j + 1 ≤ jd) := by
  intro sum
  induction sum using Nat.strongRecOn with
  | ind sum ih =>
    intro i j hsum
    -- Helper proving `M` completeness first!
    have hM : ∃ jm, (wfStateAt qs ts tx to te htx hte (wfaGridH qs ts tx to te i j)
        (Int.ofNat j - Int.ofNat i)).1 = some jm ∧ j ≤ jm := by
      cases i with
      | zero =>
        cases j with
        | zero =>
          simp only [wfaGridH_zero, beq_self_eq_true, ↓reduceIte, Int.sub_self, wfStateAt_zero]
          exact ⟨wfExtendLoop qs ts 0 0, rfl, Nat.zero_le _⟩
        | succ j' =>
          have hF_prev := (ih j' (by omega) 0 j' (by omega)).2.2
          rcases hF_prev with ⟨jd, hjd, hle_jd⟩
          have hH_eq : wfaGridH qs ts tx to te 0 (j' + 1) = wfaGridFNat qs ts tx to te 0 j' := by
            have hf := wfaGridF_zero_succ_eq_FNat qs ts tx to te j'
            rw [wfaGridF_zero_succ] at hf
            exact Option.some.inj hf
          have hs_pos : 1 ≤ wfaGridFNat qs ts tx to te 0 j' := by
            unfold wfaGridFNat; cases wfaGridF qs ts tx to te 0 j' <;> dsimp only <;> omega
          rw [hH_eq]
          let s := wfaGridFNat qs ts tx to te 0 j'
          let k : Int := Int.ofNat (j' + 1) - Int.ofNat 0
          have hs_succ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          rcases hs_succ with ⟨s', hs'_eq⟩
          change ∃ jm, (wfStateAt qs ts tx to te htx hte s k).1 = some jm ∧ j' + 1 ≤ jm
          change (wfStateAt qs ts tx to te htx hte s k).2.2 = some jd at hjd
          have hMvEq : (wfStateAt qs ts tx to te htx hte s k).1 =
              (let iv := (wfStateAt qs ts tx to te htx hte s k).2.1
               let dv := (wfStateAt qs ts tx to te htx hte s k).2.2
               let mSub := if s ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s - tx) k).1 else none
               match WfOff.max mSub (WfOff.max iv dv) with
               | none => none
               | some j0 => if 0 ≤ Int.ofNat j0 - k then some (wfExtendLoop qs ts k j0) else none) := by
            rw [hs'_eq]; exact wfStateAt_succ_M qs ts tx to te htx hte s' k
          rw [hMvEq]; dsimp only
          rcases wfMax_ge_right (a := (wfStateAt qs ts tx to te htx hte s k).2.1) hjd with ⟨jid, hjid, hle1⟩
          rcases wfMax_ge_right
            (a := if s ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s - tx) k).1 else none)
            hjid with ⟨j0, hj0, hle2⟩
          rw [hj0]
          have hnn0 : 0 ≤ Int.ofNat j0 - k := by
            dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
          simp only [hnn0, ↓reduceIte]
          have hext := wfExtendLoop_ge qs ts k j0
          exact ⟨wfExtendLoop qs ts k j0, rfl, by omega⟩
      | succ i' =>
        cases j with
        | zero =>
          rcases (ih i' (by omega) i' 0 (by omega)).2.1 with ⟨ji, hji, hle_ji⟩
          rw [wfaGridH_succ_zero]
          let s := wfaGridENat qs ts tx to te i' 0
          let k : Int := Int.ofNat 0 - Int.ofNat (i' + 1)
          have hs_pos : 1 ≤ s := by
            dsimp only [s]; rw [← wfaGridH_succ_zero, wfaGridH_col0_closed]
            have hnz : (i' + 1 == 0) = false := rfl
            simp only [hnz, Bool.false_eq_true, ↓reduceIte]
            have hmul : 1 * 1 ≤ te * (i' + 1) := Nat.mul_le_mul hte (by omega)
            omega
          have hs_succ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
          rcases hs_succ with ⟨s', hs'_eq⟩
          change ∃ jm, (wfStateAt qs ts tx to te htx hte s k).1 = some jm ∧ 0 ≤ jm
          change (wfStateAt qs ts tx to te htx hte s k).2.1 = some ji at hji
          have hMvEq : (wfStateAt qs ts tx to te htx hte s k).1 =
              (let iv := (wfStateAt qs ts tx to te htx hte s k).2.1
               let dv := (wfStateAt qs ts tx to te htx hte s k).2.2
               let mSub := if s ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s - tx) k).1 else none
               match WfOff.max mSub (WfOff.max iv dv) with
               | none => none
               | some j0 => if 0 ≤ Int.ofNat j0 - k then some (wfExtendLoop qs ts k j0) else none) := by
            rw [hs'_eq]; exact wfStateAt_succ_M qs ts tx to te htx hte s' k
          rw [hMvEq]; dsimp only
          rcases wfMax_ge_left (b := (wfStateAt qs ts tx to te htx hte s k).2.2) hji with ⟨jid, hjid, _⟩
          rcases wfMax_ge_right
            (a := if s ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s - tx) k).1 else none)
            hjid with ⟨j0, hj0, _⟩
          rw [hj0]
          have hnn0 : 0 ≤ Int.ofNat j0 - k := by
            dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
          simp only [hnn0, ↓reduceIte]
          exact ⟨wfExtendLoop qs ts k j0, rfl, Nat.zero_le _⟩
        | succ j' =>
          let s := wfaGridH qs ts tx to te (i' + 1) (j' + 1)
          let k : Int := Int.ofNat (j' + 1) - Int.ofNat (i' + 1)
          have hrec := wfaGridH_succ_succ qs ts tx to te i' j'
          change s = _ at hrec
          let sub := if virtualMatch qs ts i' j' then 0 else tx
          let vD := wfaGridH qs ts tx to te i' j' + sub
          let vE := wfaGridENat qs ts tx to te i' (j' + 1)
          let vF := wfaGridFNat qs ts tx to te (i' + 1) j'
          have hcases : s = vD ∨ s = vE ∨ s = vF := by
            change s = min vD (min vE vF) at hrec; omega
          rcases hcases with hD_br | hE_br | hF_br
          · by_cases hvm : virtualMatch qs ts i' j' = true
            · -- Match branch: `s = H[i', j']`, and `wfStateAt s k` already reached `jm ≥ j'`!
              have hsub0 : sub = 0 := by simp [sub, hvm]
              have hs_eq : s = wfaGridH qs ts tx to te i' j' := by dsimp only [vD] at hD_br; omega
              rcases (ih (i' + j') (by omega) i' j' rfl).1 with ⟨jm, hjm, hle_jm⟩
              have hk_eq : Int.ofNat j' - Int.ofNat i' = k := by
                dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
              rw [← hs_eq, hk_eq] at hjm
              -- Either `jm ≥ j' + 1`, OR `jm = j'` — impossible because `wfExtendLoop` stops on mismatch, yet `virtualMatch qs ts i' j' = true`!
              by_cases hgt : j' + 1 ≤ jm
              · exact ⟨jm, hjm, hgt⟩
              · have hjm_eq : jm = j' := by omega
                subst jm
                -- Extract that `j'` came from `wfExtendLoop`!
                have hmismatch : virtualMatch qs ts (Int.ofNat j' - k).toNat j' = false := by
                  cases hs_z : s with
                  | zero =>
                    rw [hs_z, wfStateAt_zero] at hjm
                    by_cases hk0 : (k == 0) = true
                    · have hkeq : k = 0 := beq_iff_eq.mp hk0
                      simp only [hk0, ↓reduceIte, Option.some.injEq] at hjm
                      have hst := wfExtendLoop_stops_mismatch qs ts 0 0 (by simp)
                      dsimp only at hst
                      rw [hjm] at hst
                      rw [hkeq]; exact hst
                    · simp [hk0] at hjm
                  | succ s' =>
                    rw [hs_z, wfStateAt_succ_M] at hjm; dsimp only at hjm
                    revert hjm
                    generalize (WfOff.max _ _) = m0v
                    cases m0v with
                    | none => intro h; cases h
                    | some j0 =>
                      simp only
                      split
                      · rename_i hnn0
                        simp only [Option.some.injEq]
                        intro hext_eq
                        have hst := wfExtendLoop_stops_mismatch qs ts k j0 hnn0
                        dsimp only at hst
                        rw [hext_eq] at hst
                        exact hst
                      · intro h; cases h
                have hi'_id : (Int.ofNat j' - k).toNat = i' := by
                  dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
                rw [hi'_id, hvm] at hmismatch
                cases hmismatch
            · -- Mismatch branch: `s = H[i', j'] + tx ≥ tx ≥ 1`
              have hsub_tx : sub = tx := by simp [sub, hvm]
              have hs_eq : s = wfaGridH qs ts tx to te i' j' + tx := by dsimp only [vD] at hD_br; omega
              have hs_ge_tx : s ≥ tx := by omega
              have hs_pos : 1 ≤ s := by omega
              rcases (ih (i' + j') (by omega) i' j' rfl).1 with ⟨jm, hjm, hle_jm⟩
              have hk_eq : Int.ofNat j' - Int.ofNat i' = k := by
                dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
              have hsub_s : s - tx = wfaGridH qs ts tx to te i' j' := by omega
              rw [hk_eq, ← hsub_s] at hjm
              have hs_succ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
              rcases hs_succ with ⟨s', hs'_eq⟩
              have hMvEq : (wfStateAt qs ts tx to te htx hte s k).1 =
                  (let iv := (wfStateAt qs ts tx to te htx hte s k).2.1
                   let dv := (wfStateAt qs ts tx to te htx hte s k).2.2
                   let mSub := if s ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s - tx) k).1 else none
                   match WfOff.max mSub (WfOff.max iv dv) with
                   | none => none
                   | some j0 => if 0 ≤ Int.ofNat j0 - k then some (wfExtendLoop qs ts k j0) else none) := by
                rw [hs'_eq]; exact wfStateAt_succ_M qs ts tx to te htx hte s' k
              change ∃ jr, (wfStateAt qs ts tx to te htx hte s k).1 = some jr ∧ j' + 1 ≤ jr
              rw [hMvEq]; dsimp only
              have hmSub : (if s ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s - tx) k).1 else none) =
                  some (jm + 1) := by simp [hs_ge_tx, hjm, WfOff.inc]
              rcases wfMax_ge_left (b := WfOff.max _ _) hmSub with ⟨j0, hj0, hle0⟩
              rw [hj0]
              have hnn0 : 0 ≤ Int.ofNat j0 - k := by
                dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
              simp only [hnn0, ↓reduceIte]
              have hext := wfExtendLoop_ge qs ts k j0
              exact ⟨wfExtendLoop qs ts k j0, rfl, by omega⟩
          · -- `s = vE` branch
            rcases (ih (i' + (j' + 1)) (by omega) i' (j' + 1) rfl).2.1 with ⟨ji, hji, hle_ji⟩
            have hs_pos : 1 ≤ s := by
              have hte_le : te ≤ vE := by
                dsimp only [vE]; unfold wfaGridENat
                cases wfaGridE qs ts tx to te i' (j' + 1) <;> simp <;> omega
              omega
            have hs_succ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            rcases hs_succ with ⟨s', hs'_eq⟩
            change ∃ jr, (wfStateAt qs ts tx to te htx hte s k).1 = some jr ∧ j' + 1 ≤ jr
            change (wfStateAt qs ts tx to te htx hte vE k).2.1 = some ji at hji
            rw [← hE_br] at hji
            have hMvEq : (wfStateAt qs ts tx to te htx hte s k).1 =
                (let iv := (wfStateAt qs ts tx to te htx hte s k).2.1
                 let dv := (wfStateAt qs ts tx to te htx hte s k).2.2
                 let mSub := if s ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s - tx) k).1 else none
                 match WfOff.max mSub (WfOff.max iv dv) with
                 | none => none
                 | some j0 => if 0 ≤ Int.ofNat j0 - k then some (wfExtendLoop qs ts k j0) else none) := by
              rw [hs'_eq]; exact wfStateAt_succ_M qs ts tx to te htx hte s' k
            rw [hMvEq]; dsimp only
            rcases wfMax_ge_left (b := (wfStateAt qs ts tx to te htx hte s k).2.2) hji with ⟨jid, hjid, hle1⟩
            rcases wfMax_ge_right (a := if s ≥ tx then _ else none) hjid with ⟨j0, hj0, hle2⟩
            rw [hj0]
            have hnn0 : 0 ≤ Int.ofNat j0 - k := by
              dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
            simp only [hnn0, ↓reduceIte]
            have hext := wfExtendLoop_ge qs ts k j0
            exact ⟨wfExtendLoop qs ts k j0, rfl, by omega⟩
          · -- `s = vF` branch
            rcases (ih ((i' + 1) + j') (by omega) (i' + 1) j' rfl).2.2 with ⟨jd, hjd, hle_jd⟩
            have hs_pos : 1 ≤ s := by
              have hte_le : te ≤ vF := by
                dsimp only [vF]; unfold wfaGridFNat
                cases wfaGridF qs ts tx to te (i' + 1) j' <;> simp <;> omega
              omega
            have hs_succ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
            rcases hs_succ with ⟨s', hs'_eq⟩
            change ∃ jr, (wfStateAt qs ts tx to te htx hte s k).1 = some jr ∧ j' + 1 ≤ jr
            change (wfStateAt qs ts tx to te htx hte vF k).2.2 = some jd at hjd
            rw [← hF_br] at hjd
            have hMvEq : (wfStateAt qs ts tx to te htx hte s k).1 =
                (let iv := (wfStateAt qs ts tx to te htx hte s k).2.1
                 let dv := (wfStateAt qs ts tx to te htx hte s k).2.2
                 let mSub := if s ≥ tx then WfOff.inc (wfStateAt qs ts tx to te htx hte (s - tx) k).1 else none
                 match WfOff.max mSub (WfOff.max iv dv) with
                 | none => none
                 | some j0 => if 0 ≤ Int.ofNat j0 - k then some (wfExtendLoop qs ts k j0) else none) := by
              rw [hs'_eq]; exact wfStateAt_succ_M qs ts tx to te htx hte s' k
            rw [hMvEq]; dsimp only
            rcases wfMax_ge_right (a := (wfStateAt qs ts tx to te htx hte s k).2.1) hjd with ⟨jid, hjid, hle1⟩
            rcases wfMax_ge_right (a := if s ≥ tx then _ else none) hjid with ⟨j0, hj0, hle2⟩
            rw [hj0]
            have hnn0 : 0 ≤ Int.ofNat j0 - k := by
              dsimp only [k]; simp only [Int.ofNat_eq_natCast]; omega
            simp only [hnn0, ↓reduceIte]
            have hext := wfExtendLoop_ge qs ts k j0
            exact ⟨wfExtendLoop qs ts k j0, rfl, by omega⟩
    -- Now prove `I` completeness at `(i, j)` using `hM`!
    have hI : ∃ ji, (wfStateAt qs ts tx to te htx hte (wfaGridENat qs ts tx to te i j)
        (Int.ofNat j - Int.ofNat (i + 1))).2.1 = some ji ∧ j ≤ ji := by
      rcases hM with ⟨jm, hjm, hle_jm⟩
      let sE := wfaGridENat qs ts tx to te i j
      let kI : Int := Int.ofNat j - Int.ofNat (i + 1)
      have hkI_p1 : kI + 1 = Int.ofNat j - Int.ofNat i := by
        dsimp only [kI]; simp only [Int.ofNat_eq_natCast]; omega
      have hsE_pos : 1 ≤ sE := by
        dsimp only [sE]; unfold wfaGridENat; cases wfaGridE qs ts tx to te i j <;> simp <;> omega
      have hsE_succ : ∃ s', sE = s' + 1 := ⟨sE - 1, by omega⟩
      rcases hsE_succ with ⟨s', hs'_eq⟩
      change ∃ ji, (wfStateAt qs ts tx to te htx hte sE kI).2.1 = some ji ∧ j ≤ ji
      have hIvEq : (wfStateAt qs ts tx to te htx hte sE kI).2.1 =
          (let iOpen := if sE ≥ to + te then (wfStateAt qs ts tx to te htx hte (sE - (to + te)) (kI + 1)).1 else none
           let iExt := if sE ≥ te then (wfStateAt qs ts tx to te htx hte (sE - te) (kI + 1)).2.1 else none
           match WfOff.max iOpen iExt with
           | none => none
           | some jr => if 1 ≤ Int.ofNat jr - kI then some jr else none) := by
        rw [hs'_eq]; exact wfStateAt_succ_I qs ts tx to te htx hte s' kI
      rw [hIvEq]; dsimp only
      cases i with
      | zero =>
        have hsE_eq : sE = wfaGridH qs ts tx to te 0 j + (to + te) :=
          wfaGridENat_zero qs ts tx to te j
        have hge_oe : sE ≥ to + te := by omega
        have hsub : sE - (to + te) = wfaGridH qs ts tx to te 0 j := by omega
        have hiOpen : (if sE ≥ to + te then (wfStateAt qs ts tx to te htx hte (sE - (to + te)) (kI + 1)).1 else none) =
            some jm := by simp only [hge_oe, ↓reduceIte]; rw [hkI_p1, hsub, hjm]
        rcases wfMax_ge_left (b := if sE ≥ te then _ else none) hiOpen with ⟨jr, hjr, hle_jr⟩
        rw [hjr]
        have hge1 : 1 ≤ Int.ofNat jr - kI := by
          dsimp only [kI]; simp only [Int.ofNat_eq_natCast]; omega
        simp only [hge1, ↓reduceIte]
        exact ⟨jr, rfl, by omega⟩
      | succ i' =>
        have hsE_cases : sE = wfaGridH qs ts tx to te (i' + 1) j + (to + te) ∨
                         sE = wfaGridENat qs ts tx to te i' j + te := by
          have hdef : sE = min (wfaGridH qs ts tx to te (i' + 1) j + (to + te))
                               (wfaGridENat qs ts tx to te i' j + te) :=
            wfaGridENat_succ qs ts tx to te i' j
          omega
        rcases hsE_cases with hOpen | hExt
        · have hge_oe : sE ≥ to + te := by omega
          have hsub : sE - (to + te) = wfaGridH qs ts tx to te (i' + 1) j := by omega
          have hiOpen : (if sE ≥ to + te then (wfStateAt qs ts tx to te htx hte (sE - (to + te)) (kI + 1)).1 else none) =
              some jm := by simp only [hge_oe, ↓reduceIte]; rw [hkI_p1, hsub, hjm]
          rcases wfMax_ge_left (b := if sE ≥ te then _ else none) hiOpen with ⟨jr, hjr, hle_jr⟩
          rw [hjr]
          have hge1 : 1 ≤ Int.ofNat jr - kI := by
            dsimp only [kI]; simp only [Int.ofNat_eq_natCast]; omega
          simp only [hge1, ↓reduceIte]
          exact ⟨jr, rfl, by omega⟩
        · rcases (ih (i' + j) (by omega) i' j rfl).2.1 with ⟨ji_p, hji_p, hle_p⟩
          have hge_e : sE ≥ te := by omega
          have hsub : sE - te = wfaGridENat qs ts tx to te i' j := by omega
          have hiExt : (if sE ≥ te then (wfStateAt qs ts tx to te htx hte (sE - te) (kI + 1)).2.1 else none) =
              some ji_p := by simp only [hge_e, ↓reduceIte]; rw [hkI_p1, hsub, hji_p]
          rcases wfMax_ge_right (a := if sE ≥ to + te then _ else none) hiExt with ⟨jr, hjr, hle_jr⟩
          rw [hjr]
          have hge1 : 1 ≤ Int.ofNat jr - kI := by
            dsimp only [kI]; simp only [Int.ofNat_eq_natCast]; omega
          simp only [hge1, ↓reduceIte]
          exact ⟨jr, rfl, by omega⟩
    -- Now prove `D` completeness at `(i, j)` using `hM`!
    have hD : ∃ jd, (wfStateAt qs ts tx to te htx hte (wfaGridFNat qs ts tx to te i j)
        (Int.ofNat (j + 1) - Int.ofNat i)).2.2 = some jd ∧ j + 1 ≤ jd := by
      rcases hM with ⟨jm, hjm, hle_jm⟩
      let sF := wfaGridFNat qs ts tx to te i j
      let kD : Int := Int.ofNat (j + 1) - Int.ofNat i
      have hkD_m1 : kD - 1 = Int.ofNat j - Int.ofNat i := by
        dsimp only [kD]; simp only [Int.ofNat_eq_natCast]; omega
      have hsF_pos : 1 ≤ sF := by
        dsimp only [sF]; unfold wfaGridFNat; cases wfaGridF qs ts tx to te i j <;> dsimp only <;> omega
      have hsF_succ : ∃ s', sF = s' + 1 := ⟨sF - 1, by omega⟩
      rcases hsF_succ with ⟨s', hs'_eq⟩
      change ∃ jd, (wfStateAt qs ts tx to te htx hte sF kD).2.2 = some jd ∧ j + 1 ≤ jd
      have hDvEq : (wfStateAt qs ts tx to te htx hte sF kD).2.2 =
          (let dOpen := if sF ≥ to + te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sF - (to + te)) (kD - 1)).1 else none
           let dExt := if sF ≥ te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sF - te) (kD - 1)).2.2 else none
           match WfOff.max dOpen dExt with
           | none => none
           | some jr => if 0 ≤ Int.ofNat jr - kD ∧ 1 ≤ jr then some jr else none) := by
        rw [hs'_eq]; exact wfStateAt_succ_D qs ts tx to te htx hte s' kD
      rw [hDvEq]; dsimp only
      cases j with
      | zero =>
        have hsF_eq : sF = wfaGridH qs ts tx to te i 0 + (to + te) :=
          wfaGridFNat_zero_col qs ts tx to te i
        have hge_oe : sF ≥ to + te := by omega
        have hsub : sF - (to + te) = wfaGridH qs ts tx to te i 0 := by omega
        have hdOpen : (if sF ≥ to + te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sF - (to + te)) (kD - 1)).1 else none) =
            some (jm + 1) := by simp only [hge_oe, ↓reduceIte]; rw [hkD_m1, hsub, hjm]; rfl
        rcases wfMax_ge_left (b := if sF ≥ te then _ else none) hdOpen with ⟨jr, hjr, hle_jr⟩
        rw [hjr]
        rcases (wfStateAt_sound qs ts tx to te htx hte (wfaGridH qs ts tx to te i 0) (Int.ofNat 0 - Int.ofNat i)).1 jm hjm with ⟨hnn_jm, _⟩
        have hcond : 0 ≤ Int.ofNat jr - kD ∧ 1 ≤ jr := by
          dsimp only [kD]; simp only [Int.ofNat_eq_natCast] at hnn_jm ⊢; omega
        simp only [hcond, and_self, ↓reduceIte]
        exact ⟨jr, rfl, by omega⟩
      | succ j' =>
        have hsF_cases : sF = wfaGridH qs ts tx to te i (j' + 1) + (to + te) ∨
                         sF = wfaGridFNat qs ts tx to te i j' + te := by
          have hdef : sF = min (wfaGridH qs ts tx to te i (j' + 1) + (to + te))
                               (wfaGridFNat qs ts tx to te i j' + te) :=
            wfaGridFNat_succ_col qs ts tx to te i j'
          omega
        rcases hsF_cases with hOpen | hExt
        · have hge_oe : sF ≥ to + te := by omega
          have hsub : sF - (to + te) = wfaGridH qs ts tx to te i (j' + 1) := by omega
          have hdOpen : (if sF ≥ to + te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sF - (to + te)) (kD - 1)).1 else none) =
              some (jm + 1) := by simp only [hge_oe, ↓reduceIte]; rw [hkD_m1, hsub, hjm]; rfl
          rcases wfMax_ge_left (b := if sF ≥ te then _ else none) hdOpen with ⟨jr, hjr, hle_jr⟩
          rw [hjr]
          rcases (wfStateAt_sound qs ts tx to te htx hte (wfaGridH qs ts tx to te i (j' + 1)) (Int.ofNat (j' + 1) - Int.ofNat i)).1 jm hjm with ⟨hnn_jm, _⟩
          have hcond : 0 ≤ Int.ofNat jr - kD ∧ 1 ≤ jr := by
            dsimp only [kD]; simp only [Int.ofNat_eq_natCast] at hnn_jm ⊢; omega
          simp only [hcond, and_self, ↓reduceIte]
          exact ⟨jr, rfl, by omega⟩
        · rcases (ih (i + j') (by omega) i j' rfl).2.2 with ⟨jd_p, hjd_p, hle_p⟩
          have hge_e : sF ≥ te := by omega
          have hsub : sF - te = wfaGridFNat qs ts tx to te i j' := by omega
          have hdExt : (if sF ≥ te then WfOff.inc (wfStateAt qs ts tx to te htx hte (sF - te) (kD - 1)).2.2 else none) =
              some (jd_p + 1) := by simp only [hge_e, ↓reduceIte]; rw [hkD_m1, hsub, hjd_p]; rfl
          rcases wfMax_ge_right (a := if sF ≥ to + te then _ else none) hdExt with ⟨jr, hjr, hle_jr⟩
          rw [hjr]
          rcases (wfStateAt_sound qs ts tx to te htx hte (wfaGridFNat qs ts tx to te i j') (Int.ofNat (j' + 1) - Int.ofNat i)).2.2 jd_p hjd_p with ⟨hnn_p, _, _⟩
          have hcond : 0 ≤ Int.ofNat jr - kD ∧ 1 ≤ jr := by
            dsimp only [kD]; simp only [Int.ofNat_eq_natCast] at hnn_p ⊢; omega
          simp only [hcond, and_self, ↓reduceIte]
          exact ⟨jr, rfl, by omega⟩
    exact ⟨hM, hI, hD⟩

/-- **Wavefront First-Arrival Global Optimality Theorem (`wfa_first_arrival_optimal`)**:
    1. No score `s < sMin` ever reaches offset `≥ ts.length` on target diagonal `k_end = |ts| - |qs|`.
    2. Score `s = sMin` reaches offset `≥ ts.length` on target diagonal `k_end = |ts| - |qs|`,
       where `sMin = wfaGridH qs ts tx to te qs.length ts.length` is the exact minimum `wfaPenalty`! -/
theorem wfa_first_arrival_optimal (qs ts : List UInt8) (tx to te : Nat)
    (htx : 1 ≤ tx) (hte : 1 ≤ te) :
    let sMin := wfaGridH qs ts tx to te qs.length ts.length
    let kEnd : Int := Int.ofNat ts.length - Int.ofNat qs.length
    IsMinWfaPen (ValidGlobalTrace qs ts) tx to te (some sMin) ∧
    (∀ s, s < sMin → ∀ j, (wfStateAt qs ts tx to te htx hte s kEnd).1 = some j → j < ts.length) ∧
    (∃ jm, (wfStateAt qs ts tx to te htx hte sMin kEnd).1 = some jm ∧ ts.length ≤ jm) := by
  intro sMin kEnd
  refine ⟨wfaGridH_isOptimalPenalty qs ts tx to te, ?_, ?_⟩
  · intro s hs_lt j hj_eq
    rcases (wfStateAt_sound qs ts tx to te htx hte s kEnd).1 j hj_eq with ⟨hnn, hHbnd⟩
    by_cases hge : ts.length ≤ j
    · let d := j - ts.length
      have hj_d : j = ts.length + d := by omega
      have hi_d : (Int.ofNat j - kEnd).toNat = qs.length + d := by
        dsimp only [kEnd, d]; simp only [Int.ofNat_eq_natCast] at hnn ⊢; omega
      rw [hi_d, hj_d] at hHbnd
      have hmono := wfaGridH_diag_mono_steps qs ts tx to te qs.length ts.length d
      dsimp only [sMin] at hs_lt
      omega
    · omega
  · exact (wfStateAt_complete qs ts tx to te htx hte (qs.length + ts.length) qs.length ts.length rfl).1

/-- Pure reference WFA minimum penalty search scanning `s = 0, 1, ..., maxBound`. -/
def refWFASearchLoop (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te)
    (kEnd : Int) (maxS s : Nat) : Nat :=
  match (wfStateAt qs ts tx to te htx hte s kEnd).1 with
  | some j =>
    if ts.length ≤ j then
      s
    else if s < maxS then
      refWFASearchLoop qs ts tx to te htx hte kEnd maxS (s + 1)
    else
      s
  | none =>
    if s < maxS then
      refWFASearchLoop qs ts tx to te htx hte kEnd maxS (s + 1)
    else
      s
termination_by maxS - s

def refWFAMinPenalty (qs ts : List UInt8) (tx to te : Nat) (htx : 1 ≤ tx) (hte : 1 ≤ te) : Nat :=
  let maxBound := (qs.length + ts.length + 1) * (to + te)
  let kEnd : Int := Int.ofNat ts.length - Int.ofNat qs.length
  refWFASearchLoop qs ts tx to te htx hte kEnd maxBound 0

private theorem wfaGridH_le_trivial_bound (qs ts : List UInt8) (tx to te : Nat) :
    wfaGridH qs ts tx to te qs.length ts.length ≤ (qs.length + ts.length + 1) * (to + te) := by
  rcases wfaGridH_isOptimalPenalty qs ts tx to te with ⟨_, hmin⟩
  have hvTriv : ValidGlobalTrace (qs ++ []) ([] ++ ts)
      (List.replicate qs.length .ins ++ List.replicate ts.length .del) :=
    (ValidGlobalTrace.empty_right_replicate qs).append (ValidGlobalTrace.empty_left_replicate ts)
  simp only [List.append_nil, List.nil_append] at hvTriv
  have hle := hmin _ hvTriv
  have hDiff0 : ∀ n op, op ≠ EditOp.diff → countDiff (List.replicate n op) = 0 := by
    intro n op hne; induction n with
    | zero => rfl
    | succ k ih => cases op <;> simp [List.replicate_succ, countDiff, ih] at hne ⊢
  have hDiffApp : ∀ a b, countDiff (a ++ b) = countDiff a + countDiff b := by
    intro a b; induction a with
    | nil => simp [countDiff]
    | cons op rs ih => cases op <;> simp [countDiff, ih, Nat.add_assoc]
  have hExtApp : ∀ a b, countGapExt (a ++ b) = countGapExt a + countGapExt b := by
    intro a b; induction a with
    | nil => simp [countGapExt]
    | cons op rs ih => cases op <;> simp [countGapExt, ih, Nat.add_assoc]
  have hExtRep : ∀ n op, (op = EditOp.ins ∨ op = EditOp.del) → countGapExt (List.replicate n op) = n := by
    intro n op hor; induction n with
    | zero => rfl
    | succ k ih => rcases hor with rfl | rfl <;> simp [List.replicate_succ, countGapExt, ih] <;> omega
  have hOpenLe : ∀ st c, countGapOpenAux st c ≤ countGapExt c := by
    intro st c; induction c generalizing st with
    | nil => simp [countGapOpenAux, countGapExt]
    | cons op rs ih =>
      have := ih (opNextGapState op)
      cases st <;> cases op <;> simp [countGapOpenAux, stepGapOpen, countGapExt] <;> omega
  let tr0 := List.replicate qs.length EditOp.ins ++ List.replicate ts.length EditOp.del
  have hd0 : countDiff tr0 = 0 := by
    dsimp only [tr0]; rw [hDiffApp, hDiff0 _ _ (by decide), hDiff0 _ _ (by decide)]
  have he0 : countGapExt tr0 = qs.length + ts.length := by
    dsimp only [tr0]; rw [hExtApp, hExtRep _ _ (Or.inl rfl), hExtRep _ _ (Or.inr rfl)]
  have ho0 : countGapOpenAux .none tr0 ≤ qs.length + ts.length := by
    have := hOpenLe .none tr0; omega
  have hpen : wfaPenalty tx to te tr0 ≤ (qs.length + ts.length + 1) * (to + te) := by
    unfold wfaPenalty wfaPenaltyAux
    rw [hd0, he0, Nat.mul_comm (qs.length + ts.length + 1) (to + te)]
    have hmul : to * countGapOpenAux .none tr0 ≤ to * (qs.length + ts.length) :=
      Nat.mul_le_mul_left to ho0
    simp only [Nat.left_distrib, Nat.right_distrib, Nat.mul_zero, Nat.zero_add, Nat.mul_one] at hmul ⊢
    omega
  exact Nat.le_trans hle hpen

theorem refWFAMinPenalty_eq_wfaGridH (qs ts : List UInt8) (tx to te : Nat)
    (htx : 1 ≤ tx) (hte : 1 ≤ te) :
    refWFAMinPenalty qs ts tx to te htx hte = wfaGridH qs ts tx to te qs.length ts.length := by
  unfold refWFAMinPenalty
  rcases wfa_first_arrival_optimal qs ts tx to te htx hte with ⟨_, hBefore, ⟨jm, hAt, hjm_ge⟩⟩
  let sMin := wfaGridH qs ts tx to te qs.length ts.length
  let maxB := (qs.length + ts.length + 1) * (to + te)
  let kEnd : Int := Int.ofNat ts.length - Int.ofNat qs.length
  have hsMin_le : sMin ≤ maxB := wfaGridH_le_trivial_bound qs ts tx to te
  have hloop : ∀ s, s ≤ sMin →
      refWFASearchLoop qs ts tx to te htx hte kEnd maxB s = sMin := by
    intro s hs_le
    induction hrem : sMin - s generalizing s with
    | zero =>
      have hseq : s = sMin := by omega
      subst hseq
      unfold refWFASearchLoop
      rw [hAt]
      simp [hjm_ge]
    | succ r ih =>
      have hs_lt : s < sMin := by omega
      have hs_lt_max : s < maxB := by omega
      unfold refWFASearchLoop
      cases hcur : (wfStateAt qs ts tx to te htx hte s kEnd).1 with
      | none =>
        simp only [hs_lt_max, ↓reduceIte]
        exact ih (s + 1) (by omega) (by omega)
      | some j =>
        have hj_lt := hBefore s hs_lt j hcur
        have hnle : ¬(ts.length ≤ j) := by omega
        simp only [hnle, ↓reduceIte, hs_lt_max]
        exact ih (s + 1) (by omega) (by omega)
  exact hloop 0 (Nat.zero_le _)

/-- **Layer 2 Main Theorem (`refWFAGlobalScore_isOptimal`)**:
    Exact Gap-Affine WFA (via reduced `(tx, to, te)` wavefronts and Eizenga / Marco-Sola duality)
    satisfies the Layer 1 declarative specification `IsOptimalAffineGlobal (uniformSubFn M X) O E`! -/
def refWFAGlobalScore (M X O E : Nat) (qs ts : List UInt8)
    (htx : 1 ≤ (computeWFAParams M X O E).tx)
    (hte : 1 ≤ (computeWFAParams M X O E).te) : Int :=
  let p := computeWFAParams M X O E
  let sMin := refWFAMinPenalty qs ts p.tx p.to p.te htx hte
  (Int.ofNat (M * (qs.length + ts.length)) - Int.ofNat (p.g * sMin)) / 2

theorem refWFAGlobalScore_isOptimal (M X O E : Nat) (qs ts : List UInt8)
    (htx : 1 ≤ (computeWFAParams M X O E).tx)
    (hte : 1 ≤ (computeWFAParams M X O E).te) :
    IsOptimalAffineGlobal (uniformSubFn M X) O E qs ts
      (refWFAGlobalScore M X O E qs ts htx hte) := by
  unfold refWFAGlobalScore
  let p := computeWFAParams M X O E
  have heq := refWFAMinPenalty_eq_wfaGridH qs ts p.tx p.to p.te htx hte
  have hoptPen := wfaGridH_isOptimalPenalty qs ts p.tx p.to p.te
  rw [← heq] at hoptPen
  exact (isOptimalAffineGlobal_of_min_wfaPenalty M X O E
          (refWFAMinPenalty qs ts p.tx p.to p.te htx hte) hoptPen).1

end LeanAlign.RefDP
