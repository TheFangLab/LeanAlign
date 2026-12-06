import LeanAlign.Spec
import LeanAlign.RefDP.Levenshtein
import LeanAlign.RefDP.SemiGlobal

namespace LeanAlign.RefDP

open LeanAlign.Kernel
open LeanAlign.Spec

/-!
# Layer 2 Extension: Ukkonen Banded Levenshtein Pruning, Affix Stripping & Hirschberg Split Proofs

Establishes the pure mathematical foundations (using strictly standard Lean kernel axioms) for:
1. **Cell Lower-Bound Pruning Lemma (`globalCost_cell_lower_bound`)**:
   Any global path passing through `(i, j)` has total edit cost at least
   `D[i, j] + |(n - i) - (m - j)|` (and at least `|i - j| + |(n - i) - (m - j)|`).
2. **Exact LCP / LCS Affix Stripping (`IsOptimalEditDistance_cons_eq`, `IsOptimalEditDistance_snoc_eq`)**:
   Stripping identical leading or trailing bytes preserves exact optimal edit distance.
3. **Ukkonen Active-Window Column Recurrence (`stepWindowCol` / `ukkonenWindowColAt`)**:
   Proves both universal upper-bound soundness (`D[i, j] ≤ W[i, j]`) and exactness whenever
   `D[n, m] ≤ T` (`W[n, m] ≤ T ↔ D[n, m] ≤ T`, and `W[n, m] = D[n, m]` when `≤ T`).
4. **Hirschberg Midpoint Optimality (`hirschberg_split_optimal`)**:
   Splitting `qs = qs₁ ++ qs₂` at `jMid = argmin_j (D(qs₁, ts.take j) + D(qs₂, ts.drop j))`
   yields an exact globally optimal trace `tr₁ ++ tr₂`.
-/

/-- Symmetric absolute difference `|a - b|` on `Nat`. -/
@[inline]
def natAbsDiff (a b : Nat) : Nat :=
  (a - b) + (b - a)

@[simp]
theorem natAbsDiff_self (a : Nat) : natAbsDiff a a = 0 := by
  simp [natAbsDiff]

theorem natAbsDiff_comm (a b : Nat) : natAbsDiff a b = natAbsDiff b a := by
  unfold natAbsDiff; omega

/-! ## 1. Global Edit Distance Lower-Bound Pruning Lemmas -/

/-- Any global alignment decomposed at grid vertex `(i, j)` has total edit cost at least
    `D[i, j] + |(|q| - i) - (|t| - j)|`, and at least `|i - j| + |(|q| - i) - (|t| - j)|`. -/
theorem globalCost_cell_lower_bound (qs ts : List UInt8) (i j : Nat)
    (hi : i ≤ qs.length) (hj : j ≤ ts.length)
    {tr₁ tr₂ : Trace}
    (hv₁ : ValidGlobalTrace (qs.take i) (ts.take j) tr₁)
    (hv₂ : ValidGlobalTrace (qs.drop i) (ts.drop j) tr₂) :
    let d_ij := (refNWColAt qs ts j)[i]'(by have := (refNWColAt_optimal qs ts j).hlen; omega)
    d_ij + natAbsDiff (qs.length - i) (ts.length - j) ≤ traceEditCost (tr₁ ++ tr₂) ∧
    natAbsDiff i j + natAbsDiff (qs.length - i) (ts.length - j) ≤ traceEditCost (tr₁ ++ tr₂) := by
  intro d_ij
  have hcol := refNWColAt_optimal qs ts j
  have hopt_ij : IsOptimalEditDistance (qs.take i) (ts.take j) d_ij := by
    have h := hcol.hopt i hi
    simpa [d_ij] using h
  have hlb₁ : d_ij ≤ traceEditCost tr₁ := hopt_ij.2 tr₁ hv₁
  have hdist₁ := hv₁.length_dist_le_cost
  have hdist₂ := hv₂.length_dist_le_cost
  have htl_q : (qs.take i).length = i := List.length_take_of_le hi
  have htl_t : (ts.take j).length = j := List.length_take_of_le hj
  simp only [htl_q, htl_t] at hdist₁
  simp only [List.length_drop] at hdist₂
  rw [traceEditCost_append]
  unfold natAbsDiff
  omega

/-! ## 2. Exact LCP & LCS Stripping Theorems -/

/-- Stripping one matching leading byte `(x :: qs, x :: ts)` preserves exact optimal edit distance. -/
theorem IsOptimalEditDistance_cons_eq (x : UInt8) (qs ts : List UInt8) (d : Nat) :
    IsOptimalEditDistance (x :: qs) (x :: ts) d ↔ IsOptimalEditDistance qs ts d := by
  constructor
  · rintro ⟨⟨tr, hv, hcost⟩, hmin⟩
    have hex : ∃ trSub, ValidGlobalTrace qs ts trSub ∧ traceEditCost trSub ≤ d := by
      generalize hq : (x :: qs) = qFull at hv
      generalize ht : (x :: ts) = tFull at hv
      cases hv with
      | nil => cases hq
      | @eq a b qs' ts' tr' _ hsub =>
        injection hq with _ hqs; injection ht with _ hts
        subst hqs; subst hts
        exact ⟨tr', hsub, by simp [traceEditCost, EditOp.editCost] at hcost; omega⟩
      | @diff a b _ _ _ hab _ =>
        injection hq with hxa _; injection ht with hxb _
        subst hxa; subst hxb
        exact False.elim (hab rfl)
      | @ins a qs' _ tr' hsub =>
        injection hq with _ hqs
        subst hqs; subst ht
        have hdrop : ValidGlobalTrace (x :: ts) ts (.ins :: List.replicate ts.length .eq) :=
          .ins (ValidGlobalTrace.refl ts)
        rcases ValidGlobalTrace.compose hsub hdrop with ⟨tr₃, hv₃, hc₃⟩
        refine ⟨tr₃, hv₃, ?_⟩
        simp [traceEditCost, EditOp.editCost] at hc₃ hcost
        omega
      | @del b _ ts' tr' hsub =>
        injection ht with _ hts
        subst hts; subst hq
        have hadd : ValidGlobalTrace qs (x :: qs) (.del :: List.replicate qs.length .eq) :=
          .del (ValidGlobalTrace.refl qs)
        rcases ValidGlobalTrace.compose hadd hsub with ⟨tr₃, hv₃, hc₃⟩
        refine ⟨tr₃, hv₃, ?_⟩
        simp [traceEditCost, EditOp.editCost] at hc₃ hcost
        omega
    rcases hex with ⟨trSub, hvSub, hcSub⟩
    have hge : d ≤ traceEditCost trSub := by
      have hvCons : ValidGlobalTrace (x :: qs) (x :: ts) (.eq :: trSub) := .eq rfl hvSub
      have h := hmin (.eq :: trSub) hvCons
      simpa [traceEditCost, EditOp.editCost] using h
    refine ⟨⟨trSub, hvSub, by omega⟩, ?_⟩
    intro tr' hv'
    have h := hmin (.eq :: tr') (.eq rfl hv')
    simpa [traceEditCost, EditOp.editCost] using h
  · rintro ⟨⟨tr, hv, hcost⟩, hmin⟩
    refine ⟨⟨.eq :: tr, .eq rfl hv, by simpa [traceEditCost, EditOp.editCost] using hcost⟩, ?_⟩
    intro tr' hv'
    generalize hq : (x :: qs) = qFull at hv'
    generalize ht : (x :: ts) = tFull at hv'
    cases hv' with
    | nil => cases hq
    | @eq a b qs' ts' trSub _ hsub =>
      injection hq with _ hqs; injection ht with _ hts
      subst hqs; subst hts
      have h := hmin trSub hsub
      simpa [traceEditCost, EditOp.editCost] using h
    | @diff a b _ _ _ hab _ =>
      injection hq with hxa _; injection ht with hxb _
      subst hxa; subst hxb
      exact False.elim (hab rfl)
    | @ins a qs' _ trSub hsub =>
      injection hq with _ hqs
      subst hqs; subst ht
      have hdrop : ValidGlobalTrace (x :: ts) ts (.ins :: List.replicate ts.length .eq) :=
        .ins (ValidGlobalTrace.refl ts)
      rcases ValidGlobalTrace.compose hsub hdrop with ⟨tr₃, hv₃, hc₃⟩
      have h := hmin tr₃ hv₃
      simp [traceEditCost, EditOp.editCost] at hc₃ ⊢
      omega
    | @del b _ ts' trSub hsub =>
      injection ht with _ hts
      subst hts; subst hq
      have hadd : ValidGlobalTrace qs (x :: qs) (.del :: List.replicate qs.length .eq) :=
        .del (ValidGlobalTrace.refl qs)
      rcases ValidGlobalTrace.compose hadd hsub with ⟨tr₃, hv₃, hc₃⟩
      have h := hmin tr₃ hv₃
      simp [traceEditCost, EditOp.editCost] at hc₃ ⊢
      omega

/-- Stripping any common prefix `pref` (`pref ++ qs`, `pref ++ ts`) preserves exact edit distance. -/
theorem IsOptimalEditDistance_append_eq_left (pref qs ts : List UInt8) (d : Nat) :
    IsOptimalEditDistance (pref ++ qs) (pref ++ ts) d ↔ IsOptimalEditDistance qs ts d := by
  induction pref with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append]
    rw [IsOptimalEditDistance_cons_eq, ih]

theorem IsOptimalEditDistance_reverse_iff (qs ts : List UInt8) (d : Nat) :
    IsOptimalEditDistance qs.reverse ts.reverse d ↔ IsOptimalEditDistance qs ts d := by
  constructor
  · rintro ⟨⟨tr, hv, hc⟩, hmin⟩
    refine ⟨⟨tr.reverse, by simpa [List.reverse_reverse] using hv.reverse, by simpa using hc⟩, ?_⟩
    intro tr' hv'
    have h := hmin tr'.reverse hv'.reverse
    simpa using h
  · rintro ⟨⟨tr, hv, hc⟩, hmin⟩
    refine ⟨⟨tr.reverse, hv.reverse, by simpa using hc⟩, ?_⟩
    intro tr' hv'
    have h := hmin tr'.reverse (by simpa [List.reverse_reverse] using hv'.reverse)
    simpa using h

/-- Stripping any common suffix `suf` (`qs ++ suf`, `ts ++ suf`) preserves exact edit distance. -/
theorem IsOptimalEditDistance_append_eq_right (qs ts suf : List UInt8) (d : Nat) :
    IsOptimalEditDistance (qs ++ suf) (ts ++ suf) d ↔ IsOptimalEditDistance qs ts d := by
  rw [← IsOptimalEditDistance_reverse_iff (qs ++ suf) (ts ++ suf) d]
  simp only [List.reverse_append]
  rw [IsOptimalEditDistance_append_eq_left suf.reverse qs.reverse ts.reverse d]
  exact IsOptimalEditDistance_reverse_iff qs ts d

/-! ## 3. Ukkonen Active-Window Column DP & Threshold Soundness / Exactness -/

/-- Row bounds `[ukkonenRowMin, ukkonenRowMax]` in column `j` for threshold `T` on `(n, m)`. -/
def ukkonenDiagBounds (n m T : Nat) : Int × Int :=
  let p : Int := Int.ofNat ((T - natAbsDiff n m) / 2)
  if n ≤ m then
    (-(Int.ofNat (m - n)) - p, p)
  else
    (-p, Int.ofNat (n - m) + p)

def ukkonenRowMin (n m T j : Nat) : Nat :=
  let (dMin, _) := ukkonenDiagBounds n m T
  let raw : Int := Int.ofNat j + dMin
  if raw ≤ 0 then 0 else raw.toNat

def ukkonenRowMax (n m T j : Nat) : Nat :=
  let (_, dMax) := ukkonenDiagBounds n m T
  let raw : Int := Int.ofNat j + dMax
  if raw ≤ 0 then 0 else min n raw.toNat

/-- Every vertex `(i, j)` satisfying the path-cost inequality `|i - j| + |(n - i) - (m - j)| ≤ T`
    (with `0 ≤ i ≤ n`, `0 ≤ j ≤ m`, and `|n - m| ≤ T`) lies inside `[ukkonenRowMin .. ukkonenRowMax]`. -/
theorem vertex_in_ukkonen_band {n m T i j : Nat}
    (hi : i ≤ n) (hj : j ≤ m) (hnm : natAbsDiff n m ≤ T)
    (hcost : natAbsDiff i j + natAbsDiff (n - i) (m - j) ≤ T) :
    ukkonenRowMin n m T j ≤ i ∧ i ≤ ukkonenRowMax n m T j := by
  unfold ukkonenRowMin ukkonenRowMax ukkonenDiagBounds natAbsDiff at *
  by_cases hle : n ≤ m
  · simp only [hle, ↓reduceIte, Int.ofNat_eq_natCast]
    constructor <;> split <;> omega
  · simp only [hle, ↓reduceIte, Int.ofNat_eq_natCast]
    constructor <;> split <;> omega

/-- Pure active-window column step over `[rTop .. rBot]` (`0 ≤ rTop ≤ rBot ≤ qs.length`):
    - For `i < rTop`: retains `prevCol[i] + 1` (monotonically ignored once `rTop` advances)
    - At `i = rTop`: `prevCol[rTop] + 1` (matches horizontal carry `hinP = 1` at `64 * bLo`)
    - For `rTop < i ≤ rBot`: standard Levenshtein `min(diag + sub, min(up + 1, left + 1))`
    - For `rBot < i ≤ n`: vertical insertion extension `cur[i - 1] + 1` (`Pv = allOnes, Mv = 0`). -/
def stepWindowColFn (qs : List UInt8) (tByte : UInt8) (rTop rBot : Nat) (prev : Nat → Nat) : Nat → Nat
  | 0 =>
    prev 0 + 1
  | i + 1 =>
    if i + 1 ≤ rTop then
      prev (i + 1) + 1
    else if hlt : i < qs.length then
      if i + 1 ≤ rBot then
        let up := stepWindowColFn qs tByte rTop rBot prev i
        let sub := if qs[i]'hlt == tByte then 0 else 1
        min (prev i + sub) (min (up + 1) (prev (i + 1) + 1))
      else
        stepWindowColFn qs tByte rTop rBot prev i + 1
    else
      stepWindowColFn qs tByte rTop rBot prev i + 1

/-- Universal Lower-Bound Soundness of `stepWindowColFn`:
    If `prev` dominates column `j` of true Levenshtein DP (`refNWColAt`) on `[rTopPrev .. n]`
    and `rTopPrev ≤ rTop`, then `stepWindowColFn` dominates column `j + 1` on `[rTop .. n]`. -/
theorem stepWindowColFn_ge_refNW {qs ts : List UInt8} {j rTopPrev rTop rBot : Nat}
    (hj : j < ts.length) (hMono : rTopPrev ≤ rTop)
    {prev : Nat → Nat}
    (hPrev : ∀ i, rTopPrev ≤ i → (h : i ≤ qs.length) →
      (refNWColAt qs ts j)[i]'(by have := (refNWColAt_optimal qs ts j).hlen; omega) ≤ prev i) :
    ∀ i, rTop ≤ i → (hi : i ≤ qs.length) →
      (refNWColAt qs ts (j + 1))[i]'(by have := (refNWColAt_optimal qs ts (j + 1)).hlen; omega) ≤
        stepWindowColFn qs (ts[j]'hj) rTop rBot prev i := by
  intro i hge hi
  have hcol_j := refNWColAt_optimal qs ts j
  have hcol_j1 := refNWColAt_optimal qs ts (j + 1)
  induction i with
  | zero =>
    have hprev0 := hPrev 0 (by omega) (Nat.zero_le _)
    let v0 := (refNWColAt qs ts j)[0]'(by have := hcol_j.hlen; omega)
    let v1 := (refNWColAt qs ts (j + 1))[0]'(by have := hcol_j1.hlen; omega)
    have hv0_opt : IsOptimalEditDistance [] (ts.take j) v0 := by
      simpa [List.take_zero] using hcol_j.hopt 0 (Nat.zero_le _)
    have hv1_opt : IsOptimalEditDistance [] (ts.take (j + 1)) v1 := by
      simpa [List.take_zero] using hcol_j1.hopt 0 (Nat.zero_le _)
    have hv0_eq : v0 = j := by
      have h := IsOptimalEditDistance.unique hv0_opt (IsOptimalEditDistance.empty_left (ts.take j))
      rw [List.length_take_of_le (by omega)] at h
      exact h
    have hv1_eq : v1 = j + 1 := by
      have h := IsOptimalEditDistance.unique hv1_opt (IsOptimalEditDistance.empty_left (ts.take (j + 1)))
      rw [List.length_take_of_le (by omega)] at h
      exact h
    change v1 ≤ stepWindowColFn qs (ts[j]'hj) rTop rBot prev 0
    simp only [stepWindowColFn]
    change v0 ≤ prev 0 at hprev0
    omega
  | succ k ih =>
    have hk_lt : k < qs.length := by omega
    let vd := (refNWColAt qs ts j)[k]'(by have := hcol_j.hlen; omega)
    let vu := (refNWColAt qs ts (j + 1))[k]'(by have := hcol_j1.hlen; omega)
    let vl := (refNWColAt qs ts j)[k + 1]'(by have := hcol_j.hlen; omega)
    let vc := (refNWColAt qs ts (j + 1))[k + 1]'(by have := hcol_j1.hlen; omega)
    by_cases htop : k + 1 ≤ rTop
    · have hprev_k1 := hPrev (k + 1) (by omega) hi
      have hopt_j : IsOptimalEditDistance (qs.take (k + 1)) (ts.take j) vl := hcol_j.hopt (k + 1) hi
      have hopt_j1 : IsOptimalEditDistance (qs.take (k + 1)) (ts.take (j + 1)) vc := hcol_j1.hopt (k + 1) hi
      rcases hopt_j with ⟨⟨tr₀, hv₀, hc₀⟩, _⟩
      have hv_del : ValidGlobalTrace (qs.take (k + 1) ++ []) (ts.take j ++ [ts[j]'hj]) (tr₀ ++ [.del]) :=
        hv₀.append (.del .nil)
      have htake_snoc : ts.take (j + 1) = ts.take j ++ [ts[j]'hj] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
      simp only [List.append_nil, ← htake_snoc] at hv_del
      have hle_del := hopt_j1.2 (tr₀ ++ [.del]) hv_del
      simp only [traceEditCost_append, traceEditCost, EditOp.editCost] at hle_del
      change vc ≤ stepWindowColFn qs (ts[j]'hj) rTop rBot prev (k + 1)
      change vl ≤ prev (k + 1) at hprev_k1
      simp only [stepWindowColFn, htop, ↓reduceIte]
      omega
    · by_cases hbot : k + 1 ≤ rBot
      · have hk_ge : rTop ≤ k := by omega
        have hUp := ih hk_ge (by omega)
        have hDiag := hPrev k (by omega) (by omega)
        have hLeft := hPrev (k + 1) (by omega) hi
        have href_rec : vc =
            let sub := if qs[k]'hk_lt == ts[j]'hj then 0 else 1
            min (vd + sub) (min (vu + 1) (vl + 1)) := by
          have hopt_d : IsOptimalEditDistance (qs.take k) (ts.take j) vd := hcol_j.hopt k (by omega)
          have hopt_u : IsOptimalEditDistance (qs.take k) (ts.take (j + 1)) vu := hcol_j1.hopt k (by omega)
          have hopt_l : IsOptimalEditDistance (qs.take (k + 1)) (ts.take j) vl := hcol_j.hopt (k + 1) hi
          have hopt_cur : IsOptimalEditDistance (qs.take (k + 1)) (ts.take (j + 1)) vc := hcol_j1.hopt (k + 1) hi
          have hq_snoc : qs.take (k + 1) = qs.take k ++ [qs[k]'hk_lt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
          have ht_snoc : ts.take (j + 1) = ts.take j ++ [ts[j]'hj] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some]
          rw [hq_snoc] at hopt_l hopt_cur
          rw [ht_snoc] at hopt_u hopt_cur
          have hbell := IsOptimalEditDistance.snoc_step hopt_d hopt_u hopt_l
          exact IsOptimalEditDistance.unique hopt_cur hbell
        change vc ≤ stepWindowColFn qs (ts[j]'hj) rTop rBot prev (k + 1)
        change vu ≤ stepWindowColFn qs (ts[j]'hj) rTop rBot prev k at hUp
        change vd ≤ prev k at hDiag
        change vl ≤ prev (k + 1) at hLeft
        simp only [stepWindowColFn, htop, ↓reduceIte, hk_lt, ↓reduceDIte, hbot]
        rw [href_rec]
        dsimp only
        omega
      · have hk_ge : rTop ≤ k := by omega
        have hUp := ih hk_ge (by omega)
        have hopt_u : IsOptimalEditDistance (qs.take k) (ts.take (j + 1)) vu := hcol_j1.hopt k (by omega)
        have hopt_cur : IsOptimalEditDistance (qs.take (k + 1)) (ts.take (j + 1)) vc := hcol_j1.hopt (k + 1) hi
        have hq_snoc : qs.take (k + 1) = qs.take k ++ [qs[k]'hk_lt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
        rcases hopt_u with ⟨⟨tr₀, hv₀, hc₀⟩, _⟩
        have hv_ins : ValidGlobalTrace (qs.take k ++ [qs[k]'hk_lt]) (ts.take (j + 1) ++ []) (tr₀ ++ [.ins]) :=
          hv₀.append (.ins .nil)
        simp only [List.append_nil, ← hq_snoc] at hv_ins
        have hle_ins := hopt_cur.2 (tr₀ ++ [.ins]) hv_ins
        simp only [traceEditCost_append, traceEditCost, EditOp.editCost] at hle_ins
        change vc ≤ stepWindowColFn qs (ts[j]'hj) rTop rBot prev (k + 1)
        change vu ≤ stepWindowColFn qs (ts[j]'hj) rTop rBot prev k at hUp
        simp only [stepWindowColFn, htop, ↓reduceIte, hk_lt, ↓reduceDIte, hbot]
        omega

private theorem take_inj_len {α : Type} {xs : List α} {a b : Nat}
    (ha : a ≤ xs.length) (hb : b ≤ xs.length) (heq : xs.take a = xs.take b) : a = b := by
  have h1 := congrArg List.length heq
  rw [List.length_take_of_le ha, List.length_take_of_le hb] at h1
  exact h1

/-- **Completeness of Ukkonen Active-Window Column DP**:
    Whenever the active window `(rTop j, rBot j)` strictly guards `[ukkonenRowMin .. ukkonenRowMax]`
    (`rTop j = 0 ∨ rTop j < ukkonenRowMin n m T j` and `ukkonenRowMax n m T j ≤ rBot j`),
    every prefix `(i, j)` of any global trace of total cost `≤ T` satisfies `winCol j i ≤ cost(prefix)`. -/
theorem windowCols_le_prefix_of_total_le_T {qs ts : List UInt8} {T : Nat}
    (rTop rBot : Nat → Nat)
    (winCol : Nat → Nat → Nat)
    (hInit : ∀ i, i ≤ qs.length → winCol 0 i = i)
    (hStep : ∀ (j : Nat) (hj : j < ts.length),
      winCol (j + 1) = stepWindowColFn qs (ts[j]'hj) (rTop (j + 1)) (rBot (j + 1)) (winCol j))
    (hGuardTop : ∀ j, 1 ≤ j → j ≤ ts.length →
      rTop j = 0 ∨ rTop j < ukkonenRowMin qs.length ts.length T j)
    (hGuardBot : ∀ j, 1 ≤ j → j ≤ ts.length →
      ukkonenRowMax qs.length ts.length T j ≤ rBot j) :
    ∀ (fuel i j : Nat) (_hi : i ≤ qs.length) (_hj : j ≤ ts.length)
      {tr₁ tr₂ : Trace}
      (_hfuel : tr₁.length ≤ fuel)
      (_hv₁ : ValidGlobalTrace (qs.take i) (ts.take j) tr₁)
      (_hv₂ : ValidGlobalTrace (qs.drop i) (ts.drop j) tr₂)
      (_hTot : traceEditCost (tr₁ ++ tr₂) ≤ T),
      winCol j i ≤ traceEditCost tr₁
  | 0, i, j, hi, hj, tr₁, _, hfuel, hv₁, _, _ => by
    have hnil : tr₁ = [] := by
      cases tr₁ with
      | nil => rfl
      | cons _ _ => simp at hfuel
    subst hnil
    generalize hq_eq : qs.take i = qPref at hv₁
    generalize ht_eq : ts.take j = tPref at hv₁
    cases hv₁ with
    | nil =>
      have hi0 : i = 0 := take_inj_len hi (Nat.zero_le _) (by simpa using hq_eq)
      have hj0 : j = 0 := take_inj_len hj (Nat.zero_le _) (by simpa using ht_eq)
      subst hi0; subst hj0
      rw [hInit 0 (Nat.zero_le _)]
      exact Nat.zero_le _
  | fuel + 1, i, j, hi, hj, tr₁, tr₂, hfuel, hv₁, hv₂, hTot => by
    have hFull : ValidGlobalTrace qs ts (tr₁ ++ tr₂) := by
      have h := hv₁.append hv₂
      simpa [List.take_append_drop] using h
    have hnm : natAbsDiff qs.length ts.length ≤ T := by
      have hd := hFull.length_dist_le_cost
      unfold natAbsDiff; omega
    have hcell := (globalCost_cell_lower_bound qs ts i j hi hj hv₁ hv₂).2
    have hband := vertex_in_ukkonen_band hi hj hnm (by omega)
    rcases hband with ⟨hrMin, hrMax⟩
    generalize hq_eq : qs.take i = qPref at hv₁
    generalize ht_eq : ts.take j = tPref at hv₁
    rcases hv₁.snocView with
      (_ | @⟨qSub, tSub, trSub, x, y, hxy, hvSub⟩ |
           @⟨qSub, tSub, trSub, x, y, hxy, hvSub⟩ |
           @⟨qSub, tSub, trSub, x, hvSub⟩ |
           @⟨qSub, tSub, trSub, y, hvSub⟩)
    · have hi0 : i = 0 := take_inj_len hi (Nat.zero_le _) (by simpa using hq_eq)
      have hj0 : j = 0 := take_inj_len hj (Nat.zero_le _) (by simpa using ht_eq)
      subst hi0; subst hj0
      rw [hInit 0 (Nat.zero_le _)]
      exact Nat.zero_le _
    · -- `.eq`: `i = k + 1, j = j' + 1`
      cases i with
      | zero => simp at hq_eq
      | succ k =>
        cases j with
        | zero => simp at ht_eq
        | succ j' =>
          have hk_lt : k < qs.length := by omega
          have hj_lt : j' < ts.length := by omega
          have hq_snoc : qs.take (k + 1) = qs.take k ++ [qs[k]'hk_lt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
          have ht_snoc : ts.take (j' + 1) = ts.take j' ++ [ts[j']'hj_lt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
          rw [hq_snoc] at hq_eq; rw [ht_snoc] at ht_eq
          rcases snoc_inj hq_eq with ⟨rfl, rfl⟩
          rcases snoc_inj ht_eq with ⟨rfl, rfl⟩
          have hdrop_q : qs.drop k = qs[k]'hk_lt :: qs.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
          have hdrop_t : ts.drop j' = ts[j']'hj_lt :: ts.drop (j' + 1) := List.drop_eq_getElem_cons hj_lt
          have hv₂' : ValidGlobalTrace (qs.drop k) (ts.drop j') (.eq :: tr₂) := by
            rw [hdrop_q, hdrop_t]; exact .eq hxy hv₂
          have hTot' : traceEditCost (trSub ++ (.eq :: tr₂)) ≤ T := by
            simp only [traceEditCost_append, traceEditCost, EditOp.editCost] at hTot ⊢; omega
          have hih := windowCols_le_prefix_of_total_le_T rTop rBot winCol hInit hStep hGuardTop hGuardBot
            fuel k j' (by omega) (by omega) (by simp at hfuel; omega) hvSub hv₂' hTot'
          have hgTop := hGuardTop (j' + 1) (by omega) hj
          have hgBot := hGuardBot (j' + 1) (by omega) hj
          have hnot_top : ¬(k + 1 ≤ rTop (j' + 1)) := by rcases hgTop with h0 | hlt <;> omega
          have hin_bot : k + 1 ≤ rBot (j' + 1) := by omega
          rw [hStep j' hj_lt]
          simp only [stepWindowColFn, hnot_top, ↓reduceIte, hk_lt, ↓reduceDIte, hin_bot]
          have hsub0 : (if (qs[k]'hk_lt == ts[j']'hj_lt) = true then 0 else 1) = 0 := by
            simp [hxy]
          simp only [hsub0, traceEditCost_append, traceEditCost, EditOp.editCost]
          omega
    · -- `.diff`: `i = k + 1, j = j' + 1`
      cases i with
      | zero => simp at hq_eq
      | succ k =>
        cases j with
        | zero => simp at ht_eq
        | succ j' =>
          have hk_lt : k < qs.length := by omega
          have hj_lt : j' < ts.length := by omega
          have hq_snoc : qs.take (k + 1) = qs.take k ++ [qs[k]'hk_lt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
          have ht_snoc : ts.take (j' + 1) = ts.take j' ++ [ts[j']'hj_lt] := by
            rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
          rw [hq_snoc] at hq_eq; rw [ht_snoc] at ht_eq
          rcases snoc_inj hq_eq with ⟨rfl, rfl⟩
          rcases snoc_inj ht_eq with ⟨rfl, rfl⟩
          have hdrop_q : qs.drop k = qs[k]'hk_lt :: qs.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
          have hdrop_t : ts.drop j' = ts[j']'hj_lt :: ts.drop (j' + 1) := List.drop_eq_getElem_cons hj_lt
          have hv₂' : ValidGlobalTrace (qs.drop k) (ts.drop j') (.diff :: tr₂) := by
            rw [hdrop_q, hdrop_t]; exact .diff hxy hv₂
          have hTot' : traceEditCost (trSub ++ (.diff :: tr₂)) ≤ T := by
            simp only [traceEditCost_append, traceEditCost, EditOp.editCost] at hTot ⊢; omega
          have hih := windowCols_le_prefix_of_total_le_T rTop rBot winCol hInit hStep hGuardTop hGuardBot
            fuel k j' (by omega) (by omega) (by simp at hfuel; omega) hvSub hv₂' hTot'
          have hgTop := hGuardTop (j' + 1) (by omega) hj
          have hgBot := hGuardBot (j' + 1) (by omega) hj
          have hnot_top : ¬(k + 1 ≤ rTop (j' + 1)) := by rcases hgTop with h0 | hlt <;> omega
          have hin_bot : k + 1 ≤ rBot (j' + 1) := by omega
          rw [hStep j' hj_lt]
          simp only [stepWindowColFn, hnot_top, ↓reduceIte, hk_lt, ↓reduceDIte, hin_bot]
          have hsub1 : (if (qs[k]'hk_lt == ts[j']'hj_lt) = true then 0 else 1) = 1 := by
            simp [beq_false_of_ne hxy]
          simp only [hsub1, traceEditCost_append, traceEditCost, EditOp.editCost]
          omega
    · -- `.ins`: `i = k + 1`, same `j`
      cases i with
      | zero => simp at hq_eq
      | succ k =>
        have hk_lt : k < qs.length := by omega
        have hq_snoc : qs.take (k + 1) = qs.take k ++ [qs[k]'hk_lt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hk_lt, Option.toList_some]
        rw [hq_snoc] at hq_eq
        rcases snoc_inj hq_eq with ⟨rfl, rfl⟩
        subst ht_eq
        have hdrop_q : qs.drop k = qs[k]'hk_lt :: qs.drop (k + 1) := List.drop_eq_getElem_cons hk_lt
        have hv₂' : ValidGlobalTrace (qs.drop k) (ts.drop j) (.ins :: tr₂) := by
          rw [hdrop_q]; exact .ins hv₂
        have hTot' : traceEditCost (trSub ++ (.ins :: tr₂)) ≤ T := by
          simp only [traceEditCost_append, traceEditCost, EditOp.editCost] at hTot ⊢; omega
        have hih := windowCols_le_prefix_of_total_le_T rTop rBot winCol hInit hStep hGuardTop hGuardBot
          fuel k j (by omega) hj (by simp at hfuel; omega) hvSub hv₂' hTot'
        cases j with
        | zero =>
          rw [hInit (k + 1) hi]
          rw [hInit k (by omega)] at hih
          simp only [traceEditCost_append, traceEditCost, EditOp.editCost]
          omega
        | succ j' =>
          have hj_lt : j' < ts.length := by omega
          have hgTop := hGuardTop (j' + 1) (by omega) hj
          have hgBot := hGuardBot (j' + 1) (by omega) hj
          have hnot_top : ¬(k + 1 ≤ rTop (j' + 1)) := by rcases hgTop with h0 | hlt <;> omega
          have hin_bot : k + 1 ≤ rBot (j' + 1) := by omega
          rw [hStep j' hj_lt]
          rw [hStep j' hj_lt] at hih
          simp only [stepWindowColFn, hnot_top, ↓reduceIte, hk_lt, ↓reduceDIte, hin_bot,
                     traceEditCost_append, traceEditCost, EditOp.editCost]
          omega
    · -- `.del`: same `i`, `j = j' + 1`
      cases j with
      | zero => simp at ht_eq
      | succ j' =>
        have hj_lt : j' < ts.length := by omega
        have ht_snoc : ts.take (j' + 1) = ts.take j' ++ [ts[j']'hj_lt] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hj_lt, Option.toList_some]
        rw [ht_snoc] at ht_eq
        rcases snoc_inj ht_eq with ⟨rfl, rfl⟩
        subst hq_eq
        have hdrop_t : ts.drop j' = ts[j']'hj_lt :: ts.drop (j' + 1) := List.drop_eq_getElem_cons hj_lt
        have hv₂' : ValidGlobalTrace (qs.drop i) (ts.drop j') (.del :: tr₂) := by
          rw [hdrop_t]; exact .del hv₂
        have hTot' : traceEditCost (trSub ++ (.del :: tr₂)) ≤ T := by
          simp only [traceEditCost_append, traceEditCost, EditOp.editCost] at hTot ⊢; omega
        have hih := windowCols_le_prefix_of_total_le_T rTop rBot winCol hInit hStep hGuardTop hGuardBot
          fuel i j' hi (by omega) (by simp at hfuel; omega) hvSub hv₂' hTot'
        cases i with
        | zero =>
          rw [hStep j' hj_lt]
          simp only [stepWindowColFn, traceEditCost_append, traceEditCost, EditOp.editCost]
          omega
        | succ k =>
          have hk_lt : k < qs.length := by omega
          have hgTop := hGuardTop (j' + 1) (by omega) hj
          have hgBot := hGuardBot (j' + 1) (by omega) hj
          have hnot_top : ¬(k + 1 ≤ rTop (j' + 1)) := by rcases hgTop with h0 | hlt <;> omega
          have hin_bot : k + 1 ≤ rBot (j' + 1) := by omega
          rw [hStep j' hj_lt]
          simp only [stepWindowColFn, hnot_top, ↓reduceIte, hk_lt, ↓reduceDIte, hin_bot,
                     traceEditCost_append, traceEditCost, EditOp.editCost]
          omega

/-- **Unified Ukkonen Banded Exactness & Threshold Soundness Theorem**:
    Let `wDist = winCol ts.length qs.length` be the bottom-right value of a guarded Ukkonen window DP
    with non-decreasing `rTop`:
    1. If `wDist ≤ T`, then `IsOptimalEditDistance qs ts wDist` (exact global edit distance!).
    2. If `T < wDist`, then every optimal edit distance `d` satisfies `T < d` (certified threshold prune!). -/
theorem ukkonenWindowDist_exact_and_sound {qs ts : List UInt8} {T : Nat}
    (rTop rBot : Nat → Nat)
    (winCol : Nat → Nat → Nat)
    (_hTop0 : rTop 0 = 0)
    (hTopMono : ∀ j, j < ts.length → rTop j ≤ rTop (j + 1))
    (hTopBound : ∀ j, j ≤ ts.length → rTop j ≤ qs.length)
    (hInit : ∀ i, i ≤ qs.length → winCol 0 i = i)
    (hStep : ∀ (j : Nat) (hj : j < ts.length),
      winCol (j + 1) = stepWindowColFn qs (ts[j]'hj) (rTop (j + 1)) (rBot (j + 1)) (winCol j))
    (hGuardTop : ∀ j, 1 ≤ j → j ≤ ts.length →
      rTop j = 0 ∨ rTop j < ukkonenRowMin qs.length ts.length T j)
    (hGuardBot : ∀ j, 1 ≤ j → j ≤ ts.length →
      ukkonenRowMax qs.length ts.length T j ≤ rBot j) :
    let wDist := winCol ts.length qs.length
    (wDist ≤ T → IsOptimalEditDistance qs ts wDist) ∧
    (T < wDist → ∀ d, IsOptimalEditDistance qs ts d → T < d) := by
  intro wDist
  -- First establish `D[i, j] ≤ winCol j i` across all columns `0 ≤ j ≤ ts.length`
  have hDom : ∀ j (hj : j ≤ ts.length) i, rTop j ≤ i → (hi : i ≤ qs.length) →
      (refNWColAt qs ts j)[i]'(by have := (refNWColAt_optimal qs ts j).hlen; omega) ≤ winCol j i := by
    intro j
    induction j with
    | zero =>
      intro _ i _ hi
      rw [hInit i hi]
      have hcol0 := refNWColAt_optimal qs ts 0
      let v0 := (refNWColAt qs ts 0)[i]'(by have := hcol0.hlen; omega)
      have hv0 : IsOptimalEditDistance (qs.take i) [] v0 := by
        simpa [List.take_zero] using hcol0.hopt i hi
      have heq := IsOptimalEditDistance.unique hv0 (IsOptimalEditDistance.empty_right (qs.take i))
      rw [List.length_take_of_le hi] at heq
      change v0 ≤ i
      omega
    | succ j' ih =>
      intro hj i hge hi
      rw [hStep j' (by omega)]
      exact stepWindowColFn_ge_refNW (by omega) (hTopMono j' (by omega)) (ih (by omega)) i hge hi
  have hcolM := refNWColAt_optimal qs ts ts.length
  let dTrue := (refNWColAt qs ts ts.length)[qs.length]'(by have := hcolM.hlen; omega)
  have hdTrue_opt : IsOptimalEditDistance qs ts dTrue := by
    simpa [List.take_length] using hcolM.hopt qs.length (Nat.le_refl _)
  have hdTrue_le_w : dTrue ≤ wDist :=
    hDom ts.length (Nat.le_refl _) qs.length (hTopBound ts.length (Nat.le_refl _)) (Nat.le_refl _)
  constructor
  · intro hwLe
    have hdLeT : dTrue ≤ T := by omega
    rcases hdTrue_opt with ⟨⟨trStar, hvStar, hcStar⟩, hminStar⟩
    have hvStar_take : ValidGlobalTrace (qs.take qs.length) (ts.take ts.length) trStar := by
      simpa [List.take_length] using hvStar
    have hvNil : ValidGlobalTrace (qs.drop qs.length) (ts.drop ts.length) [] := by
      simpa [List.drop_length] using ValidGlobalTrace.nil
    have hTot : traceEditCost (trStar ++ []) ≤ T := by
      simp [hcStar, hdLeT]
    have hw_le_d : wDist ≤ traceEditCost trStar :=
      windowCols_le_prefix_of_total_le_T rTop rBot winCol hInit hStep hGuardTop hGuardBot
        trStar.length qs.length ts.length (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
        hvStar_take hvNil hTot
    have hw_eq : wDist = dTrue := by omega
    rw [hw_eq]
    exact ⟨⟨trStar, hvStar, hcStar⟩, hminStar⟩
  · intro hwGt d hdOpt
    by_cases hdLeT : d ≤ T
    · rcases hdOpt with ⟨⟨trStar, hvStar, hcStar⟩, _⟩
      have hvStar_take : ValidGlobalTrace (qs.take qs.length) (ts.take ts.length) trStar := by
        simpa [List.take_length] using hvStar
      have hvNil : ValidGlobalTrace (qs.drop qs.length) (ts.drop ts.length) [] := by
        simpa [List.drop_length] using ValidGlobalTrace.nil
      have hTot : traceEditCost (trStar ++ []) ≤ T := by
        simp [hcStar, hdLeT]
      have hw_le_d : wDist ≤ traceEditCost trStar :=
        windowCols_le_prefix_of_total_le_T rTop rBot winCol hInit hStep hGuardTop hGuardBot
          trStar.length qs.length ts.length (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)
          hvStar_take hvNil hTot
      omega
    · omega

/-! ## 4. Hirschberg Midpoint Split Optimality Theorem -/

/-- **Hirschberg Midpoint Split Theorem**:
    Given `qs = qs₁ ++ qs₂`, if `jMid ≤ ts.length` minimizes `dL(j) + dR(j)` across all `0 ≤ j ≤ ts.length`
    (where `IsOptimalEditDistance qs₁ (ts.take j) (dL j)` and `IsOptimalEditDistance qs₂ (ts.drop j) (dR j)`),
    then concatenating any optimal sub-traces `tr₁` on `(qs₁, ts.take jMid)` and `tr₂` on `(qs₂, ts.drop jMid)`
    produces a valid global trace `tr₁ ++ tr₂` on `(qs, ts)` achieving the exact global edit distance! -/
theorem hirschberg_split_optimal {qs₁ qs₂ ts : List UInt8}
    (dL dR : Nat → Nat)
    (hOptL : ∀ j, j ≤ ts.length → IsOptimalEditDistance qs₁ (ts.take j) (dL j))
    (hOptR : ∀ j, j ≤ ts.length → IsOptimalEditDistance qs₂ (ts.drop j) (dR j))
    {jMid : Nat} (_hjMid : jMid ≤ ts.length)
    (hMinMid : ∀ j, j ≤ ts.length → dL jMid + dR jMid ≤ dL j + dR j)
    {tr₁ tr₂ : Trace}
    (hv₁ : ValidGlobalTrace qs₁ (ts.take jMid) tr₁)
    (hc₁ : traceEditCost tr₁ = dL jMid)
    (hv₂ : ValidGlobalTrace qs₂ (ts.drop jMid) tr₂)
    (hc₂ : traceEditCost tr₂ = dR jMid) :
    ValidGlobalTrace (qs₁ ++ qs₂) ts (tr₁ ++ tr₂) ∧
    IsOptimalEditDistance (qs₁ ++ qs₂) ts (traceEditCost (tr₁ ++ tr₂)) := by
  have hvApp : ValidGlobalTrace (qs₁ ++ qs₂) ts (tr₁ ++ tr₂) := by
    have h := hv₁.append hv₂
    simpa [List.take_append_drop] using h
  refine ⟨hvApp, ⟨⟨tr₁ ++ tr₂, hvApp, rfl⟩, ?_⟩⟩
  intro tr' hv'
  rcases ValidGlobalTrace.splitAtQueryAppend hv' with ⟨jStar, trA, trB, hjStar, rfl, hvA, hvB⟩
  have hlbA := (hOptL jStar hjStar).2 trA hvA
  have hlbB := (hOptR jStar hjStar).2 trB hvB
  have hmid := hMinMid jStar hjStar
  simp only [traceEditCost_append, hc₁, hc₂]
  omega

end LeanAlign.RefDP
