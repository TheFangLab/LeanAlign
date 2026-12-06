import LeanAlign.RefDP
import LeanAlign.ExecDP.Myers
import LeanAlign.Primitives.Simd

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP
open LeanAlign.Primitives
open LeanAlign.Primitives.Simd

/-!
# Layer 3: Ukkonen Active-Block Banded Myers (`k`-Threshold Pruning) & Hirschberg Linear-Space Traceback

Connects Primitives 8, 9, and 10 (`lcsSkip`, `myersBandedScore`, `myersHirschbergSplit`) to the
Layer 2 pruning and midpoint theorems in `LeanAlign.RefDP.Banded`:
1. **`myersBandedScore_certified`**: Active-block `[bLo .. bHi]` 64-bit Myers computes exact
   `IsOptimalEditDistance` whenever `d ≤ maxDist` and certifies `∀ d_opt, maxDist < d_opt` when exceeded.
2. **`execMyersKThreshold` & `execUkkonenMyersDist`**: LCP/LCS SIMD skipping + Ukkonen exponential
   band doubling (`O(nk)` / `O(nd)` time, `O(n/64)` Workspace memory).
3. **`execHirschbergAlign`**: Bidirectional Myers midpoint divide-and-conquer + LCP/LCS skipping +
   right-to-left accumulator (`O(n + m)` Workspace memory, zero quadratic list concatenation),
   formally proved `ValidGlobalTrace` and `IsOptimalEditDistance`.
-/

/-! ## 1. ByteArray Slice Projections & LCP / LCS Stripping Lemmas -/

/-- Pure list view of `b[start .. start + len]`. -/
def subsliceBytes (b : ByteArray) (start len : Nat) : List UInt8 :=
  ((bytesToList b).drop start).take len

theorem subsliceBytes_length (b : ByteArray) (start len : Nat) (h : start + len ≤ b.size) :
    (subsliceBytes b start len).length = len := by
  unfold subsliceBytes
  rw [List.length_take, List.length_drop, bytesToList_length]
  omega

theorem subsliceBytes_getElem (b : ByteArray) (start len k : Nat)
    (h : start + len ≤ b.size) (hk : k < len) :
    (subsliceBytes b start len)[k]'(by rw [subsliceBytes_length b start len h]; exact hk) =
      b[start + k]'(by omega) := by
  unfold subsliceBytes
  rw [List.getElem_take, List.getElem_drop, getElem_bytesToList]

theorem subsliceBytes_zero_full (b : ByteArray) :
    subsliceBytes b 0 b.size = bytesToList b := by
  unfold subsliceBytes
  rw [List.drop_zero, ← bytesToList_length b, List.take_length]

theorem subsliceBytes_zero_len (b : ByteArray) (start : Nat) :
    subsliceBytes b start 0 = [] := by
  simp [subsliceBytes]

theorem subsliceBytes_split (b : ByteArray) (start k r : Nat) (h : start + k + r ≤ b.size) :
    subsliceBytes b start (k + r) =
      subsliceBytes b start k ++ subsliceBytes b (start + k) r := by
  apply List.ext_getElem
  · rw [subsliceBytes_length b start (k + r) (by omega), List.length_append,
        subsliceBytes_length b start k (by omega),
        subsliceBytes_length b (start + k) r (by omega)]
  · intro i hi1 hi2
    rw [subsliceBytes_length b start (k + r) (by omega)] at hi1
    rw [subsliceBytes_getElem b start (k + r) i (by omega) hi1]
    by_cases hik : i < k
    · rw [List.getElem_append_left (by rw [subsliceBytes_length b start k (by omega)]; exact hik)]
      rw [subsliceBytes_getElem b start k i (by omega) hik]
    · rw [List.getElem_append_right (by rw [subsliceBytes_length b start k (by omega)]; omega)]
      have hlen1 : (subsliceBytes b start k).length = k := subsliceBytes_length b start k (by omega)
      simp only [hlen1]
      rw [subsliceBytes_getElem b (start + k) r (i - k) (by omega) (by omega)]
      congr 1; omega

private theorem u64_add1_toNat {acc : UInt64} (h : acc.toNat + 1 < UInt64.size) :
    (acc + 1).toNat = acc.toNat + 1 := by
  rw [UInt64.toNat_add, UInt64.toNat_one, Nat.mod_eq_of_lt h]

private theorem lcpSkipLoop_spec (q : ByteArray) (qPos : Nat) (t : ByteArray) (tPos : Nat)
    (acc : UInt64) (hBnd : acc.toNat + (q.size - qPos) < UInt64.size) :
    let res := (lcpSkipLoop q qPos t tPos acc).toNat
    acc.toNat ≤ res ∧
    res - acc.toNat ≤ q.size - qPos ∧
    res - acc.toNat ≤ t.size - tPos ∧
    ∀ k, k < res - acc.toNat →
      ∃ (hqk : qPos + k < q.size) (htk : tPos + k < t.size),
        q[qPos + k]'hqk = t[tPos + k]'htk := by
  induction hrem : q.size - qPos generalizing qPos tPos acc with
  | zero =>
    have hnq : ¬(qPos < q.size) := by omega
    dsimp only; unfold lcpSkipLoop; simp only [hnq, ↓reduceDIte]
    exact ⟨Nat.le_refl _, by omega, by omega, fun _ hk => by omega⟩
  | succ rem ih =>
    dsimp only; unfold lcpSkipLoop
    by_cases hq : qPos < q.size
    · simp only [hq, ↓reduceDIte]
      by_cases ht : tPos < t.size
      · simp only [ht, ↓reduceDIte]
        by_cases hqt : (q[qPos]'hq == t[tPos]'ht) = true
        · simp only [hqt, ↓reduceIte]
          have hacc1 : (acc + 1).toNat = acc.toNat + 1 := u64_add1_toNat (by omega)
          have hrec := ih (qPos + 1) (tPos + 1) (acc + 1) (by omega) (by omega)
          dsimp only at hrec
          rcases hrec with ⟨hleA, hleQ, hleT, hEqK⟩
          rw [hacc1] at hleA hleQ hleT hEqK
          refine ⟨by omega, by omega, by omega, ?_⟩
          intro k hk
          cases k with
          | zero =>
            exact ⟨by simpa using hq, by simpa using ht, by simpa using beq_iff_eq.mp hqt⟩
          | succ k' =>
            rcases hEqK k' (by omega) with ⟨hqk', htk', hk'⟩
            refine ⟨by omega, by omega, ?_⟩
            have h1 : qPos + (k' + 1) = (qPos + 1) + k' := by omega
            have h2 : tPos + (k' + 1) = (tPos + 1) + k' := by omega
            simpa [h1, h2] using hk'
        · have hqtf : (q[qPos]'hq == t[tPos]'ht) = false := Bool.eq_false_iff.mpr hqt
          simp only [hqtf, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Nat.le_refl _, by omega, by omega, fun _ hk => by omega⟩
      · simp only [ht, ↓reduceDIte]
        exact ⟨Nat.le_refl _, by omega, by omega, fun _ hk => by omega⟩
    · simp only [hq, ↓reduceDIte]
      exact ⟨Nat.le_refl _, by omega, by omega, fun _ hk => by omega⟩

theorem lcpSkip_slice_certified (q : ByteArray) (qStart qLen : Nat)
    (t : ByteArray) (tStart tLen : Nat)
    (hqBnd : qStart + qLen ≤ q.size) (htBnd : tStart + tLen ≤ t.size)
    (hSzU64 : q.size < UInt64.size ∧ t.size < UInt64.size) :
    let lcp := min (Simd.lcpSkip q (UInt64.ofNat qStart) t (UInt64.ofNat tStart)).toNat (min qLen tLen)
    lcp ≤ qLen ∧ lcp ≤ tLen ∧
    subsliceBytes q qStart lcp = subsliceBytes t tStart lcp := by
  intro lcp
  have hqs_eq : (UInt64.ofNat qStart).toNat = qStart := UInt64.toNat_ofNat_of_lt (by omega)
  have hts_eq : (UInt64.ofNat tStart).toNat = tStart := UInt64.toNat_ofNat_of_lt (by omega)
  have hraw := lcpSkipLoop_spec q qStart t tStart 0 (by simp; omega)
  dsimp only at hraw
  have hdef : (Simd.lcpSkip q (UInt64.ofNat qStart) t (UInt64.ofNat tStart)).toNat =
      (lcpSkipLoop q qStart t tStart 0).toNat := by
    unfold Simd.lcpSkip; rw [hqs_eq, hts_eq]
  rcases hraw with ⟨_, _, _, hEqK⟩
  have hl1 : lcp ≤ qLen := by dsimp only [lcp]; omega
  have hl2 : lcp ≤ tLen := by dsimp only [lcp]; omega
  have hlRaw : lcp ≤ (lcpSkipLoop q qStart t tStart 0).toNat := by
    dsimp only [lcp]; rw [hdef]; omega
  refine ⟨hl1, hl2, ?_⟩
  apply List.ext_getElem
  · rw [subsliceBytes_length q qStart lcp (by omega),
        subsliceBytes_length t tStart lcp (by omega)]
  · intro k hk1 _
    rw [subsliceBytes_length q qStart lcp (by omega)] at hk1
    rw [subsliceBytes_getElem q qStart lcp k (by omega) hk1,
        subsliceBytes_getElem t tStart lcp k (by omega) hk1]
    rcases hEqK k (by simp; omega) with ⟨_, _, heq⟩
    exact heq

private theorem lcsSkipLoop_spec (q : ByteArray) (qEnd : Nat) (t : ByteArray) (tEnd : Nat)
    (lim k : Nat) (hqE : qEnd ≤ q.size) (htE : tEnd ≤ t.size)
    (hlimQ : lim ≤ qEnd) (hlimT : lim ≤ tEnd) (hk_le : k ≤ lim)
    (hlimU64 : lim < UInt64.size)
    (hPrev : ∀ r (_hr : r < k), q[qEnd - 1 - r]'(by omega) = t[tEnd - 1 - r]'(by omega)) :
    let res := (lcsSkipLoop q qEnd t tEnd lim k).toNat
    k ≤ res ∧ res ≤ lim ∧
    ∀ r (_hr : r < res) (_hr_lim : r < lim),
      q[qEnd - 1 - r]'(by omega) = t[tEnd - 1 - r]'(by omega) := by
  induction hrem : lim - k generalizing k with
  | zero =>
    have hkeq : k = lim := by omega
    subst k
    dsimp only; unfold lcsSkipLoop
    have hnlt : ¬(lim < lim) := by omega
    simp only [hnlt, ↓reduceDIte]
    have hku : (UInt64.ofNat lim).toNat = lim := UInt64.toNat_ofNat_of_lt hlimU64
    change lim ≤ lim.toUInt64.toNat ∧ lim.toUInt64.toNat ≤ lim ∧ _
    have hto : lim.toUInt64 = UInt64.ofNat lim := rfl
    rw [hto, hku]
    exact ⟨Nat.le_refl _, Nat.le_refl _, fun r hr _ => hPrev r hr⟩
  | succ rem ih =>
    have hk_lt : k < lim := by omega
    have hqi : qEnd - 1 - k < q.size := by omega
    have hti : tEnd - 1 - k < t.size := by omega
    dsimp only; unfold lcsSkipLoop
    simp only [hk_lt, hqi, hti, ↓reduceDIte]
    have hku : k.toUInt64.toNat = k := UInt64.toNat_ofNat_of_lt (by omega)
    by_cases hqt : (q[qEnd - 1 - k]'hqi == t[tEnd - 1 - k]'hti) = true
    · simp only [hqt, ↓reduceIte]
      rcases ih (k + 1) (by omega) (fun r hr => by
        by_cases hrk : r < k
        · exact hPrev r hrk
        · have hreq : r = k := by omega
          subst r; exact beq_iff_eq.mp hqt) (by omega) with ⟨h1, h2, h3⟩
      exact ⟨by omega, h2, h3⟩
    · have hqtf : (q[qEnd - 1 - k]'hqi == t[tEnd - 1 - k]'hti) = false := Bool.eq_false_iff.mpr hqt
      simp only [hqtf, Bool.false_eq_true, ↓reduceIte, hku]
      exact ⟨Nat.le_refl _, by omega, fun r hr _ => hPrev r hr⟩

theorem lcsSkip_slice_certified (q : ByteArray) (qStart qLen : Nat)
    (t : ByteArray) (tStart tLen : Nat)
    (hqBnd : qStart + qLen ≤ q.size) (htBnd : tStart + tLen ≤ t.size)
    (hSzU64 : q.size < UInt64.size ∧ t.size < UInt64.size) :
    let lcs := (Simd.lcsSkip q (UInt64.ofNat qStart) (UInt64.ofNat qLen)
                             t (UInt64.ofNat tStart) (UInt64.ofNat tLen)).toNat
    lcs ≤ qLen ∧ lcs ≤ tLen ∧
    subsliceBytes q (qStart + (qLen - lcs)) lcs =
      subsliceBytes t (tStart + (tLen - lcs)) lcs := by
  intro lcs
  have hqs : (UInt64.ofNat qStart).toNat = qStart := UInt64.toNat_ofNat_of_lt (by omega)
  have hql : (UInt64.ofNat qLen).toNat = qLen := UInt64.toNat_ofNat_of_lt (by omega)
  have hts : (UInt64.ofNat tStart).toNat = tStart := UInt64.toNat_ofNat_of_lt (by omega)
  have htl : (UInt64.ofNat tLen).toNat = tLen := UInt64.toNat_ofNat_of_lt (by omega)
  have hlcs_eq : lcs = (lcsSkipLoop q (qStart + qLen) t (tStart + tLen) (min qLen tLen) 0).toNat := by
    dsimp only [lcs]; unfold Simd.lcsSkip lcsSkipCore
    rw [hqs, hql, hts, htl]
    simp only [Nat.min_eq_left (by omega : qStart ≤ q.size),
               Nat.min_eq_left (by omega : qLen ≤ q.size - qStart),
               Nat.min_eq_left (by omega : tStart ≤ t.size),
               Nat.min_eq_left (by omega : tLen ≤ t.size - tStart)]
  have hspec := lcsSkipLoop_spec q (qStart + qLen) t (tStart + tLen) (min qLen tLen) 0
    hqBnd htBnd (by omega) (by omega) (Nat.zero_le _) (by omega) (fun _ hr => by omega)
  dsimp only at hspec
  rw [← hlcs_eq] at hspec
  rcases hspec with ⟨_, hleLim, hEqBack⟩
  have hl1 : lcs ≤ qLen := by omega
  have hl2 : lcs ≤ tLen := by omega
  refine ⟨hl1, hl2, ?_⟩
  apply List.ext_getElem
  · rw [subsliceBytes_length q _ lcs (by omega),
        subsliceBytes_length t _ lcs (by omega)]
  · intro k hk1 _
    rw [subsliceBytes_length q _ lcs (by omega)] at hk1
    rw [subsliceBytes_getElem q _ lcs k (by omega) hk1,
        subsliceBytes_getElem t _ lcs k (by omega) hk1]
    let r := lcs - 1 - k
    have hr_lt : r < lcs := by dsimp only [r]; omega
    have hq_idx : qStart + (qLen - lcs) + k = (qStart + qLen) - 1 - r := by dsimp only [r]; omega
    have ht_idx : tStart + (tLen - lcs) + k = (tStart + tLen) - 1 - r := by dsimp only [r]; omega
    simpa [hq_idx, ht_idx] using hEqBack r hr_lt (by omega)

/-- Prepending `n` copies of `.eq` onto `acc` in $O(n)$ `cons` steps (zero `++` allocation). -/
def prependEqLoop : Nat → Trace → Trace
  | 0, acc     => acc
  | n + 1, acc => prependEqLoop n (.eq :: acc)

theorem prependEqLoop_eq_append (n : Nat) (acc : Trace) :
    prependEqLoop n acc = List.replicate n .eq ++ acc := by
  induction n generalizing acc with
  | zero => simp [prependEqLoop]
  | succ k ih =>
    simp only [prependEqLoop, ih]
    have hsnoc : List.replicate (k + 1) EditOp.eq = List.replicate k EditOp.eq ++ [.eq] :=
      List.replicate_succ'
    rw [hsnoc, List.append_assoc]; rfl

def prependInsLoop : Nat → Trace → Trace
  | 0, acc     => acc
  | n + 1, acc => prependInsLoop n (.ins :: acc)

theorem prependInsLoop_eq_append (n : Nat) (acc : Trace) :
    prependInsLoop n acc = List.replicate n .ins ++ acc := by
  induction n generalizing acc with
  | zero => simp [prependInsLoop]
  | succ k ih =>
    simp only [prependInsLoop, ih]
    have hsnoc : List.replicate (k + 1) EditOp.ins = List.replicate k EditOp.ins ++ [.ins] :=
      List.replicate_succ'
    rw [hsnoc, List.append_assoc]; rfl

def prependDelLoop : Nat → Trace → Trace
  | 0, acc     => acc
  | n + 1, acc => prependDelLoop n (.del :: acc)

theorem prependDelLoop_eq_append (n : Nat) (acc : Trace) :
    prependDelLoop n acc = List.replicate n .del ++ acc := by
  induction n generalizing acc with
  | zero => simp [prependDelLoop]
  | succ k ih =>
    simp only [prependDelLoop, ih]
    have hsnoc : List.replicate (k + 1) EditOp.del = List.replicate k EditOp.del ++ [.del] :=
      List.replicate_succ'
    rw [hsnoc, List.append_assoc]; rfl

theorem validGlobalTrace_replicate_eq (xs : List UInt8) :
    ValidGlobalTrace xs xs (List.replicate xs.length .eq) ∧
    traceEditCost (List.replicate xs.length .eq) = 0 := by
  induction xs with
  | nil => exact ⟨.nil, rfl⟩
  | cons x rest ih =>
    simp only [List.length_cons, List.replicate_succ, traceEditCost, EditOp.editCost]
    exact ⟨.eq rfl ih.1, by simp [ih.2]⟩

/-! ## 2. Active-Block Banded Multi-Block Myers Certification (`myersBandedScore_certified`) -/

private theorem getLsbD_one_shift_local (k m : Nat) (hk : k < 64) :
    ((1#64 <<< k)).getLsbD m = decide (m = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hm : m < 64
  · simp only [hm, decide_true, Bool.true_and]
    by_cases hmk : m < k
    · have hne : m ≠ k := by omega
      simp [hmk, hne]
    · have hge : ¬(m < k) := hmk
      simp only [hge, decide_false, Bool.not_false, Bool.true_and]
      have h1 : (1#64).getLsbD (m - k) = decide (m - k = 0) := by
        cases hsub : m - k with
        | zero => rfl
        | succ d =>
          have hbit : (1#64).getLsbD (d + 1) = false := by
            simp [BitVec.getLsbD, Nat.testBit_succ]
          simp [hbit]
      rw [h1]
      by_cases heq : m = k
      · subst heq; simp
      · have hne0 : m - k ≠ 0 := by omega
        simp [heq, hne0]
  · have hne : m ≠ k := by omega
    simp [hm, hne]

private theorem buildSlicePeqWordLoop_getLsbD (q : ByteArray) (qStart n base k : Nat)
    (hk : k ≤ 64) (hqBnd : qStart + n ≤ q.size)
    (ch : UInt8) (acc : BitVec 64) (m : Nat) (hm : m < 64) :
    (buildSlicePeqWordLoop q qStart n base k ch acc).getLsbD m =
      if m < k then
        acc.getLsbD m
      else
        (acc.getLsbD m ||
          if hmn : base + m < n then
            (q[qStart + base + m]'(by omega) == ch)
          else false) := by
  induction hrem : 64 - k generalizing k acc with
  | zero =>
    have hkeq : k = 64 := by omega
    subst k
    unfold buildSlicePeqWordLoop
    have hnlt : ¬(64 < 64) := by omega
    simp [hnlt, hm]
  | succ rem ih =>
    have hk_lt : k < 64 := by omega
    unfold buildSlicePeqWordLoop
    simp only [hk_lt, ↓reduceDIte]
    let acc' :=
      if base + k < n then
        if hidx : qStart + base + k < q.size then
          if q[qStart + base + k]'hidx == ch then acc ||| (1#64 <<< k) else acc
        else acc
      else acc
    have hacc'_bit : ∀ r (hr : r < 64),
        acc'.getLsbD r =
          if r = k then
            (acc.getLsbD k ||
              if hkn : base + k < n then (q[qStart + base + k]'(by omega) == ch) else false)
          else acc.getLsbD r := by
      intro r hr
      dsimp only [acc']
      by_cases hkn : base + k < n
      · have hidx : qStart + base + k < q.size := by omega
        simp only [hkn, hidx, ↓reduceIte, ↓reduceDIte]
        by_cases hqc : (q[qStart + base + k]'hidx == ch) = true
        · simp only [hqc, ↓reduceIte, BitVec.getLsbD_or, getLsbD_one_shift_local k r hk_lt]
          by_cases hrk : r = k
          · subst r; simp
          · simp [hrk]
        · have hqcf : (q[qStart + base + k]'hidx == ch) = false := Bool.eq_false_iff.mpr hqc
          simp only [hqcf, Bool.false_eq_true, ↓reduceIte]
          by_cases hrk : r = k
          · subst r; simp
          · simp [hrk]
      · simp only [hkn, ↓reduceIte, ↓reduceDIte]
        by_cases hrk : r = k
        · subst r; simp
        · simp [hrk]
    rw [ih (k + 1) (by omega) acc' (by omega)]
    by_cases hmk : m < k
    · have hmk1 : m < k + 1 := by omega
      have hne : m ≠ k := by omega
      simp [hmk, hmk1, hacc'_bit m hm, hne]
    · by_cases hmeq : m = k
      · subst m
        have hlt1 : k < k + 1 := by omega
        have hnlt : ¬(k < k) := by omega
        simp [hlt1, hnlt, hacc'_bit k hk_lt]
      · have hnlt1 : ¬(m < k + 1) := by omega
        simp [hmk, hnlt1, hacc'_bit m hm, hmeq]

theorem buildSlicePeqWord_getLsbD (q : ByteArray) (qStart n b : Nat)
    (hqBnd : qStart + n ≤ q.size) (ch : UInt8) (k : Nat) (hk : k < 64) :
    (buildSlicePeqWord q qStart n b ch).getLsbD k =
      if hkn : 64 * b + k < n then
        ((subsliceBytes q qStart n)[64 * b + k]'(by rw [subsliceBytes_length q qStart n hqBnd]; exact hkn) == ch)
      else false := by
  unfold buildSlicePeqWord
  rw [buildSlicePeqWordLoop_getLsbD q qStart n (64 * b) 0 (by omega) hqBnd ch 0#64 k hk]
  simp only [Nat.not_lt_zero, ↓reduceIte, BitVec.getLsbD_zero, Bool.false_or]
  by_cases hkn : 64 * b + k < n
  · simp only [hkn, ↓reduceDIte]
    rw [subsliceBytes_getElem q qStart n (64 * b + k) hqBnd hkn]
    congr 2; omega
  · simp [hkn]

private def popcountFrom (w : BitVec 64) (k : Nat) : Nat :=
  if k < 64 then
    (if w.getLsbD k then 1 else 0) + popcountFrom w (k + 1)
  else
    0
termination_by 64 - k

private theorem popcount64Loop_eq_add (w : BitVec 64) (k acc : Nat) :
    popcount64Loop w k acc = acc + popcountFrom w k := by
  induction hrem : 64 - k generalizing k acc with
  | zero =>
    have hnlt : ¬(k < 64) := by omega
    unfold popcount64Loop popcountFrom
    simp [hnlt]
  | succ rem ih =>
    have hk_lt : k < 64 := by omega
    unfold popcount64Loop popcountFrom
    simp only [hk_lt, ↓reduceIte]
    rw [ih (k + 1) _ (by omega)]
    omega

private theorem popcountFrom_delta_sum (P M msk : BitVec 64) (col : Nat → Nat) (base rem k : Nat)
    (hrem_le : rem ≤ 64) (hk_le : k ≤ 64)
    (hMask : ∀ r, r < 64 → msk.getLsbD r = decide (r < rem))
    (hCol : ∀ r, r < rem →
      ((col (base + r + 1) : Int) - (col (base + r) : Int)) =
        deltaOfBits (P.getLsbD r) (M.getLsbD r)) :
    (Int.ofNat (popcountFrom (P &&& msk) k)) - (Int.ofNat (popcountFrom (M &&& msk) k)) =
      if k ≤ rem then
        (col (base + rem) : Int) - (col (base + k) : Int)
      else
        0 := by
  induction hcnt : 64 - k generalizing k with
  | zero =>
    have hkeq : k = 64 := by omega
    subst k
    unfold popcountFrom
    have hnlt : ¬(64 < 64) := by omega
    simp only [hnlt, ↓reduceIte, Int.ofNat_eq_natCast]
    by_cases h64 : 64 ≤ rem
    · have hreq : rem = 64 := by omega
      subst rem; simp
    · simp [h64]
  | succ cnt ih =>
    have hk_lt : k < 64 := by omega
    have hih := ih (k + 1) (by omega) (by omega)
    conv => lhs; arg 1; arg 1; unfold popcountFrom
    conv => lhs; arg 2; arg 1; unfold popcountFrom
    simp only [hk_lt, ↓reduceIte, BitVec.getLsbD_and, hMask k hk_lt]
    generalize popcountFrom (P &&& msk) (k + 1) = pNext at hih ⊢
    generalize popcountFrom (M &&& msk) (k + 1) = mNext at hih ⊢
    by_cases hkr : k < rem
    · have hk1_le : k + 1 ≤ rem := by omega
      have hkr_le : k ≤ rem := by omega
      have hstep := hCol k hkr
      have hassoc : base + (k + 1) = base + k + 1 := by omega
      rw [hassoc] at hih
      simp only [hkr, decide_true, Bool.and_true, hk1_le, hkr_le, ↓reduceIte,
                 Int.ofNat_eq_natCast, deltaOfBits] at hih hstep ⊢
      cases hp : P.getLsbD k <;> cases hm : M.getLsbD k <;>
        simp only [hp, hm, ↓reduceIte, Bool.false_eq_true, Nat.zero_add, Int.natCast_add, Int.natCast_one] at hstep ⊢ <;> omega
    · have hnk1 : ¬(k + 1 ≤ rem) := by omega
      simp only [hkr, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                 hnk1, Nat.zero_add, Int.ofNat_eq_natCast] at hih ⊢
      by_cases hkeq : k ≤ rem
      · have hreq : rem = k := by omega
        subst rem; simp only [Nat.le_refl, ↓reduceIte]; omega
      · simp only [hkeq, ↓reduceIte]; omega

private theorem popcountPrefix64_col_eq (P M : BitVec 64) (col : Nat → Nat) (base rem : Nat)
    (hrem_le : rem ≤ 64)
    (hCol : ∀ r, r < rem →
      ((col (base + r + 1) : Int) - (col (base + r) : Int)) =
        deltaOfBits (P.getLsbD r) (M.getLsbD r)) :
    (col base + popcountPrefix64 P rem) - popcountPrefix64 M rem = col (base + rem) := by
  unfold popcountPrefix64 popcount64
  rw [popcount64Loop_eq_add, popcount64Loop_eq_add, Nat.zero_add, Nat.zero_add]
  let msk : BitVec 64 := if rem ≥ 64 then BitVec.allOnes 64 else (1#64 <<< rem) - 1#64
  have hMask : ∀ r, r < 64 → msk.getLsbD r = decide (r < rem) := by
    intro r hr
    dsimp only [msk]
    by_cases h64 : rem ≥ 64
    · have hreq : rem = 64 := by omega
      subst rem
      simp only [Nat.le_refl, ↓reduceIte, hr, decide_true]
      exact BitVec.getLsbD_allOnes.trans (by simp [hr])
    · have hr_lt : rem < 64 := by omega
      simp only [h64, ↓reduceIte]
      exact prefixMask64_getLsbD rem r hr_lt hr
  have hsum := popcountFrom_delta_sum P M msk col base rem 0 hrem_le (by omega) hMask hCol
  simp only [Nat.zero_le, ↓reduceIte, Nat.add_zero, Int.ofNat_eq_natCast] at hsum
  change (col base + popcountFrom (P &&& msk) 0) - popcountFrom (M &&& msk) 0 = col (base + rem)
  omega

private theorem popcount64_col_eq (P M : BitVec 64) (col : Nat → Nat) (base : Nat)
    (hCol : ∀ r, r < 64 →
      ((col (base + r + 1) : Int) - (col (base + r) : Int)) =
        deltaOfBits (P.getLsbD r) (M.getLsbD r)) :
    (col base + popcount64 P) - popcount64 M = col (base + 64) := by
  have hp : popcount64 P = popcountPrefix64 P 64 := by
    unfold popcountPrefix64
    simp only [Nat.le_refl, ↓reduceIte, BitVec.and_allOnes]
  have hm : popcount64 M = popcountPrefix64 M 64 := by
    unfold popcountPrefix64
    simp only [Nat.le_refl, ↓reduceIte, BitVec.and_allOnes]
  rw [hp, hm]
  exact popcountPrefix64_col_eq P M col base 64 (Nat.le_refl _) hCol

private theorem advanceTopBlocksLoop_eq (vp vn : Array (BitVec 64)) (col : Nat → Nat)
    (n b bTarget : Nat)
    (hb_le : b ≤ bTarget) (hTarget_bnd : 64 * bTarget ≤ n)
    (hvpSz : vp.size = myersNumBlocks n) (hvnSz : vn.size = myersNumBlocks n)
    (hDelta : ∀ i (_hi : 64 * b ≤ i) (hin : i < n),
      ((col (i + 1) : Int) - (col i : Int)) =
        deltaOfBits ((vp[i / 64]'(by rw [hvpSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                    ((vn[i / 64]'(by rw [hvnSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))) :
    advanceTopBlocksLoop vp vn b bTarget (col (64 * b)) = col (64 * bTarget) := by
  induction hrem : bTarget - b generalizing b with
  | zero =>
    have hbeq : b = bTarget := by omega
    subst b
    unfold advanceTopBlocksLoop
    have hnlt : ¬(bTarget < bTarget) := by omega
    simp [hnlt]
  | succ rem ih =>
    have hb_lt : b < bTarget := by omega
    have hb_nBlk : b < myersNumBlocks n := by
      have : 64 * b < n := by omega
      have hdiv := div64_lt_myersNumBlocks (64 * b) n this
      simpa [show (64 * b) / 64 = b by omega] using hdiv
    have h1 : b < vp.size := by omega
    have h2 : b < vn.size := by omega
    unfold advanceTopBlocksLoop
    simp only [hb_lt, h1, h2, ↓reduceIte, ↓reduceDIte]
    have hBlkCol : ∀ r, r < 64 →
        ((col (64 * b + r + 1) : Int) - (col (64 * b + r) : Int)) =
          deltaOfBits ((vp[b]'h1).getLsbD r) ((vn[b]'h2).getLsbD r) := by
      intro r hr
      have hd := hDelta (64 * b + r) (by omega) (by omega)
      have hdiv : (64 * b + r) / 64 = b := by omega
      have hmod : (64 * b + r) % 64 = r := by omega
      simpa [hdiv, hmod] using hd
    have hstep := popcount64_col_eq (vp[b]'h1) (vn[b]'h2) col (64 * b) hBlkCol
    have hmul : 64 * b + 64 = 64 * (b + 1) := by omega
    rw [hstep, hmul]
    exact ih (b + 1) (by omega) (fun i hi hin => hDelta i (by omega) hin) (by omega)

private theorem bv_disj_bit (P M : BitVec 64) (hPM : P &&& M = 0#64) (k : Nat) :
    !(P.getLsbD k && M.getLsbD k) = true := by
  have hz : (P &&& M).getLsbD k = false := by rw [hPM]; simp
  rw [BitVec.getLsbD_and] at hz
  simp [hz]

/-- Single 64-row block step against `stepWindowColFn` on active block `b ∈ [bLo' .. bHi']`. -/
private theorem myersStep64_matches_window_block (q : ByteArray) (qStart n : Nat)
    (hqBnd : qStart + n ≤ q.size) (tByte : UInt8)
    (rTop rBot : Nat) (prev : Nat → Nat)
    (b : Nat) (hrTop_le : rTop ≤ 64 * b)
    (P M hinP hinN : BitVec 64)
    (hPM : P &&& M = 0#64)
    (hHinP : hinP &&& ~~~1#64 = 0#64)
    (hHinN : hinN &&& ~~~1#64 = 0#64)
    (hHinDisj : hinP &&& hinN = 0#64)
    (hBaseH : ((stepWindowColFn (subsliceBytes q qStart n) tByte rTop rBot prev (64 * b) : Int) -
               (prev (64 * b) : Int)) =
              deltaOfBits (hinP.getLsbD 0) (hinN.getLsbD 0))
    (hPrevV : ∀ k (_hk : k < 64) (_hidx : 64 * b + k < n) (_hbot : 64 * b + k + 1 ≤ rBot),
      ((prev (64 * b + k + 1) : Int) - (prev (64 * b + k) : Int)) =
        deltaOfBits (P.getLsbD k) (M.getLsbD k)) :
    let Eq := buildSlicePeqWord q qStart n b tByte
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    let cur := stepWindowColFn (subsliceBytes q qStart n) tByte rTop rBot prev
    (Pout &&& Mout = 0#64) ∧
    (Ph &&& Mh = 0#64) ∧
    (∀ k (_hk : k < 64) (_hidx : 64 * b + k < n) (_hbot : 64 * b + k + 1 ≤ rBot),
      ((cur (64 * b + k + 1) : Int) - (prev (64 * b + k + 1) : Int)) =
        deltaOfBits (Ph.getLsbD k) (Mh.getLsbD k) ∧
      ((cur (64 * b + k + 1) : Int) - (cur (64 * b + k) : Int)) =
        deltaOfBits (Pout.getLsbD k) (Mout.getLsbD k)) := by
  intro Eq
  rcases hStep : myersStep64 P M Eq hinP hinN with ⟨Pout, Mout, Ph, Mh⟩
  dsimp only
  let qs := subsliceBytes q qStart n
  have hqs_len : qs.length = n := subsliceBytes_length q qStart n hqBnd
  let cur := stepWindowColFn qs tByte rTop rBot prev
  have hDisjPair : Pout &&& Mout = 0#64 ∧ Ph &&& Mh = 0#64 := by
    simpa [hStep] using myersStep64_disjoint P M Eq hinP hinN hPM hHinP hHinN hHinDisj
  refine ⟨hDisjPair.1, hDisjPair.2, ?_⟩
  intro k hk hidx hbot
  induction k with
  | zero =>
    have hL0 := myersStep64_lane0 P M Eq hinP hinN hPM hHinP hHinN hHinDisj
    rw [hStep] at hL0; dsimp only at hL0
    rcases hL0 with ⟨hPh0, hMh0, hPv0, hMv0⟩
    have hEq0 : Eq.getLsbD 0 = ((qs[64 * b]'(by omega)) == tByte) := by
      have hp := buildSlicePeqWord_getLsbD q qStart n b hqBnd tByte 0 (by decide)
      have hb0 : 64 * b < n := by omega
      simpa [Eq, qs, hb0] using hp
    have hnot_top : ¬(64 * b + 1 ≤ rTop) := by omega
    have hb_lt_qs : 64 * b < qs.length := by omega
    have hbot0 : 64 * b + 1 ≤ rBot := by omega
    have hcur_rec : cur (64 * b + 1) =
        min (prev (64 * b) + if (qs[64 * b]'hb_lt_qs == tByte) = true then 0 else 1)
            (min (cur (64 * b) + 1) (prev (64 * b + 1) + 1)) := by
      dsimp only [cur]
      simp only [stepWindowColFn, hnot_top, ↓reduceIte, hb_lt_qs, ↓reduceDIte, hbot0]
    have hdp := scalarCell_dp_step
      (prev (64 * b)) (prev (64 * b + 1)) (cur (64 * b))
      (P.getLsbD 0) (M.getLsbD 0) (Eq.getLsbD 0) (hinP.getLsbD 0) (hinN.getLsbD 0)
      (bv_disj_bit P M hPM 0) (bv_disj_bit hinP hinN hHinDisj 0)
      (hPrevV 0 (by decide) hidx hbot) hBaseH
    dsimp only at hdp
    rw [← hPh0, ← hMh0, ← hPv0, ← hMv0, hEq0, ← hcur_rec] at hdp
    simpa using ⟨hdp.2.2.1, hdp.2.2.2⟩
  | succ k' ih =>
    have hk'_lt63 : k' < 63 := by omega
    rcases ih (by omega) (by omega) (by omega) with ⟨hPrevH_k, _⟩
    have hLs := myersStep64_lane_succ P M Eq hinP hinN k' hk'_lt63 hPM hHinP hHinN hHinDisj
    rw [hStep] at hLs; dsimp only at hLs
    rcases hLs with ⟨hPhS, hMhS, hPvS, hMvS⟩
    have hEqS : Eq.getLsbD (k' + 1) = ((qs[64 * b + (k' + 1)]'(by omega)) == tByte) := by
      have hp := buildSlicePeqWord_getLsbD q qStart n b hqBnd tByte (k' + 1) hk
      simpa [Eq, qs, hidx] using hp
    have hnot_top : ¬(64 * b + (k' + 1) + 1 ≤ rTop) := by omega
    have hlt_qs : 64 * b + (k' + 1) < qs.length := by omega
    have hcur_rec : cur (64 * b + (k' + 1) + 1) =
        min (prev (64 * b + (k' + 1)) + if (qs[64 * b + (k' + 1)]'hlt_qs == tByte) = true then 0 else 1)
            (min (cur (64 * b + (k' + 1)) + 1) (prev (64 * b + (k' + 1) + 1) + 1)) := by
      dsimp only [cur]
      simp only [stepWindowColFn, hnot_top, ↓reduceIte, hlt_qs, ↓reduceDIte, hbot]
    have hassoc : 64 * b + k' + 1 = 64 * b + (k' + 1) := by omega
    have hdp := scalarCell_dp_step
      (prev (64 * b + (k' + 1))) (prev (64 * b + (k' + 1) + 1)) (cur (64 * b + (k' + 1)))
      (P.getLsbD (k' + 1)) (M.getLsbD (k' + 1)) (Eq.getLsbD (k' + 1))
      (Ph.getLsbD k') (Mh.getLsbD k')
      (bv_disj_bit P M hPM (k' + 1)) (bv_disj_bit Ph Mh hDisjPair.2 k')
      (hPrevV (k' + 1) hk hidx hbot) (by simpa [hassoc] using hPrevH_k)
    dsimp only at hdp
    rw [← hPhS, ← hMhS, ← hPvS, ← hMvS, hEqS, ← hcur_rec] at hdp
    exact ⟨hdp.2.2.1, hdp.2.2.2⟩

private theorem simdAbsDiff_eq_natAbsDiff (n m : Nat) :
    simdAbsDiff n m = natAbsDiff n m := by
  unfold simdAbsDiff natAbsDiff; split <;> omega

private theorem simdUkkonenRowMin_eq (n m T j : Nat) :
    simdUkkonenRowMin n m T j = ukkonenRowMin n m T j := by
  unfold simdUkkonenRowMin ukkonenRowMin simdUkkonenDiagBounds ukkonenDiagBounds
  rw [simdAbsDiff_eq_natAbsDiff]

private theorem simdUkkonenRowMax_eq (n m T j : Nat) :
    simdUkkonenRowMax n m T j = ukkonenRowMax n m T j := by
  unfold simdUkkonenRowMax ukkonenRowMax simdUkkonenDiagBounds ukkonenDiagBounds
  rw [simdAbsDiff_eq_natAbsDiff]

private theorem ukkonenRowMin_mono (n m T j : Nat) :
    ukkonenRowMin n m T j ≤ ukkonenRowMin n m T (j + 1) := by
  unfold ukkonenRowMin
  rcases ukkonenDiagBounds n m T with ⟨dMin, dMax⟩
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  split <;> split <;> omega

private theorem ukkonenRowMax_mono (n m T j : Nat) :
    ukkonenRowMax n m T j ≤ ukkonenRowMax n m T (j + 1) := by
  unfold ukkonenRowMax
  rcases ukkonenDiagBounds n m T with ⟨dMin, dMax⟩
  dsimp only
  simp only [Int.ofNat_eq_natCast]
  split <;> split <;> omega

private theorem ukkonenRowMin_le_n (n m T j : Nat) (hj : j ≤ m) :
    ukkonenRowMin n m T j ≤ n := by
  unfold ukkonenRowMin ukkonenDiagBounds natAbsDiff
  by_cases hle : n ≤ m <;> simp only [hle, ↓reduceIte, Int.ofNat_eq_natCast] <;> split <;> omega

private theorem ukkonenRowMax_le_n (n m T j : Nat) :
    ukkonenRowMax n m T j ≤ n := by
  unfold ukkonenRowMax
  rcases ukkonenDiagBounds n m T with ⟨_, dMax⟩
  dsimp only; split <;> omega

private theorem ukkonenRowMin_le_Max (n m T j : Nat) (hj : j ≤ m) :
    ukkonenRowMin n m T j ≤ ukkonenRowMax n m T j := by
  unfold ukkonenRowMin ukkonenRowMax ukkonenDiagBounds natAbsDiff
  by_cases hle : n ≤ m <;> simp only [hle, ↓reduceIte, Int.ofNat_eq_natCast] <;>
    split <;> split <;> omega

private theorem ukkonenRowMax_at_m (n m T : Nat) (hnm : natAbsDiff n m ≤ T) :
    ukkonenRowMax n m T m = n := by
  unfold ukkonenRowMax ukkonenDiagBounds natAbsDiff at *
  by_cases hle : n ≤ m <;> simp only [hle, ↓reduceIte, Int.ofNat_eq_natCast] <;> split <;> omega

/-- Pure active-block schedules `bLoAt`, `bHiAt`, `rTopAt`, `rBotAt` for `myersBandedColsLoop`. -/
private def bLoAt (n m T nBlk : Nat) : Nat → Nat
  | 0     => 0
  | j + 1 =>
    let rMin := ukkonenRowMin n m T (j + 1)
    let reqLo := if rMin == 0 then 0 else min (nBlk - 1) ((rMin - 1) / 64)
    max (bLoAt n m T nBlk j) reqLo

private def bHiAt (n m T nBlk : Nat) : Nat → Nat
  | 0     => 0
  | j + 1 =>
    let rMax := ukkonenRowMax n m T (j + 1)
    max (bLoAt n m T nBlk (j + 1)) (min (nBlk - 1) (rMax / 64))

private theorem bLoAt_eq_reqLo (n m T : Nat) (hn : 1 ≤ n) :
    let nBlk := myersNumBlocks n
    ∀ j, j ≤ m →
      bLoAt n m T nBlk j =
        if j == 0 then 0
        else
          let rMin := ukkonenRowMin n m T j
          if rMin == 0 then 0 else (rMin - 1) / 64 := by
  intro nBlk j
  induction j with
  | zero => intro _; rfl
  | succ j' ih =>
    intro hj
    have hprev := ih (by omega)
    unfold bLoAt
    have hr_le_n := ukkonenRowMin_le_n n m T (j' + 1) hj
    have hdiv_lt : (ukkonenRowMin n m T (j' + 1) - 1) / 64 ≤ nBlk - 1 := by
      dsimp only [nBlk, myersNumBlocks]; omega
    have hmin_eq : min (nBlk - 1) ((ukkonenRowMin n m T (j' + 1) - 1) / 64) =
        (ukkonenRowMin n m T (j' + 1) - 1) / 64 := Nat.min_eq_right hdiv_lt
    have hnz : (j' + 1 == 0) = false := rfl
    simp only [hnz, Bool.false_eq_true, ↓reduceIte, hmin_eq, hprev]
    cases j' with
    | zero => simp
    | succ j'' =>
      have hnz' : (j'' + 1 == 0) = false := rfl
      simp only [hnz', Bool.false_eq_true, ↓reduceIte]
      have hmono := ukkonenRowMin_mono n m T (j'' + 1)
      by_cases hz1 : (ukkonenRowMin n m T (j'' + 1) == 0) = true
      · simp [hz1]
      · have hpos1 : 0 < ukkonenRowMin n m T (j'' + 1) := by
          have : ukkonenRowMin n m T (j'' + 1) ≠ 0 := fun h => hz1 (beq_iff_eq.mpr h)
          omega
        have hpos2 : (ukkonenRowMin n m T (j'' + 1 + 1) == 0) = false :=
          beq_false_of_ne (by omega)
        simp only [hz1, hpos2, Bool.false_eq_true, ↓reduceIte]
        omega

private theorem bHiAt_mono (n m T : Nat) (_hn : 1 ≤ n) :
    let nBlk := myersNumBlocks n
    ∀ j, j + 1 ≤ m → j ≥ 1 → bHiAt n m T nBlk j ≤ bHiAt n m T nBlk (j + 1) := by
  intro nBlk j hj hj1
  cases j with
  | zero => omega
  | succ j' =>
    have hlo_mono : bLoAt n m T nBlk (j' + 1) ≤ bLoAt n m T nBlk (j' + 1 + 1) := by
      conv => rhs; unfold bLoAt
      dsimp only
      omega
    have hmax_mono := ukkonenRowMax_mono n m T (j' + 1)
    unfold bHiAt
    dsimp only
    omega

private theorem bLoAt_le_rMax_div (n m T : Nat) (hn : 1 ≤ n) (j : Nat)
    (hj1 : 1 ≤ j) (hjm : j ≤ m) :
    let nBlk := myersNumBlocks n
    bLoAt n m T nBlk j ≤ min (nBlk - 1) (ukkonenRowMax n m T j / 64) := by
  intro nBlk
  rw [bLoAt_eq_reqLo n m T hn j hjm]
  have hnz : (j == 0) = false := beq_false_of_ne (by omega)
  simp only [hnz, Bool.false_eq_true, ↓reduceIte]
  have hle_max := ukkonenRowMin_le_Max n m T j hjm
  have hr_le_n := ukkonenRowMin_le_n n m T j hjm
  dsimp only [nBlk, myersNumBlocks]
  split <;> omega

private def pureBandedWinCol (qs ts : List UInt8) (n m T nBlk : Nat) : Nat → (Nat → Nat)
  | 0 => fun i => i
  | j + 1 =>
    if hj : j < ts.length then
      let rTop := 64 * bLoAt n m T nBlk (j + 1)
      let rBot := min n (64 * (bHiAt n m T nBlk (j + 1) + 1))
      stepWindowColFn qs (ts[j]'hj) rTop rBot (pureBandedWinCol qs ts n m T nBlk j)
    else
      pureBandedWinCol qs ts n m T nBlk j

private theorem stepBandedBlocksLoop_matches (q : ByteArray) (qStart n : Nat)
    (hqBnd : qStart + n ≤ q.size) (_hn : 1 ≤ n)
    (tByte : UInt8) (bLo' bHi' : Nat)
    (hLoHi : bLo' ≤ bHi') (hHiLt : bHi' < myersNumBlocks n)
    (prev : Nat → Nat)
    (vp vn : Array (BitVec 64))
    (hvpSz : vp.size = myersNumBlocks n) (hvnSz : vn.size = myersNumBlocks n)
    (hDisj : ∀ r (hr : r < myersNumBlocks n), (vp[r]'(by omega)) &&& (vn[r]'(by omega)) = 0#64)
    (hPrevDelta : ∀ i (_hi : 64 * bLo' ≤ i) (hin : i < n),
      ((prev (i + 1) : Int) - (prev i : Int)) =
        deltaOfBits ((vp[i / 64]'(by rw [hvpSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                    ((vn[i / 64]'(by rw [hvnSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64)))
    (hUntouched : ∀ r (_hr1 : bHi' < r) (hr2 : r < myersNumBlocks n),
      vp[r]'(by omega) = BitVec.allOnes 64 ∧ vn[r]'(by omega) = 0#64) :
    let rTop := 64 * bLo'
    let rBot := min n (64 * (bHi' + 1))
    let cur := stepWindowColFn (subsliceBytes q qStart n) tByte rTop rBot prev
    let (vpF, vnF) := stepBandedBlocksLoop q qStart n tByte bLo' bHi' 1#64 0#64 vp vn
    ∃ (hvpFSz : vpF.size = myersNumBlocks n) (hvnFSz : vnF.size = myersNumBlocks n),
      (∀ r (_hr : r < myersNumBlocks n), (vpF[r]'(by omega)) &&& (vnF[r]'(by omega)) = 0#64) ∧
      (∀ r (_hr1 : bHi' < r) (hr2 : r < myersNumBlocks n),
        vpF[r]'(by omega) = BitVec.allOnes 64 ∧ vnF[r]'(by omega) = 0#64) ∧
      (∀ i (_hi : 64 * bLo' ≤ i) (hin : i < n),
        ((cur (i + 1) : Int) - (cur i : Int)) =
          deltaOfBits ((vpF[i / 64]'(by rw [hvpFSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                      ((vnF[i / 64]'(by rw [hvnFSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))) := by
  intro rTop rBot cur
  let nBlk := myersNumBlocks n
  have hloop : ∀ (cnt b : Nat) (_hLo : bLo' ≤ b) (_hb_le : b ≤ bHi' + 1) (_hcnt : (bHi' + 1) - b = cnt)
      (hinP hinN : BitVec 64)
      (vpC vnC : Array (BitVec 64))
      (hvpCSz : vpC.size = nBlk) (hvnCSz : vnC.size = nBlk)
      (hHinP : hinP &&& ~~~1#64 = 0#64)
      (hHinN : hinN &&& ~~~1#64 = 0#64)
      (hHinDisj : hinP &&& hinN = 0#64)
      (hCarry : b ≤ bHi' →
        ((cur (64 * b) : Int) - (prev (64 * b) : Int)) =
          deltaOfBits (hinP.getLsbD 0) (hinN.getLsbD 0))
      (hDisjC : ∀ r (_hr : r < nBlk), (vpC[r]'(by omega)) &&& (vnC[r]'(by omega)) = 0#64)
      (hSuffSame : ∀ r (_hr1 : b ≤ r) (hr2 : r < nBlk),
        vpC[r]'(by omega) = vp[r]'(by omega) ∧ vnC[r]'(by omega) = vn[r]'(by omega))
      (hPrefDelta : ∀ i (_hi1 : 64 * bLo' ≤ i) (_hi2 : i < 64 * b) (hin : i < n),
        ((cur (i + 1) : Int) - (cur i : Int)) =
          deltaOfBits ((vpC[i / 64]'(by rw [hvpCSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                      ((vnC[i / 64]'(by rw [hvnCSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))),
      let (vpF, vnF) := stepBandedBlocksLoop q qStart n tByte b bHi' hinP hinN vpC vnC
      ∃ (hvpFSz : vpF.size = nBlk) (hvnFSz : vnF.size = nBlk),
        (∀ r (_hr : r < nBlk), (vpF[r]'(by omega)) &&& (vnF[r]'(by omega)) = 0#64) ∧
        (∀ r (_hr1 : bHi' < r) (hr2 : r < nBlk),
          vpF[r]'(by omega) = BitVec.allOnes 64 ∧ vnF[r]'(by omega) = 0#64) ∧
        (∀ i (_hi : 64 * bLo' ≤ i) (hin : i < n),
          ((cur (i + 1) : Int) - (cur i : Int)) =
            deltaOfBits ((vpF[i / 64]'(by rw [hvpFSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                        ((vnF[i / 64]'(by rw [hvnFSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))) := by
    intro cnt
    induction cnt with
    | zero =>
      intro b hLo hb_le hcnt hinP hinN vpC vnC hvpCSz hvnCSz _ _ _ _ hDisjC hSuffSame hPrefDelta
      have hbeq : b = bHi' + 1 := by omega
      subst b
      unfold stepBandedBlocksLoop
      have hnle : ¬(bHi' + 1 ≤ bHi') := by omega
      simp only [hnle, ↓reduceIte]
      refine ⟨hvpCSz, hvnCSz, hDisjC, ?_, ?_⟩
      · intro r hr1 hr2
        rcases hSuffSame r (by omega) hr2 with ⟨e1, e2⟩
        rw [e1, e2]; exact hUntouched r hr1 hr2
      · intro i hi1 hin
        by_cases hi2 : i < 64 * (bHi' + 1)
        · exact hPrefDelta i hi1 hi2 hin
        · -- `i >= 64 * (bHi' + 1) >= rBot`, so `cur (i + 1) = cur i + 1` and block `i / 64 > bHi'` is untouched `(allOnes, 0)`!
          have hdiv_gt : bHi' < i / 64 := by omega
          have hdiv_lt : i / 64 < nBlk := div64_lt_myersNumBlocks i n hin
          rcases hSuffSame (i / 64) (by omega) hdiv_lt with ⟨e1, e2⟩
          rcases hUntouched (i / 64) hdiv_gt hdiv_lt with ⟨u1, u2⟩
          have hnot_top : ¬(i + 1 ≤ rTop) := by dsimp only [rTop]; omega
          have hqs_lt : i < (subsliceBytes q qStart n).length := by
            rw [subsliceBytes_length q qStart n hqBnd]; exact hin
          have hnot_bot : ¬(i + 1 ≤ rBot) := by dsimp only [rBot]; omega
          have hcur_step : cur (i + 1) = cur i + 1 := by
            dsimp only [cur]
            simp only [stepWindowColFn, hnot_top, ↓reduceIte, hqs_lt, ↓reduceDIte, hnot_bot]
          have hmod_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
          have hz0 : (0#64 : BitVec 64).getLsbD (i % 64) = false := by simp
          change ((cur (i + 1) : Int) - (cur i : Int)) = _
          rw [e1, e2, u1, u2, hcur_step, BitVec.getLsbD_allOnes, hz0]
          simp only [hmod_lt, decide_true, deltaOfBits, ↓reduceIte, Bool.false_eq_true,
                     Int.natCast_add, Int.natCast_one]
          omega
    | succ cnt' ih =>
      intro b hLo hb_le hcnt hinP hinN vpC vnC hvpCSz hvnCSz hHinP hHinN hHinDisj hCarry hDisjC hSuffSame hPrefDelta
      have hb_hi : b ≤ bHi' := by omega
      have hb_nBlk : b < nBlk := by omega
      have h1 : b < vpC.size := by omega
      have h2 : b < vnC.size := by omega
      rcases hSuffSame b (Nat.le_refl _) hb_nBlk with ⟨evp, evn⟩
      have hPM : (vpC[b]'h1) &&& (vnC[b]'h2) = 0#64 := by
        rw [evp, evn]; exact hDisj b hb_nBlk
      have hPrevV_b : ∀ k (_hk : k < 64) (_hidx : 64 * b + k < n) (_hbot : 64 * b + k + 1 ≤ rBot),
          ((prev (64 * b + k + 1) : Int) - (prev (64 * b + k) : Int)) =
            deltaOfBits ((vpC[b]'h1).getLsbD k) ((vnC[b]'h2).getLsbD k) := by
        intro k _ hidx _
        have hd := hPrevDelta (64 * b + k) (by omega) hidx
        have hdiv : (64 * b + k) / 64 = b := by omega
        have hmod : (64 * b + k) % 64 = k := by omega
        simpa [hdiv, hmod, evp, evn] using hd
      have hBlk := myersStep64_matches_window_block q qStart n hqBnd tByte rTop rBot prev b
        (by dsimp only [rTop]; omega) (vpC[b]'h1) (vnC[b]'h2) hinP hinN
        hPM hHinP hHinN hHinDisj (hCarry hb_hi) hPrevV_b
      dsimp only at hBlk
      let resStep := myersStep64 (vpC[b]'h1) (vnC[b]'h2) (buildSlicePeqWord q qStart n b tByte) hinP hinN
      let Pout := resStep.1
      let Mout := resStep.2.1
      let Ph := resStep.2.2.1
      let Mh := resStep.2.2.2
      have hStepEta : myersStep64 (vpC[b]'h1) (vnC[b]'h2) (buildSlicePeqWord q qStart n b tByte) hinP hinN =
          (Pout, Mout, Ph, Mh) := rfl
      rw [hStepEta] at hBlk; dsimp only at hBlk
      rcases hBlk with ⟨hDisjOut, hDisjH, hLanes⟩
      let vpC' := vpC.setIfInBounds b Pout
      let vnC' := vnC.setIfInBounds b Mout
      have hStepLoop : stepBandedBlocksLoop q qStart n tByte b bHi' hinP hinN vpC vnC =
          stepBandedBlocksLoop q qStart n tByte (b + 1) bHi' ((Ph >>> 63) &&& 1#64) ((Mh >>> 63) &&& 1#64) vpC' vnC' := by
        conv => lhs; unfold stepBandedBlocksLoop
        simp only [hb_hi, h1, h2, ↓reduceIte, ↓reduceDIte]
        rfl
      dsimp only; rw [hStepLoop]
      have hvpC'Sz : vpC'.size = nBlk := by simp [vpC', hvpCSz]
      have hvnC'Sz : vnC'.size = nBlk := by simp [vnC', hvnCSz]
      rcases carry63_props Ph Mh hDisjH with ⟨hNP, hNN, hNDisj, hNP0, hNN0⟩
      have hCarryNext : b + 1 ≤ bHi' →
          ((cur (64 * (b + 1)) : Int) - (prev (64 * (b + 1)) : Int)) =
            deltaOfBits (((Ph >>> 63) &&& 1#64).getLsbD 0) (((Mh >>> 63) &&& 1#64).getLsbD 0) := by
        intro hb1_le
        have hidx63 : 64 * b + 63 < n := by
          dsimp only [nBlk, myersNumBlocks] at hHiLt; omega
        have hbot63 : 64 * b + 63 + 1 ≤ rBot := by
          dsimp only [rBot]; omega
        have hl63 := (hLanes 63 (by decide) hidx63 hbot63).1
        have hmul : 64 * b + 63 + 1 = 64 * (b + 1) := by omega
        rw [hNP0, hNN0, ← hmul]
        exact hl63
      have hDisjC' : ∀ r (_hr : r < nBlk), (vpC'[r]'(by omega)) &&& (vnC'[r]'(by omega)) = 0#64 := by
        intro r hr
        by_cases hrb : b = r
        · subst hrb
          rw [Array.getElem_setIfInBounds_self, Array.getElem_setIfInBounds_self]
          exact hDisjOut
        · rw [Array.getElem_setIfInBounds_ne (by omega) hrb,
              Array.getElem_setIfInBounds_ne (by omega) hrb]
          exact hDisjC r hr
      have hSuff' : ∀ r (_hr1 : b + 1 ≤ r) (hr2 : r < nBlk),
          vpC'[r]'(by omega) = vp[r]'(by omega) ∧ vnC'[r]'(by omega) = vn[r]'(by omega) := by
        intro r hr1 hr2
        have hne : b ≠ r := by omega
        rw [Array.getElem_setIfInBounds_ne (by omega) hne,
            Array.getElem_setIfInBounds_ne (by omega) hne]
        exact hSuffSame r (by omega) hr2
      have hPref' : ∀ i (_hi1 : 64 * bLo' ≤ i) (_hi2 : i < 64 * (b + 1)) (hin : i < n),
          ((cur (i + 1) : Int) - (cur i : Int)) =
            deltaOfBits ((vpC'[i / 64]'(by rw [hvpC'Sz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                        ((vnC'[i / 64]'(by rw [hvnC'Sz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64)) := by
        intro i hi1 hi2 hin
        by_cases hib : i < 64 * b
        · have hne : b ≠ i / 64 := by omega
          have hdiv_lt : i / 64 < vpC.size := by rw [hvpCSz]; exact div64_lt_myersNumBlocks i n hin
          have hdiv_lt_n : i / 64 < vnC.size := by rw [hvnCSz]; exact div64_lt_myersNumBlocks i n hin
          rw [Array.getElem_setIfInBounds_ne hdiv_lt hne,
              Array.getElem_setIfInBounds_ne hdiv_lt_n hne]
          exact hPrefDelta i hi1 hib hin
        · have hdiv_eq : i / 64 = b := by omega
          have hk_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
          have hid : 64 * b + (i % 64) = i := by have := Nat.div_add_mod i 64; omega
          have hbot_i : 64 * b + (i % 64) + 1 ≤ rBot := by dsimp only [rBot]; omega
          have hl := (hLanes (i % 64) hk_lt (by omega) hbot_i).2
          have hg1 : vpC'[i / 64]'(by omega) = Pout := by
            simp only [vpC', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          have hg2 : vnC'[i / 64]'(by omega) = Mout := by
            simp only [vnC', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          rw [hg1, hg2]
          simpa [hid] using hl
      exact ih (b + 1) (by omega) (by omega) (by omega) _ _ vpC' vnC' hvpC'Sz hvnC'Sz
        hNP hNN hNDisj hCarryNext hDisjC' hSuff' hPref'
  have hCarry0 : bLo' ≤ bHi' →
      ((cur (64 * bLo') : Int) - (prev (64 * bLo') : Int)) =
        deltaOfBits ((1#64 : BitVec 64).getLsbD 0) ((0#64 : BitVec 64).getLsbD 0) := by
    intro _
    have hcur0 : cur (64 * bLo') = prev (64 * bLo') + 1 := by
      dsimp only [cur, rTop]
      cases h64 : 64 * bLo' with
      | zero => rfl
      | succ z =>
        have hle : z + 1 ≤ z + 1 := Nat.le_refl _
        simp only [stepWindowColFn, hle, ↓reduceIte]
    have hd1 : deltaOfBits ((1#64 : BitVec 64).getLsbD 0) ((0#64 : BitVec 64).getLsbD 0) = 1 := by decide
    rw [hcur0, hd1]; omega
  exact hloop (bHi' + 1 - bLo') bLo' (Nat.le_refl _) (by omega) rfl
    1#64 0#64 vp vn hvpSz hvnSz (by decide) (by decide) (by decide) hCarry0
    hDisj (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ hi1 hi2 _ => by omega)

/-- **Primitive 9 Certification Theorem (`myersBandedScore_certified`)**:
    `Simd.myersBandedScore` returns `res ≤ maxDist` iff `IsOptimalEditDistance qsSlice tsSlice res.toNat`,
    and whenever `maxDist < res` (with `maxDist < UInt64.size - 1`), every optimal distance `d`
    strictly exceeds `maxDist` (`maxDist.toNat < d`)! -/
theorem myersBandedScore_certified (q : ByteArray) (qStart n : Nat)
    (t : ByteArray) (tStart m : Nat) (maxDist : UInt64)
    (hqBnd : qStart + n ≤ q.size) (htBnd : tStart + m ≤ t.size)
    (hSzU64 : q.size < UInt64.size ∧ t.size < UInt64.size)
    (hMaxU64 : maxDist.toNat + 1 < UInt64.size) :
    let res := Simd.myersBandedScore q (UInt64.ofNat qStart) (UInt64.ofNat n)
                                     t (UInt64.ofNat tStart) (UInt64.ofNat m) maxDist
    let qs := subsliceBytes q qStart n
    let ts := subsliceBytes t tStart m
    (res.toNat ≤ maxDist.toNat → IsOptimalEditDistance qs ts res.toNat) ∧
    (maxDist.toNat < res.toNat → ∀ d, IsOptimalEditDistance qs ts d → maxDist.toNat < d) := by
  intro res qs ts
  have hqs_u : (UInt64.ofNat qStart).toNat = qStart := UInt64.toNat_ofNat_of_lt (by omega)
  have hql_u : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (by omega)
  have hts_u : (UInt64.ofNat tStart).toNat = tStart := UInt64.toNat_ofNat_of_lt (by omega)
  have htl_u : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt (by omega)
  have hqs_len : qs.length = n := subsliceBytes_length q qStart n hqBnd
  have hts_len : ts.length = m := subsliceBytes_length t tStart m htBnd
  let T := maxDist.toNat
  have hmax_ne : (maxDist == UInt64.ofNat (UInt64.size - 1)) = false := by
    apply beq_false_of_ne
    intro heq
    have hcon := congrArg UInt64.toNat heq
    have hval : (UInt64.ofNat (UInt64.size - 1)).toNat = UInt64.size - 1 := by decide
    rw [hval] at hcon
    omega
  have hexc_nat : (maxDist + 1).toNat = T + 1 := u64_add1_toNat hMaxU64
  have hres_def : res = (
      let exceeded := maxDist + 1
      if simdAbsDiff n m > T then exceeded
      else if n == 0 then (if m ≤ T then m.toUInt64 else exceeded)
      else if m == 0 then (if n ≤ T then n.toUInt64 else exceeded)
      else
        let nBlk := myersNumBlocks n
        let vp0 := Array.replicate nBlk (BitVec.allOnes 64)
        let vn0 := Array.replicate nBlk 0#64
        let (bLoEnd, topEnd, vpEnd, vnEnd) :=
          myersBandedColsLoop q qStart n t tStart m T nBlk 0 0 0 vp0 vn0
        let scoreBeforeLast := advanceTopBlocksLoop vpEnd vnEnd bLoEnd (nBlk - 1) topEnd
        let remBits := n - 64 * (nBlk - 1)
        let pLast := if h1 : nBlk - 1 < vpEnd.size then vpEnd[nBlk - 1]'h1 else BitVec.allOnes 64
        let mLast := if h2 : nBlk - 1 < vnEnd.size then vnEnd[nBlk - 1]'h2 else 0#64
        let finalDist := (scoreBeforeLast + popcountPrefix64 pLast remBits) - popcountPrefix64 mLast remBits
        if finalDist ≤ T then finalDist.toUInt64 else exceeded) := by
    dsimp only [res, T]; unfold Simd.myersBandedScore myersBandedScoreCore
    rw [hqs_u, hql_u, hts_u, htl_u]
    simp only [Nat.min_eq_left (by omega : qStart ≤ q.size),
               Nat.min_eq_left (by omega : n ≤ q.size - qStart),
               Nat.min_eq_left (by omega : tStart ≤ t.size),
               Nat.min_eq_left (by omega : m ≤ t.size - tStart),
               hmax_ne, Bool.false_eq_true, ↓reduceIte]
  have habs_eq : simdAbsDiff n m = natAbsDiff n m := simdAbsDiff_eq_natAbsDiff n m
  by_cases hnm : simdAbsDiff n m > T
  · rw [hres_def]; simp only [hnm, ↓reduceIte, hexc_nat]
    constructor
    · intro hle; omega
    · intro _ d ⟨⟨tr, hv, hc⟩, _⟩
      have hd_lb := hv.length_dist_le_cost
      rw [hqs_len, hts_len] at hd_lb
      rw [habs_eq] at hnm; unfold natAbsDiff at hnm
      omega
  · by_cases hn0 : (n == 0) = true
    · have hnz : n = 0 := beq_iff_eq.mp hn0
      have hqs_nil : qs = [] := List.eq_nil_iff_length_eq_zero.mpr (hqs_len.trans hnz)
      rw [hres_def]; simp only [hnm, hn0, ↓reduceIte]
      by_cases hmT : m ≤ T
      · have hmu : m.toUInt64.toNat = m := UInt64.toNat_ofNat_of_lt (by omega)
        simp only [hmT, ↓reduceIte, hmu]
        refine ⟨fun _ => ?_, fun hlt => by omega⟩
        rw [hqs_nil, ← hts_len]
        exact IsOptimalEditDistance.empty_left ts
      · simp only [hmT, ↓reduceIte, hexc_nat]
        refine ⟨fun hle => by omega, fun _ d hdOpt => ?_⟩
        rw [hqs_nil] at hdOpt
        have heq := IsOptimalEditDistance.unique hdOpt (IsOptimalEditDistance.empty_left ts)
        rw [hts_len] at heq; omega
    · by_cases hm0 : (m == 0) = true
      · have hmz : m = 0 := beq_iff_eq.mp hm0
        have hts_nil : ts = [] := List.eq_nil_iff_length_eq_zero.mpr (hts_len.trans hmz)
        rw [hres_def]; simp only [hnm, hn0, hm0, Bool.false_eq_true, ↓reduceIte]
        by_cases hnT : n ≤ T
        · have hnu : n.toUInt64.toNat = n := UInt64.toNat_ofNat_of_lt (by omega)
          simp only [hnT, ↓reduceIte, hnu]
          refine ⟨fun _ => ?_, fun hlt => by omega⟩
          rw [hts_nil, ← hqs_len]
          exact IsOptimalEditDistance.empty_right qs
        · simp only [hnT, ↓reduceIte, hexc_nat]
          refine ⟨fun hle => by omega, fun _ d hdOpt => ?_⟩
          rw [hts_nil] at hdOpt
          have heq := IsOptimalEditDistance.unique hdOpt (IsOptimalEditDistance.empty_right qs)
          rw [hqs_len] at heq; omega
      · -- Main active-block case: `n ≥ 1`, `m ≥ 1`, `natAbsDiff n m ≤ T`!
        have hn_pos : 1 ≤ n := by
          have : n ≠ 0 := fun h => hn0 (beq_iff_eq.mpr h)
          omega
        have hm_pos : 1 ≤ m := by
          have : m ≠ 0 := fun h => hm0 (beq_iff_eq.mpr h)
          omega
        have hnm_le : natAbsDiff n m ≤ T := by rw [← habs_eq]; omega
        let nBlk := myersNumBlocks n
        have hnBlk_pos : 1 ≤ nBlk := by dsimp only [nBlk, myersNumBlocks]; omega
        let winCol := pureBandedWinCol qs ts n m T nBlk
        -- Prove loop invariant across columns `j = 0 .. m`
        have hCols : ∀ (rem j : Nat) (_hj : j ≤ m) (_hrem : m - j = rem)
            (vp vn : Array (BitVec 64))
            (hvpSz : vp.size = nBlk) (hvnSz : vn.size = nBlk)
            (hDisj : ∀ r (_hr : r < nBlk), (vp[r]'(by omega)) &&& (vn[r]'(by omega)) = 0#64)
            (hUntouched : ∀ r (_hr1 : (if j == 0 then 0 else bHiAt n m T nBlk j) < r) (hr2 : r < nBlk),
              (j == 0 ∨ bHiAt n m T nBlk j < r) →
              vp[r]'(by omega) = BitVec.allOnes 64 ∧ vn[r]'(by omega) = 0#64)
            (hAll0 : j = 0 → ∀ r (hr : r < nBlk), vp[r]'(by omega) = BitVec.allOnes 64 ∧ vn[r]'(by omega) = 0#64)
            (hDelta : ∀ i (_hi : 64 * bLoAt n m T nBlk j ≤ i) (hin : i < n),
              ((winCol j (i + 1) : Int) - (winCol j i : Int)) =
                deltaOfBits ((vp[i / 64]'(by rw [hvpSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                            ((vn[i / 64]'(by rw [hvnSz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))),
            let (bLoEnd, topEnd, vpEnd, vnEnd) :=
              myersBandedColsLoop q qStart n t tStart m T nBlk j
                (bLoAt n m T nBlk j) (winCol j (64 * bLoAt n m T nBlk j)) vp vn
            bLoEnd = bLoAt n m T nBlk m ∧
            topEnd = winCol m (64 * bLoAt n m T nBlk m) ∧
            ∃ (hvpESz : vpEnd.size = nBlk) (hvnESz : vnEnd.size = nBlk),
              (∀ i (_hi : 64 * bLoAt n m T nBlk m ≤ i) (hin : i < n),
                ((winCol m (i + 1) : Int) - (winCol m i : Int)) =
                  deltaOfBits ((vpEnd[i / 64]'(by rw [hvpESz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                              ((vnEnd[i / 64]'(by rw [hvnESz]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))) := by
          intro rem
          induction rem with
          | zero =>
            intro j hj hrem vp vn hvpSz hvnSz _ _ _ hDelta
            have hjeq : j = m := by omega
            subst j
            have hnlt : ¬(m < m) := by omega
            have hloop_z : myersBandedColsLoop q qStart n t tStart m T nBlk m
                (bLoAt n m T nBlk m) (winCol m (64 * bLoAt n m T nBlk m)) vp vn =
                (bLoAt n m T nBlk m, winCol m (64 * bLoAt n m T nBlk m), vp, vn) := by
              unfold myersBandedColsLoop; simp only [hnlt, ↓reduceDIte]
            dsimp only; rw [hloop_z]
            exact ⟨rfl, rfl, hvpSz, hvnSz, hDelta⟩
          | succ rem' ih =>
            intro j hj hrem vp vn hvpSz hvnSz hDisj hUntouched hAll0 hDelta
            have hj_lt : j < m := by omega
            have ht_idx : tStart + j < t.size := by omega
            let bLo' := bLoAt n m T nBlk (j + 1)
            let bHi' := bHiAt n m T nBlk (j + 1)
            have hlo_le : bLoAt n m T nBlk j ≤ bLo' := by
              dsimp only [bLo']; rw [bLoAt.eq_2]; dsimp only; omega
            have hlo'_bnd : 64 * bLo' ≤ n := by
              dsimp only [bLo']
              rw [bLoAt_eq_reqLo n m T hn_pos (j + 1) (by omega)]
              have hnz : (j + 1 == 0) = false := rfl
              simp only [hnz, Bool.false_eq_true, ↓reduceIte]
              have hr_le := ukkonenRowMin_le_n n m T (j + 1) (by omega)
              split <;> omega
            have hadv := advanceTopBlocksLoop_eq vp vn (winCol j) n
              (bLoAt n m T nBlk j) bLo' hlo_le hlo'_bnd hvpSz hvnSz hDelta
            have ht_byte_eq : t[tStart + j]'ht_idx = ts[j]'(by omega) :=
              (subsliceBytes_getElem t tStart m j htBnd hj_lt).symm
            have hwin_succ : winCol (j + 1) =
                stepWindowColFn qs (t[tStart + j]'ht_idx) (64 * bLo') (min n (64 * (bHi' + 1))) (winCol j) := by
              dsimp only [winCol]; rw [pureBandedWinCol.eq_2]
              have hj_ts : j < ts.length := by omega
              simp only [hj_ts, ↓reduceDIte, ht_byte_eq]; rfl
            have htop_next : winCol j (64 * bLo') + 1 = winCol (j + 1) (64 * bLo') := by
              rw [hwin_succ]
              cases h64 : 64 * bLo' with
              | zero => rfl
              | succ z =>
                have hle : z + 1 ≤ z + 1 := Nat.le_refl _
                simp only [stepWindowColFn, hle, ↓reduceIte]
            have hLoHi : bLo' ≤ bHi' := by dsimp only [bHi']; rw [bHiAt.eq_2]; dsimp only; omega
            have hHiLt : bHi' < nBlk := by
              dsimp only [bHi']; unfold bHiAt
              have h1 := bLoAt_le_rMax_div n m T hn_pos (j + 1) (by omega) (by omega)
              dsimp only [nBlk] at h1 ⊢; omega
            have hUntouched_step : ∀ r (_hr1 : bHi' < r) (hr2 : r < nBlk),
                vp[r]'(by omega) = BitVec.allOnes 64 ∧ vn[r]'(by omega) = 0#64 := by
              intro r hr1 hr2
              cases j with
              | zero => exact hAll0 rfl r hr2
              | succ j' =>
                have hmono := bHiAt_mono n m T hn_pos (j' + 1) (by omega) (by omega)
                have hnz : (j' + 1 == 0) = false := rfl
                exact hUntouched r (by simp [hnz]; dsimp only [bHi', nBlk] at *; omega) hr2
                  (Or.inr (by dsimp only [bHi', nBlk] at *; omega))
            have hStep := stepBandedBlocksLoop_matches q qStart n hqBnd hn_pos
              (t[tStart + j]'ht_idx) bLo' bHi' hLoHi hHiLt (winCol j) vp vn hvpSz hvnSz hDisj
              (fun i hi hin => hDelta i (by omega) hin) hUntouched_step
            dsimp only at hStep
            let resB := stepBandedBlocksLoop q qStart n (t[tStart + j]'ht_idx) bLo' bHi' 1#64 0#64 vp vn
            let vp' := resB.1
            let vn' := resB.2
            have hLoopBEta : stepBandedBlocksLoop q qStart n (t[tStart + j]'ht_idx) bLo' bHi' 1#64 0#64 vp vn =
                (vp', vn') := rfl
            rw [hLoopBEta] at hStep; dsimp only at hStep
            rcases hStep with ⟨hvp'Sz, hvn'Sz, hDisj', hUnt', hDelta'⟩
            have hwin_eq_qs : stepWindowColFn (subsliceBytes q qStart n) (t[tStart + j]'ht_idx)
                (64 * bLo') (min n (64 * (bHi' + 1))) (winCol j) = winCol (j + 1) := hwin_succ.symm
            rw [hwin_eq_qs] at hDelta'
            have hloop_s : myersBandedColsLoop q qStart n t tStart m T nBlk j
                (bLoAt n m T nBlk j) (winCol j (64 * bLoAt n m T nBlk j)) vp vn =
                myersBandedColsLoop q qStart n t tStart m T nBlk (j + 1)
                  bLo' (winCol (j + 1) (64 * bLo')) vp' vn' := by
              conv => lhs; unfold myersBandedColsLoop
              simp only [hj_lt, ht_idx, ↓reduceDIte, simdUkkonenRowMin_eq, simdUkkonenRowMax_eq]
              have hbLo_next : max (bLoAt n m T nBlk j)
                  (if ukkonenRowMin n m T (j + 1) == 0 then 0 else min (nBlk - 1) ((ukkonenRowMin n m T (j + 1) - 1) / 64)) =
                  bLo' := rfl
              have hbHi_def : max bLo' (min (nBlk - 1) (ukkonenRowMax n m T (j + 1) / 64)) = bHi' := rfl
              rw [hbLo_next, hbHi_def, hadv, htop_next]
            dsimp only; rw [hloop_s]
            have hnz1 : (j + 1 == 0) = false := rfl
            exact ih (j + 1) (by omega) (by omega) vp' vn' hvp'Sz hvn'Sz hDisj'
              (fun r hr1 hr2 _ => by simp only [hnz1, Bool.false_eq_true, ↓reduceIte] at hr1; exact hUnt' r hr1 hr2)
              (fun hz => by omega) hDelta'
        let vp0 := Array.replicate nBlk (BitVec.allOnes 64)
        let vn0 := Array.replicate nBlk 0#64
        have hDelta0 : ∀ i (_hi : 64 * bLoAt n m T nBlk 0 ≤ i) (hin : i < n),
            ((winCol 0 (i + 1) : Int) - (winCol 0 i : Int)) =
              deltaOfBits ((vp0[i / 64]'(by simp [vp0]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64))
                          ((vn0[i / 64]'(by simp [vn0]; exact div64_lt_myersNumBlocks i n hin)).getLsbD (i % 64)) := by
          intro i _ hin
          have hmod : i % 64 < 64 := Nat.mod_lt i (by decide)
          simp only [vp0, vn0, Array.getElem_replicate, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero,
                     hmod, decide_true, deltaOfBits, ↓reduceIte]
          change ((i + 1 : Nat) : Int) - (i : Int) = 1
          omega
        have hRun := hCols m 0 (Nat.zero_le _) (Nat.sub_zero m) vp0 vn0
          (by simp [vp0]) (by simp [vn0])
          (fun _ _ => by simp [vp0, vn0])
          (fun _ _ _ _ => by simp [vp0, vn0])
          (fun _ _ _ => by simp [vp0, vn0])
          hDelta0
        have hRun0 : myersBandedColsLoop q qStart n t tStart m T nBlk 0
            (bLoAt n m T nBlk 0) (winCol 0 (64 * bLoAt n m T nBlk 0)) vp0 vn0 =
            myersBandedColsLoop q qStart n t tStart m T nBlk 0 0 0 vp0 vn0 := rfl
        rw [hRun0] at hRun
        rcases hRunEq : myersBandedColsLoop q qStart n t tStart m T nBlk 0 0 0 vp0 vn0 with
          ⟨bLoEnd, topEnd, vpEnd, vnEnd⟩
        rw [hRunEq] at hRun
        dsimp only at hRun
        rcases hRun with ⟨hbLoEnd, htopEnd, hvpESz, hvnESz, hDeltaEnd⟩
        have hbLo_last : bLoAt n m T nBlk m ≤ nBlk - 1 := by
          have := bLoAt_le_rMax_div n m T hn_pos m hm_pos (Nat.le_refl _)
          dsimp only [nBlk] at *; omega
        have h64_last : 64 * (nBlk - 1) ≤ n := by dsimp only [nBlk, myersNumBlocks]; omega
        have hBefore := advanceTopBlocksLoop_eq vpEnd vnEnd (winCol m) n
          (bLoAt n m T nBlk m) (nBlk - 1) hbLo_last h64_last hvpESz hvnESz hDeltaEnd
        let remBits := n - 64 * (nBlk - 1)
        have hrem_le64 : remBits ≤ 64 := by dsimp only [remBits, nBlk, myersNumBlocks]; omega
        have h1_end : nBlk - 1 < vpEnd.size := by rw [hvpESz]; omega
        have h2_end : nBlk - 1 < vnEnd.size := by rw [hvnESz]; omega
        have hLastCol : ∀ r, r < remBits →
            ((winCol m (64 * (nBlk - 1) + r + 1) : Int) - (winCol m (64 * (nBlk - 1) + r) : Int)) =
              deltaOfBits ((vpEnd[nBlk - 1]'h1_end).getLsbD r) ((vnEnd[nBlk - 1]'h2_end).getLsbD r) := by
          intro r hr
          have hd := hDeltaEnd (64 * (nBlk - 1) + r) (by omega) (by dsimp only [remBits] at hr; omega)
          have hdiv : (64 * (nBlk - 1) + r) / 64 = nBlk - 1 := by dsimp only [remBits] at hr; omega
          have hmod : (64 * (nBlk - 1) + r) % 64 = r := by dsimp only [remBits] at hr; omega
          simpa [hdiv, hmod] using hd
        have hFinalDist := popcountPrefix64_col_eq (vpEnd[nBlk - 1]'h1_end) (vnEnd[nBlk - 1]'h2_end)
          (winCol m) (64 * (nBlk - 1)) remBits hrem_le64 hLastCol
        have hbase_add : 64 * (nBlk - 1) + remBits = n := by dsimp only [remBits]; omega
        rw [hbase_add] at hFinalDist
        -- Connect `winCol m n` to `ukkonenWindowDist_exact_and_sound`!
        let rTopFn (j : Nat) : Nat := 64 * bLoAt n m T nBlk j
        let rBotFn (j : Nat) : Nat := min n (64 * (bHiAt n m T nBlk j + 1))
        have hUkk := ukkonenWindowDist_exact_and_sound (qs := qs) (ts := ts) (T := T)
          rTopFn rBotFn winCol
          rfl
          (fun j _ => by
            dsimp only [rTopFn]
            have hle_lo : bLoAt n m T nBlk j ≤ bLoAt n m T nBlk (j + 1) := by
              rw [bLoAt.eq_2]; exact Nat.le_max_left _ _
            omega)
          (fun j hj => by
            dsimp only [rTopFn]; rw [hqs_len]; rw [hts_len] at hj
            rw [bLoAt_eq_reqLo n m T hn_pos j hj]
            have hr_le := ukkonenRowMin_le_n n m T j hj
            split
            · omega
            · dsimp only; split <;> omega)
          (fun i _ => rfl)
          (fun j hj => by
            dsimp only [winCol]; rw [pureBandedWinCol.eq_2]; simp only [hj, ↓reduceDIte]; rfl)
          (fun j hj1 hjm => by
            rw [hqs_len, hts_len]
            rw [hts_len] at hjm
            dsimp only [rTopFn]
            rw [bLoAt_eq_reqLo n m T hn_pos j hjm]
            have hnz : (j == 0) = false := beq_false_of_ne (by omega)
            simp only [hnz, Bool.false_eq_true, ↓reduceIte]
            by_cases hz : ukkonenRowMin n m T j == 0
            · left; simp [hz]
            · right
              have hpos : 0 < ukkonenRowMin n m T j := by
                have : ukkonenRowMin n m T j ≠ 0 := fun h => hz (beq_iff_eq.mpr h)
                omega
              simp only [hz, Bool.false_eq_true, ↓reduceIte]; omega)
          (fun j hj1 hjm => by
            rw [hqs_len, hts_len]
            rw [hts_len] at hjm
            dsimp only [rBotFn]; unfold bHiAt
            cases j with
            | zero => omega
            | succ j' =>
              have hrm_le := ukkonenRowMax_le_n n m T (j' + 1)
              dsimp only [nBlk, myersNumBlocks]
              omega)
        dsimp only at hUkk
        rw [hts_len, hqs_len] at hUkk
        -- Simplify `res` using `hRunEq`, `hbLoEnd`, `htopEnd`, `hBefore`, `hFinalDist`
        have hres_val : res = if winCol m n ≤ T then (winCol m n).toUInt64 else maxDist + 1 := by
          rw [hres_def]
          simp only [hnm, hn0, hm0, Bool.false_eq_true, ↓reduceIte]
          change (let (bLoEnd, topEnd, vpEnd, vnEnd) := myersBandedColsLoop q qStart n t tStart m T nBlk 0 0 0 vp0 vn0
                  let scoreBeforeLast := advanceTopBlocksLoop vpEnd vnEnd bLoEnd (nBlk - 1) topEnd
                  let pLast := if h1 : nBlk - 1 < vpEnd.size then vpEnd[nBlk - 1]'h1 else BitVec.allOnes 64
                  let mLast := if h2 : nBlk - 1 < vnEnd.size then vnEnd[nBlk - 1]'h2 else 0#64
                  let finalDist := (scoreBeforeLast + popcountPrefix64 pLast remBits) - popcountPrefix64 mLast remBits
                  if finalDist ≤ T then finalDist.toUInt64 else maxDist + 1) = _
          rw [hRunEq]
          dsimp only
          rw [hbLoEnd, htopEnd, hBefore]
          simp only [h1_end, h2_end, ↓reduceDIte]
          rw [hFinalDist]
        change (res.toNat ≤ T → _) ∧ (T < res.toNat → _)
        rw [hres_val]
        by_cases hwLe : winCol m n ≤ T
        · have hwu : (winCol m n).toUInt64.toNat = winCol m n :=
            UInt64.toNat_ofNat_of_lt (by omega)
          simp only [hwLe, ↓reduceIte, hwu]
          exact ⟨fun _ => hUkk.1 hwLe, fun hgt => by omega⟩
        · simp only [hwLe, ↓reduceIte, hexc_nat]
          exact ⟨fun hle => by omega, fun _ => hUkk.2 (by omega)⟩

/-! ## 3. Ukkonen Exponential Doubling & `k`-Threshold Execution Engine -/

def ukkonenDoublingLoop (q : @& ByteArray) (qStart qLen : Nat)
    (t : @& ByteArray) (tStart tLen maxDist band : Nat) : Option UInt32 :=
  let raw := Simd.myersBandedScore q (UInt64.ofNat qStart) (UInt64.ofNat qLen)
                                   t (UInt64.ofNat tStart) (UInt64.ofNat tLen)
                                   (UInt64.ofNat band)
  if raw.toNat ≤ band then
    some (UInt32.ofNat raw.toNat)
  else if band < maxDist then
    let nextBand := min maxDist (max (band + 1) (2 * band))
    ukkonenDoublingLoop q qStart qLen t tStart tLen maxDist nextBand
  else
    none
termination_by (maxDist + 1) - band

/-- Certified `k`-threshold global edit distance (`NW` mode) using LCP/LCS SIMD skipping
    followed by Ukkonen active-block Myers doubling (`O(nk)` time, `O(n/64)` Workspace memory). -/
def execMyersKThreshold (q t : @& ByteArray) (maxDist : Nat)
    (_hBound : q.size + t.size < UInt32.size) : Option UInt32 :=
  if natAbsDiff q.size t.size > maxDist then
    none
  else
    let capMax := min maxDist (q.size + t.size)
    let lcp := min (Simd.lcpSkip q 0 t 0).toNat (min q.size t.size)
    let qStart := lcp
    let qRem1 := q.size - lcp
    let tStart := lcp
    let tRem1 := t.size - lcp
    let lcs := (Simd.lcsSkip q (UInt64.ofNat qStart) (UInt64.ofNat qRem1)
                             t (UInt64.ofNat tStart) (UInt64.ofNat tRem1)).toNat
    let qRem := qRem1 - lcs
    let tRem := tRem1 - lcs
    let initBand := min capMax (max 64 (natAbsDiff qRem tRem))
    ukkonenDoublingLoop q qStart qRem t tStart tRem capMax initBand

private theorem ukkonenDoublingLoop_certified (q : ByteArray) (qStart qLen : Nat)
    (t : ByteArray) (tStart tLen maxDist band : Nat)
    (hqBnd : qStart + qLen ≤ q.size) (htBnd : tStart + tLen ≤ t.size)
    (hBound32 : q.size + t.size < UInt32.size)
    (hMax32 : maxDist < UInt32.size)
    (hBandLe : band ≤ maxDist) :
    let qs := subsliceBytes q qStart qLen
    let ts := subsliceBytes t tStart tLen
    match ukkonenDoublingLoop q qStart qLen t tStart tLen maxDist band with
    | some d32 => d32.toNat ≤ maxDist ∧ IsOptimalEditDistance qs ts d32.toNat
    | none     => ∀ d, IsOptimalEditDistance qs ts d → maxDist < d := by
  induction hrem : (maxDist + 1) - band using Nat.strongRecOn generalizing band with
  | ind rem ih =>
    by_cases hrem0 : rem = 0
    · omega
    · have hu32lt64 : UInt32.size < UInt64.size := by decide
      have hSzU64 : q.size < UInt64.size ∧ t.size < UInt64.size := ⟨by omega, by omega⟩
      have hbu64 : (UInt64.ofNat band).toNat = band := UInt64.toNat_ofNat_of_lt (by omega)
      have hMaxBandU64 : (UInt64.ofNat band).toNat + 1 < UInt64.size := by rw [hbu64]; omega
      have hCert := myersBandedScore_certified q qStart qLen t tStart tLen (UInt64.ofNat band)
        hqBnd htBnd hSzU64 hMaxBandU64
      dsimp only at hCert ⊢
      rw [hbu64] at hCert
      unfold ukkonenDoublingLoop
      dsimp only
      let raw := Simd.myersBandedScore q (UInt64.ofNat qStart) (UInt64.ofNat qLen)
                                       t (UInt64.ofNat tStart) (UInt64.ofNat tLen) (UInt64.ofNat band)
      by_cases hle : (Simd.myersBandedScore q (UInt64.ofNat qStart) (UInt64.ofNat qLen)
                        t (UInt64.ofNat tStart) (UInt64.ofNat tLen) (UInt64.ofNat band)).toNat ≤ band
      · simp only [hle, ↓reduceIte]
        have hu32 : (UInt32.ofNat raw.toNat).toNat = raw.toNat :=
          UInt32.toNat_ofNat_of_lt (by dsimp only [raw]; omega)
        change (UInt32.ofNat raw.toNat).toNat ≤ maxDist ∧ _
        rw [hu32]
        exact ⟨by dsimp only [raw]; omega, hCert.1 hle⟩
      · simp only [hle, ↓reduceIte]
        by_cases hltMax : band < maxDist
        · simp only [hltMax, ↓reduceIte]
          let nextBand := min maxDist (max (band + 1) (2 * band))
          exact ih ((maxDist + 1) - nextBand) (by dsimp only [nextBand]; omega)
            nextBand (by dsimp only [nextBand]; omega) rfl
        · simp only [hltMax, ↓reduceIte]
          have hbeq : band = maxDist := by omega
          subst band
          exact hCert.2 (by omega)

/-- **End-to-End `k`-Threshold Global Edit Distance Certification Theorem**:
    - When `execMyersKThreshold q t maxDist hBound = some d32`, `d32.toNat ≤ maxDist` AND
      `IsOptimalEditDistance (bytesToList q) (bytesToList t) d32.toNat`!
    - When `execMyersKThreshold q t maxDist hBound = none`, `∀ d, IsOptimalEditDistance ... d → maxDist < d`! -/
theorem execMyersKThreshold_certified (q t : ByteArray) (maxDist : Nat)
    (hBound : q.size + t.size < UInt32.size) :
    match execMyersKThreshold q t maxDist hBound with
    | some d32 => d32.toNat ≤ maxDist ∧ IsOptimalEditDistance (bytesToList q) (bytesToList t) d32.toNat
    | none     => ∀ d, IsOptimalEditDistance (bytesToList q) (bytesToList t) d → maxDist < d := by
  unfold execMyersKThreshold
  by_cases hDiffGt : natAbsDiff q.size t.size > maxDist
  · simp only [hDiffGt, ↓reduceIte]
    intro d ⟨⟨tr, hv, hc⟩, _⟩
    have hlb := hv.length_dist_le_cost
    rw [bytesToList_length, bytesToList_length] at hlb
    unfold natAbsDiff at hDiffGt; omega
  · simp only [hDiffGt, ↓reduceIte]
    have hSzU64 : q.size < UInt64.size ∧ t.size < UInt64.size := by
      have : UInt32.size < UInt64.size := by decide
      omega
    have hlcpCert := lcpSkip_slice_certified q 0 q.size t 0 t.size (by omega) (by omega) hSzU64
    dsimp only at hlcpCert
    let lcp := min (Simd.lcpSkip q 0 t 0).toNat (min q.size t.size)
    change lcp ≤ q.size ∧ lcp ≤ t.size ∧ subsliceBytes q 0 lcp = subsliceBytes t 0 lcp at hlcpCert
    rcases hlcpCert with ⟨hlcpQ, hlcpT, hlcpEq⟩
    let qRem1 := q.size - lcp
    let tRem1 := t.size - lcp
    have hlcsCert := lcsSkip_slice_certified q lcp qRem1 t lcp tRem1 (by omega) (by omega) hSzU64
    dsimp only at hlcsCert
    let lcs := (Simd.lcsSkip q (UInt64.ofNat lcp) (UInt64.ofNat qRem1)
                             t (UInt64.ofNat lcp) (UInt64.ofNat tRem1)).toNat
    rcases hlcsCert with ⟨hlcsQ, hlcsT, hlcsEq⟩
    let qRem := qRem1 - lcs
    let tRem := tRem1 - lcs
    -- Prove `IsOptimalEditDistance (bytesToList q) (bytesToList t) d ↔ IsOptimalEditDistance midQ midT d`
    have hDecompQ : bytesToList q =
        subsliceBytes q 0 lcp ++ (subsliceBytes q lcp qRem ++ subsliceBytes q (lcp + qRem) lcs) := by
      rw [← subsliceBytes_zero_full q]
      have h1 : q.size = lcp + qRem1 := by omega
      have h2 : qRem1 = qRem + lcs := by omega
      conv => lhs; rw [h1]
      rw [subsliceBytes_split q 0 lcp qRem1 (by omega)]
      simp only [Nat.zero_add]
      conv => lhs; rhs; rw [h2]
      rw [subsliceBytes_split q lcp qRem lcs (by omega)]
    have hDecompT : bytesToList t =
        subsliceBytes t 0 lcp ++ (subsliceBytes t lcp tRem ++ subsliceBytes t (lcp + tRem) lcs) := by
      rw [← subsliceBytes_zero_full t]
      have h1 : t.size = lcp + tRem1 := by omega
      have h2 : tRem1 = tRem + lcs := by omega
      conv => lhs; rw [h1]
      rw [subsliceBytes_split t 0 lcp tRem1 (by omega)]
      simp only [Nat.zero_add]
      conv => lhs; rhs; rw [h2]
      rw [subsliceBytes_split t lcp tRem lcs (by omega)]
    have hStripIff : ∀ d,
        IsOptimalEditDistance (bytesToList q) (bytesToList t) d ↔
          IsOptimalEditDistance (subsliceBytes q lcp qRem) (subsliceBytes t lcp tRem) d := by
      intro d
      rw [hDecompQ, hDecompT, hlcpEq,
          show lcp + qRem = lcp + (qRem1 - lcs) from rfl,
          show lcp + tRem = lcp + (tRem1 - lcs) from rfl,
          hlcsEq,
          IsOptimalEditDistance_append_eq_left,
          IsOptimalEditDistance_append_eq_right]
    let capMax := min maxDist (q.size + t.size)
    let initBand := min capMax (max 64 (natAbsDiff qRem tRem))
    have hLoopCert := ukkonenDoublingLoop_certified q lcp qRem t lcp tRem capMax initBand
      (by omega) (by omega) hBound (by dsimp only [capMax]; omega) (by dsimp only [initBand]; omega)
    dsimp only at hLoopCert
    cases hRes : ukkonenDoublingLoop q lcp qRem t lcp tRem capMax initBand with
    | some d32 =>
      rw [hRes] at hLoopCert
      rcases hLoopCert with ⟨hdLeCap, hdOptMid⟩
      exact ⟨by dsimp only [capMax] at hdLeCap; omega, (hStripIff d32.toNat).mpr hdOptMid⟩
    | none =>
      rw [hRes] at hLoopCert
      intro d hdOptFull
      have hd_le_sum := IsOptimalEditDistance.le_length_add hdOptFull
      rw [bytesToList_length, bytesToList_length] at hd_le_sum
      have hd_gt_cap := hLoopCert d ((hStripIff d).mp hdOptFull)
      dsimp only [capMax] at hd_gt_cap
      omega

/-- Unbounded Ukkonen exponential doubling Myers (`O(nd)` time, `O(n/64)` Workspace memory). -/
def execUkkonenMyersDist (q t : @& ByteArray) (hBound : q.size + t.size < UInt32.size) : UInt32 :=
  match execMyersKThreshold q t (q.size + t.size) hBound with
  | some d32 => d32
  | none     => execMyersGlobalDist q t hBound

theorem execUkkonenMyersDist_isOptimal (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    IsOptimalEditDistance (bytesToList q) (bytesToList t)
      (execUkkonenMyersDist q t hBound).toNat := by
  unfold execUkkonenMyersDist
  have hCert := execMyersKThreshold_certified q t (q.size + t.size) hBound
  cases hRes : execMyersKThreshold q t (q.size + t.size) hBound with
  | some d32 =>
    rw [hRes] at hCert; exact hCert.2
  | none =>
    exact execMyersGlobalDist_isOptimal q t hBound

/-! ## 4. Hirschberg + Bidirectional Myers Linear-Space Traceback (`execHirschbergAlign`) -/

private theorem buildRevSlicePeqWordLoop_getLsbD (q : ByteArray) (qStart n base k : Nat)
    (hk : k ≤ 64) (hqBnd : qStart + n ≤ q.size)
    (ch : UInt8) (acc : BitVec 64) (m : Nat) (hm : m < 64) :
    (buildRevSlicePeqWordLoop q qStart n base k ch acc).getLsbD m =
      if m < k then
        acc.getLsbD m
      else
        (acc.getLsbD m ||
          if hmn : base + m < n then
            (q[qStart + (n - 1 - (base + m))]'(by omega) == ch)
          else false) := by
  induction hrem : 64 - k generalizing k acc with
  | zero =>
    have hkeq : k = 64 := by omega
    subst k
    unfold buildRevSlicePeqWordLoop
    have hnlt : ¬(64 < 64) := by omega
    simp [hnlt, hm]
  | succ rem ih =>
    have hk_lt : k < 64 := by omega
    unfold buildRevSlicePeqWordLoop
    simp only [hk_lt, ↓reduceDIte]
    let acc' :=
      if base + k < n then
        let qi := qStart + (n - 1 - (base + k))
        if hidx : qi < q.size then
          if q[qi]'hidx == ch then acc ||| (1#64 <<< k) else acc
        else acc
      else acc
    have hacc'_bit : ∀ r (hr : r < 64),
        acc'.getLsbD r =
          if r = k then
            (acc.getLsbD k ||
              if hkn : base + k < n then (q[qStart + (n - 1 - (base + k))]'(by omega) == ch) else false)
          else acc.getLsbD r := by
      intro r hr
      dsimp only [acc']
      by_cases hkn : base + k < n
      · have hidx : qStart + (n - 1 - (base + k)) < q.size := by omega
        simp only [hkn, hidx, ↓reduceIte, ↓reduceDIte]
        by_cases hqc : (q[qStart + (n - 1 - (base + k))]'hidx == ch) = true
        · simp only [hqc, ↓reduceIte, BitVec.getLsbD_or, getLsbD_one_shift_local k r hk_lt]
          by_cases hrk : r = k
          · subst r; simp
          · simp [hrk]
        · have hqcf : (q[qStart + (n - 1 - (base + k))]'hidx == ch) = false := Bool.eq_false_iff.mpr hqc
          simp only [hqcf, Bool.false_eq_true, ↓reduceIte]
          by_cases hrk : r = k
          · subst r; simp
          · simp [hrk]
      · simp only [hkn, ↓reduceIte, ↓reduceDIte]
        by_cases hrk : r = k
        · subst r; simp
        · simp [hrk]
    rw [ih (k + 1) (by omega) acc' (by omega)]
    by_cases hmk : m < k
    · have hmk1 : m < k + 1 := by omega
      have hne : m ≠ k := by omega
      simp [hmk, hmk1, hacc'_bit m hm, hne]
    · by_cases hmeq : m = k
      · subst m
        have hlt1 : k < k + 1 := by omega
        have hnlt : ¬(k < k) := by omega
        simp [hlt1, hnlt, hacc'_bit k hk_lt]
      · have hnlt1 : ¬(m < k + 1) := by omega
        simp [hmk, hnlt1, hacc'_bit m hm, hmeq]

private theorem buildSliceOrRevPeq_getLsbD (q : ByteArray) (qStart n : Nat) (revQ : Bool)
    (hqBnd : qStart + n ≤ q.size) (b : Nat) (ch : UInt8) (k : Nat) (hk : k < 64) :
    let qs := if revQ then (subsliceBytes q qStart n).reverse else subsliceBytes q qStart n
    (if revQ then buildRevSlicePeqWord q qStart n b ch else buildSlicePeqWord q qStart n b ch).getLsbD k =
      if hkn : 64 * b + k < n then
        (qs[64 * b + k]'(by
          dsimp only [qs]; split <;> simp [subsliceBytes_length q qStart n hqBnd, hkn]) == ch)
      else false := by
  cases revQ with
  | false =>
    simpa using buildSlicePeqWord_getLsbD q qStart n b hqBnd ch k hk
  | true =>
    simp only [↓reduceIte]
    unfold buildRevSlicePeqWord
    rw [buildRevSlicePeqWordLoop_getLsbD q qStart n (64 * b) 0 (by omega) hqBnd ch 0#64 k hk]
    simp only [Nat.not_lt_zero, ↓reduceIte, BitVec.getLsbD_zero, Bool.false_or]
    by_cases hkn : 64 * b + k < n
    · simp only [hkn, ↓reduceDIte]
      rw [List.getElem_reverse]
      have hlen := subsliceBytes_length q qStart n hqBnd
      simp only [hlen]
      rw [subsliceBytes_getElem q qStart n (n - 1 - (64 * b + k)) hqBnd (by omega)]
    · simp [hkn]

/-- Representation invariant relating `MyersColState` to `col : List Nat` on a virtual query list `qs` of length `n`. -/
private structure SliceMyersMatchesCol (n : Nat) (col : List Nat) (st : MyersColState) : Prop where
  hlen   : col.length = n + 1
  hvpSz  : st.vp.size = myersNumBlocks n
  hvnSz  : st.vn.size = myersNumBlocks n
  hdisj  : ∀ b (_hb : b < myersNumBlocks n), (st.vp[b]'(by omega)) &&& (st.vn[b]'(by omega)) = 0#64
  hdelta : ∀ i (hi : i < n),
             ((col[i + 1]'(by omega) : Int) - (col[i]'(by omega) : Int)) =
               deltaOfBits ((st.vp[i / 64]'(by rw [hvpSz]; exact div64_lt_myersNumBlocks i n hi)).getLsbD (i % 64))
                           ((st.vn[i / 64]'(by rw [hvnSz]; exact div64_lt_myersNumBlocks i n hi)).getLsbD (i % 64))
  hscore : st.score = col[n]'(by omega)

private theorem initSliceMyers_matches (n : Nat) :
    SliceMyersMatchesCol n (initCol n) (initMyersColState n) := by
  unfold initMyersColState
  refine ⟨initCol_length n, by simp, by simp, fun _ _ => by simp, ?_, by simp [initCol]⟩
  intro i hi
  have hmod : i % 64 < 64 := Nat.mod_lt i (by decide)
  have h18 : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
  simp [initCol, deltaOfBits]
  rw [h18, BitVec.getLsbD_allOnes]
  simp only [hmod, decide_true, ↓reduceIte]
  omega

private theorem stepSliceMyersBlocks_matches (q : ByteArray) (qStart n : Nat) (revQ : Bool)
    (hqBnd : qStart + n ≤ q.size) (hnPos : 0 < n) (tByte : UInt8)
    (prevCol : List Nat) (st : MyersColState)
    (hst : SliceMyersMatchesCol n prevCol st) :
    let qs := if revQ then (subsliceBytes q qStart n).reverse else subsliceBytes q qStart n
    let cur0 := prevCol.headD 0 + 1
    let (vp', vn', sc') :=
      stepSliceMyersBlocksLoop q qStart n revQ tByte (myersNumBlocks n) ((n - 1) % 64) 0 1#64 0#64 st.vp st.vn st.score
    SliceMyersMatchesCol n (stepCol qs tByte cur0 prevCol) { vp := vp', vn := vn', score := sc' } := by
  intro qs cur0
  have hqs_len : qs.length = n := by
    dsimp only [qs]; split <;> simp [subsliceBytes_length q qStart n hqBnd]
  let curCol := stepCol qs tByte cur0 prevCol
  have hprevL_qs : prevCol.length = qs.length + 1 := by rw [hqs_len]; exact hst.hlen
  have hcurLen : curCol.length = n + 1 := by
    dsimp only [curCol]; rw [stepCol_length _ _ _ _ hprevL_qs, hqs_len]
  let nBlk := myersNumBlocks n
  have hnBlk_pos : 0 < nBlk := by dsimp only [nBlk, myersNumBlocks]; omega
  let remBit := (n - 1) % 64
  have hlast_idx : 64 * (nBlk - 1) + remBit = n - 1 := by
    have hdiv : (n - 1) / 64 = nBlk - 1 := by dsimp only [nBlk, myersNumBlocks]; omega
    have := Nat.div_add_mod (n - 1) 64
    dsimp only [remBit]; omega
  -- Helper block lemma
  have hBlkStep : ∀ b (P M hinP hinN : BitVec 64)
      (_hPM : P &&& M = 0#64)
      (_hHP : hinP &&& ~~~1#64 = 0#64) (_hHN : hinN &&& ~~~1#64 = 0#64) (_hHD : hinP &&& hinN = 0#64)
      (_hBase : ∀ (_h64 : 64 * b ≤ n),
        ((curCol[64 * b]'(by omega) : Int) - (prevCol[64 * b]'(by have := hst.hlen; omega) : Int)) =
          deltaOfBits (hinP.getLsbD 0) (hinN.getLsbD 0))
      (_hPV : ∀ k (_hk : k < 64) (_hidx : 64 * b + k < n),
        ((prevCol[64 * b + k + 1]'(by have := hst.hlen; omega) : Int) -
         (prevCol[64 * b + k]'(by have := hst.hlen; omega) : Int)) =
          deltaOfBits (P.getLsbD k) (M.getLsbD k)),
      let Eq := if revQ then buildRevSlicePeqWord q qStart n b tByte else buildSlicePeqWord q qStart n b tByte
      let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
      (Pout &&& Mout = 0#64) ∧ (Ph &&& Mh = 0#64) ∧
      (∀ k (_hk : k < 64) (hidx : 64 * b + k < n),
        ((curCol[64 * b + k + 1]'(by omega) : Int) - (prevCol[64 * b + k + 1]'(by have := hst.hlen; omega) : Int)) =
          deltaOfBits (Ph.getLsbD k) (Mh.getLsbD k) ∧
        ((curCol[64 * b + k + 1]'(by omega) : Int) - (curCol[64 * b + k]'(by omega) : Int)) =
          deltaOfBits (Pout.getLsbD k) (Mout.getLsbD k)) := by
    intro b P M hinP hinN hPM hHP hHN hHD hBase hPV Eq
    rcases hStep : myersStep64 P M Eq hinP hinN with ⟨Pout, Mout, Ph, Mh⟩
    dsimp only
    have hDP : Pout &&& Mout = 0#64 ∧ Ph &&& Mh = 0#64 := by
      simpa [hStep] using myersStep64_disjoint P M Eq hinP hinN hPM hHP hHN hHD
    refine ⟨hDP.1, hDP.2, ?_⟩
    intro k hk hidx
    induction k with
    | zero =>
      have hL0 := myersStep64_lane0 P M Eq hinP hinN hPM hHP hHN hHD
      rw [hStep] at hL0; dsimp only at hL0
      rcases hL0 with ⟨hPh0, hMh0, hPv0, hMv0⟩
      have hEq0 : Eq.getLsbD 0 = ((qs[64 * b]'(by omega)) == tByte) := by
        have hp := buildSliceOrRevPeq_getLsbD q qStart n revQ hqBnd b tByte 0 (by decide)
        have hb0 : 64 * b < n := by omega
        simpa [Eq, qs, hb0] using hp
      have hrec := stepCol_getElem_succ qs tByte cur0 prevCol hprevL_qs (64 * b) (by omega)
      have hdp := scalarCell_dp_step
        (prevCol[64 * b]'(by have := hst.hlen; omega))
        (prevCol[64 * b + 1]'(by have := hst.hlen; omega))
        (curCol[64 * b]'(by omega))
        (P.getLsbD 0) (M.getLsbD 0) (Eq.getLsbD 0) (hinP.getLsbD 0) (hinN.getLsbD 0)
        (bv_disj_bit P M hPM 0) (bv_disj_bit hinP hinN hHD 0)
        (hPV 0 (by decide) hidx) (hBase (by omega))
      dsimp only at hdp
      rw [← hPh0, ← hMh0, ← hPv0, ← hMv0, hEq0, ← hrec] at hdp
      exact ⟨hdp.2.2.1, hdp.2.2.2⟩
    | succ k' ih =>
      rcases ih (by omega) (by omega) with ⟨hPrevH_k, _⟩
      have hLs := myersStep64_lane_succ P M Eq hinP hinN k' (by omega) hPM hHP hHN hHD
      rw [hStep] at hLs; dsimp only at hLs
      rcases hLs with ⟨hPhS, hMhS, hPvS, hMvS⟩
      have hEqS : Eq.getLsbD (k' + 1) = ((qs[64 * b + (k' + 1)]'(by omega)) == tByte) := by
        have hp := buildSliceOrRevPeq_getLsbD q qStart n revQ hqBnd b tByte (k' + 1) hk
        simpa [Eq, qs, hidx] using hp
      have hrec := stepCol_getElem_succ qs tByte cur0 prevCol hprevL_qs (64 * b + (k' + 1)) (by omega)
      have hassoc : 64 * b + k' + 1 = 64 * b + (k' + 1) := by omega
      have hdp := scalarCell_dp_step
        (prevCol[64 * b + (k' + 1)]'(by have := hst.hlen; omega))
        (prevCol[64 * b + (k' + 1) + 1]'(by have := hst.hlen; omega))
        (curCol[64 * b + (k' + 1)]'(by omega))
        (P.getLsbD (k' + 1)) (M.getLsbD (k' + 1)) (Eq.getLsbD (k' + 1))
        (Ph.getLsbD k') (Mh.getLsbD k')
        (bv_disj_bit P M hPM (k' + 1)) (bv_disj_bit Ph Mh hDP.2 k')
        (hPV (k' + 1) hk hidx) (by simpa [hassoc] using hPrevH_k)
      dsimp only at hdp
      rw [← hPhS, ← hMhS, ← hPvS, ← hMvS, hEqS, ← hrec] at hdp
      exact ⟨hdp.2.2.1, hdp.2.2.2⟩
  -- Multi-block loop induction
  have hloop : ∀ (rem b : Nat) (hb_le : b < nBlk) (_hrem : nBlk - b = rem + 1)
      (hinP hinN : BitVec 64) (vp vn : Array (BitVec 64))
      (hvpSz : vp.size = nBlk) (hvnSz : vn.size = nBlk)
      (_hHP : hinP &&& ~~~1#64 = 0#64) (_hHN : hinN &&& ~~~1#64 = 0#64) (_hHD : hinP &&& hinN = 0#64)
      (_hCarry : ((curCol[64 * b]'(by dsimp only [nBlk, myersNumBlocks] at hb_le; omega) : Int) -
                  (prevCol[64 * b]'(by have := hst.hlen; dsimp only [nBlk, myersNumBlocks] at hb_le; omega) : Int)) =
                 deltaOfBits (hinP.getLsbD 0) (hinN.getLsbD 0))
      (_hPrefDisj : ∀ r (_hr : r < b), (vp[r]'(by omega)) &&& (vn[r]'(by omega)) = 0#64)
      (_hSuffSame : ∀ r (_hr1 : b ≤ r) (hr2 : r < nBlk),
        vp[r]'(by omega) = st.vp[r]'(by have := hst.hvpSz; omega) ∧
        vn[r]'(by omega) = st.vn[r]'(by have := hst.hvnSz; omega))
      (_hPrefDelta : ∀ i (_hi : i < 64 * b) (hin : i < n),
        ((curCol[i + 1]'(by omega) : Int) - (curCol[i]'(by omega) : Int)) =
          deltaOfBits ((vp[i / 64]'(by omega)).getLsbD (i % 64))
                      ((vn[i / 64]'(by omega)).getLsbD (i % 64))),
      let (vpF, vnF, scF) := stepSliceMyersBlocksLoop q qStart n revQ tByte nBlk remBit b hinP hinN vp vn st.score
      SliceMyersMatchesCol n curCol { vp := vpF, vn := vnF, score := scF } := by
    intro rem
    induction rem with
    | zero =>
      intro b hb_le hrem hinP hinN vp vn hvpSz hvnSz hHP hHN hHD hCarry hPrefDisj hSuffSame hPrefDelta
      have hbeq : b = nBlk - 1 := by omega
      have hbnlt1 : ¬(b + 1 < nBlk) := by omega
      unfold stepSliceMyersBlocksLoop
      have hb_v : b < vp.size := by omega
      have hb_n : b < vn.size := by omega
      simp only [hb_le, hb_v, hb_n, hbnlt1, ↓reduceDIte, ↓reduceIte]
      rcases hSuffSame b (Nat.le_refl _) hb_le with ⟨evp, evn⟩
      have hPM : (vp[b]'hb_v) &&& (vn[b]'hb_n) = 0#64 := by rw [evp, evn]; exact hst.hdisj b hb_le
      have hPV_b : ∀ k (_hk : k < 64) (hidx : 64 * b + k < n),
          ((prevCol[64 * b + k + 1]'(by have := hst.hlen; omega) : Int) -
           (prevCol[64 * b + k]'(by have := hst.hlen; omega) : Int)) =
            deltaOfBits ((vp[b]'hb_v).getLsbD k) ((vn[b]'hb_n).getLsbD k) := by
        intro k _ hidx
        have hdiv : (64 * b + k) / 64 = b := by omega
        have hmod : (64 * b + k) % 64 = k := by omega
        simpa [hdiv, hmod, evp, evn] using hst.hdelta (64 * b + k) hidx
      have hBlk := hBlkStep b (vp[b]'hb_v) (vn[b]'hb_n) hinP hinN hPM hHP hHN hHD (fun _ => hCarry) hPV_b
      dsimp only at hBlk
      rcases hStep : myersStep64 (vp[b]'hb_v) (vn[b]'hb_n)
          (if revQ then buildRevSlicePeqWord q qStart n b tByte else buildSlicePeqWord q qStart n b tByte)
          hinP hinN with ⟨Pout, Mout, Ph, Mh⟩
      rw [hStep] at hBlk; dsimp only at hBlk ⊢
      rcases hBlk with ⟨hDisjOut, hDisjH, hLanes⟩
      let vp' := vp.setIfInBounds b Pout
      let vn' := vn.setIfInBounds b Mout
      have hvp'Sz : vp'.size = nBlk := by simp [vp', hvpSz]
      have hvn'Sz : vn'.size = nBlk := by simp [vn', hvnSz]
      refine ⟨hcurLen, hvp'Sz, hvn'Sz, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hrb : b = r
        · subst hrb
          rw [Array.getElem_setIfInBounds_self, Array.getElem_setIfInBounds_self]; exact hDisjOut
        · rw [Array.getElem_setIfInBounds_ne (by omega) hrb,
              Array.getElem_setIfInBounds_ne (by omega) hrb]
          exact hPrefDisj r (by omega)
      · intro i hi
        by_cases hib : i < 64 * b
        · have hne : b ≠ i / 64 := by omega
          have hd1 : i / 64 < vp.size := by rw [hvpSz]; exact div64_lt_myersNumBlocks i n hi
          have hd2 : i / 64 < vn.size := by rw [hvnSz]; exact div64_lt_myersNumBlocks i n hi
          rw [Array.getElem_setIfInBounds_ne hd1 hne, Array.getElem_setIfInBounds_ne hd2 hne]
          exact hPrefDelta i hib hi
        · have hdiv_eq : i / 64 = b := by dsimp only [nBlk, myersNumBlocks] at hb_le hbeq; omega
          have hk_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
          have hid : 64 * b + (i % 64) = i := by have := Nat.div_add_mod i 64; omega
          have hl := (hLanes (i % 64) hk_lt (by omega)).2
          have hg1 : vp'[i / 64]'(by omega) = Pout := by
            simp only [vp', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          have hg2 : vn'[i / 64]'(by omega) = Mout := by
            simp only [vn', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          rw [hg1, hg2]; simpa [hid] using hl
      · have hrem_lt : remBit < 64 := Nat.mod_lt _ (by decide)
        have hidx_last : 64 * b + remBit = n - 1 := by rw [hbeq]; exact hlast_idx
        have hl_last := (hLanes remBit hrem_lt (by omega)).1
        have hp1 : 64 * b + remBit + 1 = n := by omega
        have hsc_prev := hst.hscore
        have hdisj_rem := bv_disj_bit Ph Mh hDisjH remBit
        cases hPh : Ph.getLsbD remBit <;> cases hMh : Mh.getLsbD remBit
        · simp only [hPh, hMh, Bool.false_eq_true, ↓reduceIte, deltaOfBits] at hl_last ⊢
          have : (curCol[n]'(by omega) : Int) - (prevCol[n]'(by have := hst.hlen; omega) : Int) = 0 := by
            simpa [hp1] using hl_last
          omega
        · simp only [hPh, hMh, Bool.false_eq_true, ↓reduceIte, deltaOfBits] at hl_last ⊢
          have : (curCol[n]'(by omega) : Int) - (prevCol[n]'(by have := hst.hlen; omega) : Int) = -1 := by
            simpa [hp1] using hl_last
          omega
        · simp only [hPh, hMh, Bool.false_eq_true, ↓reduceIte, deltaOfBits] at hl_last ⊢
          have : (curCol[n]'(by omega) : Int) - (prevCol[n]'(by have := hst.hlen; omega) : Int) = 1 := by
            simpa [hp1] using hl_last
          omega
        · simp [hPh, hMh] at hdisj_rem
    | succ rem' ih =>
      intro b hb_le hrem hinP hinN vp vn hvpSz hvnSz hHP hHN hHD hCarry hPrefDisj hSuffSame hPrefDelta
      have hblt1 : b + 1 < nBlk := by omega
      unfold stepSliceMyersBlocksLoop
      have hb_v : b < vp.size := by omega
      have hb_n : b < vn.size := by omega
      simp only [hb_le, hb_v, hb_n, hblt1, ↓reduceDIte, ↓reduceIte]
      rcases hSuffSame b (Nat.le_refl _) hb_le with ⟨evp, evn⟩
      have hPM : (vp[b]'hb_v) &&& (vn[b]'hb_n) = 0#64 := by rw [evp, evn]; exact hst.hdisj b hb_le
      have hPV_b : ∀ k (_hk : k < 64) (hidx : 64 * b + k < n),
          ((prevCol[64 * b + k + 1]'(by have := hst.hlen; omega) : Int) -
           (prevCol[64 * b + k]'(by have := hst.hlen; omega) : Int)) =
            deltaOfBits ((vp[b]'hb_v).getLsbD k) ((vn[b]'hb_n).getLsbD k) := by
        intro k _ hidx
        have hdiv : (64 * b + k) / 64 = b := by omega
        have hmod : (64 * b + k) % 64 = k := by omega
        simpa [hdiv, hmod, evp, evn] using hst.hdelta (64 * b + k) hidx
      have hBlk := hBlkStep b (vp[b]'hb_v) (vn[b]'hb_n) hinP hinN hPM hHP hHN hHD (fun _ => hCarry) hPV_b
      dsimp only at hBlk
      rcases hStep : myersStep64 (vp[b]'hb_v) (vn[b]'hb_n)
          (if revQ then buildRevSlicePeqWord q qStart n b tByte else buildSlicePeqWord q qStart n b tByte)
          hinP hinN with ⟨Pout, Mout, Ph, Mh⟩
      rw [hStep] at hBlk; dsimp only at hBlk ⊢
      rcases hBlk with ⟨hDisjOut, hDisjH, hLanes⟩
      let vp' := vp.setIfInBounds b Pout
      let vn' := vn.setIfInBounds b Mout
      have hvp'Sz : vp'.size = nBlk := by simp [vp', hvpSz]
      have hvn'Sz : vn'.size = nBlk := by simp [vn', hvnSz]
      rcases carry63_props Ph Mh hDisjH with ⟨hNP, hNN, hNDisj, hNP0, hNN0⟩
      have hCarryNext : ((curCol[64 * (b + 1)]'(by dsimp only [nBlk, myersNumBlocks] at hblt1; omega) : Int) -
                         (prevCol[64 * (b + 1)]'(by have := hst.hlen; dsimp only [nBlk, myersNumBlocks] at hblt1; omega) : Int)) =
                        deltaOfBits (((Ph >>> 63) &&& 1#64).getLsbD 0) (((Mh >>> 63) &&& 1#64).getLsbD 0) := by
        have hidx63 : 64 * b + 63 < n := by dsimp only [nBlk, myersNumBlocks] at hblt1; omega
        have hl63 := (hLanes 63 (by decide) hidx63).1
        have hc_eq : curCol[64 * (b + 1)]'(by dsimp only [nBlk, myersNumBlocks] at hblt1; omega) =
            curCol[64 * b + 63 + 1]'(by omega) := rfl
        have hp_eq : prevCol[64 * (b + 1)]'(by have := hst.hlen; dsimp only [nBlk, myersNumBlocks] at hblt1; omega) =
            prevCol[64 * b + 63 + 1]'(by have := hst.hlen; omega) := rfl
        rw [hc_eq, hp_eq, hNP0, hNN0]; exact hl63
      have hPrefDisj' : ∀ r (_hr : r < b + 1), (vp'[r]'(by omega)) &&& (vn'[r]'(by omega)) = 0#64 := by
        intro r hr
        by_cases hrb : b = r
        · subst hrb
          rw [Array.getElem_setIfInBounds_self, Array.getElem_setIfInBounds_self]; exact hDisjOut
        · rw [Array.getElem_setIfInBounds_ne (by omega) hrb,
              Array.getElem_setIfInBounds_ne (by omega) hrb]
          exact hPrefDisj r (by omega)
      have hSuff' : ∀ r (_hr1 : b + 1 ≤ r) (hr2 : r < nBlk),
          vp'[r]'(by omega) = st.vp[r]'(by have := hst.hvpSz; omega) ∧
          vn'[r]'(by omega) = st.vn[r]'(by have := hst.hvnSz; omega) := by
        intro r hr1 hr2
        have hne : b ≠ r := by omega
        rw [Array.getElem_setIfInBounds_ne (by omega) hne,
            Array.getElem_setIfInBounds_ne (by omega) hne]
        exact hSuffSame r (by omega) hr2
      have hPrefDelta' : ∀ i (_hi : i < 64 * (b + 1)) (hin : i < n),
          ((curCol[i + 1]'(by omega) : Int) - (curCol[i]'(by omega) : Int)) =
            deltaOfBits ((vp'[i / 64]'(by omega)).getLsbD (i % 64))
                        ((vn'[i / 64]'(by omega)).getLsbD (i % 64)) := by
        intro i hi hin
        by_cases hib : i < 64 * b
        · have hne : b ≠ i / 64 := by omega
          have hd1 : i / 64 < vp.size := by rw [hvpSz]; exact div64_lt_myersNumBlocks i n hin
          have hd2 : i / 64 < vn.size := by rw [hvnSz]; exact div64_lt_myersNumBlocks i n hin
          rw [Array.getElem_setIfInBounds_ne hd1 hne, Array.getElem_setIfInBounds_ne hd2 hne]
          exact hPrefDelta i hib hin
        · have hdiv_eq : i / 64 = b := by omega
          have hk_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
          have hid : 64 * b + (i % 64) = i := by have := Nat.div_add_mod i 64; omega
          have hl := (hLanes (i % 64) hk_lt (by omega)).2
          have hg1 : vp'[i / 64]'(by omega) = Pout := by
            simp only [vp', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          have hg2 : vn'[i / 64]'(by omega) = Mout := by
            simp only [vn', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          rw [hg1, hg2]; simpa [hid] using hl
      exact ih (b + 1) hblt1 (by omega) _ _ vp' vn' hvp'Sz hvn'Sz
        hNP hNN hNDisj hCarryNext hPrefDisj' hSuff' hPrefDelta'
  have hCarry0 : ((curCol[64 * 0]'(by omega) : Int) - (prevCol[64 * 0]'(by have := hst.hlen; omega) : Int)) =
      deltaOfBits ((1#64 : BitVec 64).getLsbD 0) ((0#64 : BitVec 64).getLsbD 0) := by
    have hc0 : curCol[0]'(by omega) = cur0 := stepCol_getElem_zero qs tByte cur0 prevCol hprevL_qs
    have hhd : prevCol.headD 0 = prevCol[0]'(by have := hst.hlen; omega) := by
      cases prevCol with
      | nil => simp at hprevL_qs
      | cons _ _ => rfl
    have hd1 : deltaOfBits ((1#64 : BitVec 64).getLsbD 0) ((0#64 : BitVec 64).getLsbD 0) = 1 := by decide
    simp only [Nat.mul_zero, hc0, cur0, hhd, hd1]; omega
  exact hloop (nBlk - 1) 0 hnBlk_pos (by omega) 1#64 0#64 st.vp st.vn hst.hvpSz hst.hvnSz
    (by decide) (by decide) (by decide) hCarry0
    (fun _ hr => by omega) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ hi _ => by omega)

private theorem myersSliceRowScores_spec (q : ByteArray) (qStart n : Nat) (revQ : Bool)
    (t : ByteArray) (tStart m : Nat) (revT : Bool)
    (hqBnd : qStart + n ≤ q.size) (htBnd : tStart + m ≤ t.size) :
    let qs := if revQ then (subsliceBytes q qStart n).reverse else subsliceBytes q qStart n
    let ts := if revT then (subsliceBytes t tStart m).reverse else subsliceBytes t tStart m
    let arr := myersSliceRowScores q qStart n revQ t tStart m revT
    ∃ (hSz : arr.size = m + 1),
      ∀ j (hj : j ≤ m),
        IsOptimalEditDistance qs (ts.take j) (arr[j]'(by omega)) := by
  intro qs ts arr
  have hqs_len : qs.length = n := by dsimp only [qs]; split <;> simp [subsliceBytes_length q qStart n hqBnd]
  have hts_len : ts.length = m := by dsimp only [ts]; split <;> simp [subsliceBytes_length t tStart m htBnd]
  dsimp only [arr]; unfold myersSliceRowScores
  by_cases hn0 : (n == 0) = true
  · have hnz : n = 0 := beq_iff_eq.mp hn0
    have hqs_nil : qs = [] := List.eq_nil_iff_length_eq_zero.mpr (hqs_len.trans hnz)
    simp only [hn0, ↓reduceIte]
    refine ⟨by simp, ?_⟩
    intro j hj
    rw [Array.getElem_ofFn, hqs_nil]
    have hlen_take : (ts.take j).length = j := by rw [List.length_take, hts_len]; omega
    simpa [hlen_take] using IsOptimalEditDistance.empty_left (ts.take j)
  · have hnPos : 0 < n := by
      have : n ≠ 0 := fun h => hn0 (beq_iff_eq.mpr h)
      omega
    simp only [hn0, Bool.false_eq_true, ↓reduceIte]
    let nBlk := myersNumBlocks n
    let remBit := (n - 1) % 64
    have hloop : ∀ (rem j : Nat) (_hj : j ≤ m) (_hrem : m - j = rem)
        (st : MyersColState) (out : Array Nat)
        (hst : SliceMyersMatchesCol n (refNWColAt qs ts j) st)
        (houtSz : out.size = j + 1)
        (houtOpt : ∀ k (_hk : k ≤ j), IsOptimalEditDistance qs (ts.take k) (out[k]'(by omega))),
        let res := myersSliceRowScoresLoop q qStart n revQ t tStart m revT nBlk remBit j st out
        res.size = m + 1 ∧
        ∀ k (hk : k < res.size), IsOptimalEditDistance qs (ts.take k) (res[k]'hk) := by
      intro rem
      induction rem with
      | zero =>
        intro j hj hrem st out _ houtSz houtOpt
        have hjeq : j = m := by omega
        subst j
        have hnlt : ¬(m < m) := by omega
        have hloop_z : myersSliceRowScoresLoop q qStart n revQ t tStart m revT nBlk remBit m st out = out := by
          unfold myersSliceRowScoresLoop; simp only [hnlt, ↓reduceDIte]
        dsimp only; rw [hloop_z]
        exact ⟨houtSz, fun k hk => houtOpt k (by omega)⟩
      | succ rem' ih =>
        intro j hj hrem st out hst houtSz houtOpt
        have hj_lt : j < m := by omega
        let ti := if revT then tStart + (m - 1 - j) else tStart + j
        have hti_lt : ti < t.size := by dsimp only [ti]; split <;> omega
        have ht_byte : t[ti]'hti_lt = ts[j]'(by omega) := by
          dsimp only [ti, ts]
          cases revT with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact (subsliceBytes_getElem t tStart m j htBnd hj_lt).symm
          | true =>
            simp only [↓reduceIte]
            rw [List.getElem_reverse]
            simp only [subsliceBytes_length t tStart m htBnd]
            exact (subsliceBytes_getElem t tStart m (m - 1 - j) htBnd (by omega)).symm
        have hStep := stepSliceMyersBlocks_matches q qStart n revQ hqBnd hnPos
          (t[ti]'hti_lt) (refNWColAt qs ts j) st hst
        dsimp only at hStep
        let resS := stepSliceMyersBlocksLoop q qStart n revQ (t[ti]'hti_lt) nBlk remBit 0 1#64 0#64
          st.vp st.vn st.score
        let vp' := resS.1
        let vn' := resS.2.1
        let sc' := resS.2.2
        have hStepEq : stepSliceMyersBlocksLoop q qStart n revQ (t[ti]'hti_lt) (myersNumBlocks n) ((n - 1) % 64) 0 1#64 0#64
            st.vp st.vn st.score = (vp', vn', sc') := rfl
        rw [hStepEq] at hStep; dsimp only at hStep
        have hcol_succ : stepCol qs (t[ti]'hti_lt) ((refNWColAt qs ts j).headD 0 + 1) (refNWColAt qs ts j) =
            refNWColAt qs ts (j + 1) := by
          rw [ht_byte, ← refNWColAt_succ qs ts j (by omega)]
        rw [hcol_succ] at hStep
        let out' := out.push sc'
        have hout'Sz : out'.size = (j + 1) + 1 := by simp [out', houtSz]
        have hout'Opt : ∀ k (_hk : k ≤ j + 1), IsOptimalEditDistance qs (ts.take k) (out'[k]'(by omega)) := by
          intro k hk
          by_cases hkj : k ≤ j
          · have hg : out'[k]'(by omega) = out[k]'(by omega) := Array.getElem_push_lt (by omega)
            rw [hg]; exact houtOpt k hkj
          · have hkeq : k = j + 1 := by omega
            subst k
            have hg : out'[j + 1]'(by omega) = sc' := by
              have : j + 1 = out.size := by omega
              simp [out', this]
            have hsc_eq : sc' = (refNWColAt qs ts (j + 1))[n]'(by have := hStep.hlen; omega) := hStep.hscore
            rw [hg, hsc_eq]
            have hopt_col := (refNWColAt_optimal qs ts (j + 1)).hopt n (by omega)
            have htake_qs : qs.take n = qs := by simpa [hqs_len] using List.take_length (l := qs)
            rwa [htake_qs] at hopt_col
        have hloop_s : myersSliceRowScoresLoop q qStart n revQ t tStart m revT nBlk remBit j st out =
            myersSliceRowScoresLoop q qStart n revQ t tStart m revT nBlk remBit (j + 1)
              { vp := vp', vn := vn', score := sc' } out' := by
          conv => lhs; unfold myersSliceRowScoresLoop
          have hti_def : (if revT then tStart + (m - 1 - j) else tStart + j) < t.size := hti_lt
          simp only [hj_lt, hti_def, ↓reduceDIte]
          rfl
        dsimp only; rw [hloop_s]
        exact ih (j + 1) (by omega) (by omega) { vp := vp', vn := vn', score := sc' } out'
          hStep hout'Sz hout'Opt
    have hst0 : SliceMyersMatchesCol n (refNWColAt qs ts 0) (initMyersColState n) := by
      have h0 : refNWColAt qs ts 0 = initCol n := by simp [refNWColAt, hqs_len]
      rw [h0]; exact initSliceMyers_matches n
    let out0 := (Array.mkEmpty (m + 1)).push n
    have hout0Sz : out0.size = 0 + 1 := rfl
    have hout0Opt : ∀ k (_hk : k ≤ 0), IsOptimalEditDistance qs (ts.take k) (out0[k]'(by omega)) := by
      intro k hk
      have hk0 : k = 0 := by omega
      subst k
      have hg : out0[0]'(by omega) = n := rfl
      rw [hg, List.take_zero]
      simpa [hqs_len] using IsOptimalEditDistance.empty_right qs
    rcases hloop m 0 (Nat.zero_le _) (Nat.sub_zero m) (initMyersColState n) out0 hst0 hout0Sz hout0Opt with
      ⟨hSzF, hOptF⟩
    exact ⟨hSzF, fun j hj => hOptF j (by omega)⟩

private theorem findBestHirschbergMidLoop_spec (fwd rev : Array Nat) (m j bestD bestJ : Nat)
    (hfSz : fwd.size = m + 1) (hrSz : rev.size = m + 1)
    (hj_le : j ≤ m + 1) (hbestJ : bestJ ≤ m)
    (hbestEq : bestD = (fwd[bestJ]'(by omega)) + (rev[m - bestJ]'(by omega)))
    (hbestMin : ∀ k (_hk : k < j) (_hkm : k ≤ m),
      bestD ≤ (fwd[k]'(by omega)) + (rev[m - k]'(by omega))) :
    let (dOut, jOut) := findBestHirschbergMidLoop fwd rev m j bestD bestJ
    ∃ (hjOut : jOut ≤ m),
      dOut = (fwd[jOut]'(by omega)) + (rev[m - jOut]'(by omega)) ∧
      ∀ k (_hkm : k ≤ m), dOut ≤ (fwd[k]'(by omega)) + (rev[m - k]'(by omega)) := by
  induction hrem : (m + 1) - j generalizing j bestD bestJ with
  | zero =>
    have hjeq : j = m + 1 := by omega
    subst j
    have hnle : ¬(m + 1 ≤ m) := by omega
    have hloop_z : findBestHirschbergMidLoop fwd rev m (m + 1) bestD bestJ = (bestD, bestJ) := by
      unfold findBestHirschbergMidLoop; simp only [hnle, ↓reduceIte]
    dsimp only; rw [hloop_z]
    exact ⟨hbestJ, hbestEq, fun k hkm => hbestMin k (by omega) hkm⟩
  | succ rem ih =>
    have hj_m : j ≤ m := by omega
    have h1 : j < fwd.size := by omega
    have h2 : m - j < rev.size := by omega
    let tot := (fwd[j]'h1) + (rev[m - j]'h2)
    by_cases hlt : tot < bestD
    · have hloop_s : findBestHirschbergMidLoop fwd rev m j bestD bestJ =
          findBestHirschbergMidLoop fwd rev m (j + 1) tot j := by
        conv => lhs; unfold findBestHirschbergMidLoop
        simp only [hj_m, h1, h2, ↓reduceIte, ↓reduceDIte]
        change (if tot < bestD then _ else _) = _
        simp only [hlt, ↓reduceIte]; rfl
      dsimp only; rw [hloop_s]
      exact ih (j + 1) tot j (by omega) hj_m rfl (fun k hk hkm => by
        by_cases hkj : k < j
        · have := hbestMin k hkj hkm; omega
        · have hkeq : k = j := by omega
          subst k; exact Nat.le_refl _) (by omega)
    · have hloop_s : findBestHirschbergMidLoop fwd rev m j bestD bestJ =
          findBestHirschbergMidLoop fwd rev m (j + 1) bestD bestJ := by
        conv => lhs; unfold findBestHirschbergMidLoop
        simp only [hj_m, h1, h2, ↓reduceIte, ↓reduceDIte]
        change (if tot < bestD then _ else _) = _
        simp only [hlt, ↓reduceIte]
      dsimp only; rw [hloop_s]
      exact ih (j + 1) bestD bestJ (by omega) hbestJ hbestEq (fun k hk hkm => by
        by_cases hkj : k < j
        · exact hbestMin k hkj hkm
        · have hkeq : k = j := by omega
          subst k; dsimp only [tot] at hlt; omega) (by omega)

/-- **Primitive 10 Certification Theorem (`myersHirschbergSplit_certified`)**:
    `Simd.myersHirschbergSplit` finds an exact optimal midpoint `jMid ≤ m` minimizing
    `D(qs₁, ts.take j) + D(qs₂, ts.drop j)` across all `0 ≤ j ≤ m`! -/
theorem myersHirschbergSplit_certified (q : ByteArray) (qStart n : Nat)
    (t : ByteArray) (tStart m : Nat)
    (hqBnd : qStart + n ≤ q.size) (htBnd : tStart + m ≤ t.size)
    (hBound32 : n + m < UInt32.size)
    (hSzU64 : q.size < UInt64.size ∧ t.size < UInt64.size) :
    let raw := Simd.myersHirschbergSplit q (UInt64.ofNat qStart) (UInt64.ofNat n)
                                         t (UInt64.ofNat tStart) (UInt64.ofNat m)
    let bestD := (raw >>> 32).toNat
    let jMid := (raw &&& 0xFFFFFFFF).toNat
    let mid := n / 2
    let qs₁ := subsliceBytes q qStart mid
    let qs₂ := subsliceBytes q (qStart + mid) (n - mid)
    let ts := subsliceBytes t tStart m
    jMid ≤ m ∧
    ∃ (dL dR : Nat → Nat),
      (∀ j, j ≤ ts.length → IsOptimalEditDistance qs₁ (ts.take j) (dL j)) ∧
      (∀ j, j ≤ ts.length → IsOptimalEditDistance qs₂ (ts.drop j) (dR j)) ∧
      bestD = dL jMid + dR jMid ∧
      (∀ j, j ≤ ts.length → dL jMid + dR jMid ≤ dL j + dR j) := by
  intro raw bestD jMid mid qs₁ qs₂ ts
  have hqs_u : (UInt64.ofNat qStart).toNat = qStart := UInt64.toNat_ofNat_of_lt (by omega)
  have hql_u : (UInt64.ofNat n).toNat = n := UInt64.toNat_ofNat_of_lt (by omega)
  have hts_u : (UInt64.ofNat tStart).toNat = tStart := UInt64.toNat_ofNat_of_lt (by omega)
  have htl_u : (UInt64.ofNat m).toNat = m := UInt64.toNat_ofNat_of_lt (by omega)
  have hts_len : ts.length = m := subsliceBytes_length t tStart m htBnd
  let fwd := myersSliceRowScores q qStart mid false t tStart m false
  let rev := myersSliceRowScores q (qStart + mid) (n - mid) true t tStart m true
  rcases myersSliceRowScores_spec q qStart mid false t tStart m false (by omega) htBnd with ⟨hfSz, hfOpt⟩
  rcases myersSliceRowScores_spec q (qStart + mid) (n - mid) true t tStart m true (by omega) htBnd with ⟨hrSz, hrOpt⟩
  change fwd.size = m + 1 at hfSz
  change rev.size = m + 1 at hrSz
  simp only [Bool.false_eq_true, ↓reduceIte] at hfOpt hrOpt
  have hd0_1 : 0 < fwd.size := by omega
  have hd0_2 : m < rev.size := by omega
  let d0 := (fwd[0]'hd0_1) + (rev[m]'hd0_2)
  have hMidSpec := findBestHirschbergMidLoop_spec fwd rev m 1 d0 0 hfSz hrSz
    (by omega) (Nat.zero_le _) (by simp [d0])
    (fun k hk _ => by
      have hk0 : k = 0 := by omega
      subst hk0
      simp only [Nat.sub_zero]
      exact Nat.le_refl _)
  rcases hLoop : findBestHirschbergMidLoop fwd rev m 1 d0 0 with ⟨dOut, jOut⟩
  rw [hLoop] at hMidSpec; dsimp only at hMidSpec
  rcases hMidSpec with ⟨hjOut_le, hdOut_eq, hMinAll⟩
  have hraw_eq : raw = ((UInt64.ofNat dOut) <<< 32) ||| ((UInt64.ofNat jOut) &&& 0xFFFFFFFF) := by
    dsimp only [raw]; unfold Simd.myersHirschbergSplit myersHirschbergSplitCore
    rw [hqs_u, hql_u, hts_u, htl_u]
    have hd0_1' : 0 < (myersSliceRowScores q qStart (n / 2) false t tStart m false).size := hd0_1
    have hd0_2' : m < (myersSliceRowScores q (qStart + n / 2) (n - n / 2) true t tStart m true).size := hd0_2
    have hLoop' : findBestHirschbergMidLoop
        (myersSliceRowScores q qStart (n / 2) false t tStart m false)
        (myersSliceRowScores q (qStart + n / 2) (n - n / 2) true t tStart m true) m 1
        (((myersSliceRowScores q qStart (n / 2) false t tStart m false)[0]'hd0_1') +
         ((myersSliceRowScores q (qStart + n / 2) (n - n / 2) true t tStart m true)[m]'hd0_2')) 0 =
        (dOut, jOut) := hLoop
    simp only [Nat.min_eq_left (by omega : qStart ≤ q.size),
               Nat.min_eq_left (by omega : n ≤ q.size - qStart),
               Nat.min_eq_left (by omega : tStart ≤ t.size),
               Nat.min_eq_left (by omega : m ≤ t.size - tStart),
               hd0_1', hd0_2', ↓reduceDIte, hLoop']
  -- Bound `dOut ≤ n + m < UInt32.size` and `jOut ≤ m < UInt32.size`
  have hdOut_le : dOut ≤ n + m := by
    have h1 := IsOptimalEditDistance.le_length_add (hfOpt jOut hjOut_le)
    have h2 := IsOptimalEditDistance.le_length_add (hrOpt (m - jOut) (by omega))
    rw [subsliceBytes_length q qStart mid (by omega), List.length_take, hts_len] at h1
    rw [List.length_reverse, subsliceBytes_length q (qStart + mid) (n - mid) (by omega),
        List.length_take, List.length_reverse, hts_len] at h2
    change fwd[jOut]'_ ≤ _ at h1
    change rev[m - jOut]'_ ≤ _ at h2
    omega
  have hd_u32 : dOut < UInt32.size := by omega
  have hj_u32 : jOut < UInt32.size := by omega
  have hbestD_eq : bestD = dOut := by
    dsimp only [bestD]; rw [hraw_eq]; exact u64_pack_hi dOut jOut hd_u32
  have hjMid_eq : jMid = jOut := by
    dsimp only [jMid]; rw [hraw_eq]; exact u64_pack_lo dOut jOut hj_u32
  rw [hbestD_eq, hjMid_eq]
  let dL (j : Nat) : Nat := if h : j < fwd.size then fwd[j]'h else 0
  let dR (j : Nat) : Nat := if h : m - j < rev.size then rev[m - j]'h else 0
  refine ⟨hjOut_le, dL, dR, ?_, ?_, ?_, ?_⟩
  · intro j hj
    rw [hts_len] at hj
    have h : j < fwd.size := by omega
    dsimp only [dL]; simp only [h, ↓reduceDIte]
    exact hfOpt j hj
  · intro j hj
    rw [hts_len] at hj
    have h : m - j < rev.size := by omega
    dsimp only [dR]; simp only [h, ↓reduceDIte]
    have hr := hrOpt (m - j) (by omega)
    -- `(ts.reverse).take (m - j) = (ts.drop j).reverse`!
    have hrev_take : ts.reverse.take (m - j) = (ts.drop j).reverse := by
      rw [List.reverse_drop, hts_len]
    change IsOptimalEditDistance qs₂.reverse (ts.reverse.take (m - j)) _ at hr
    rw [hrev_take, IsOptimalEditDistance_reverse_iff] at hr
    exact hr
  · have h1 : jOut < fwd.size := by omega
    have h2 : m - jOut < rev.size := by omega
    dsimp only [dL, dR]; simp only [h1, h2, ↓reduceDIte]; exact hdOut_eq
  · intro j hj
    rw [hts_len] at hj
    have h1 : jOut < fwd.size := by omega
    have h2 : m - jOut < rev.size := by omega
    have h3 : j < fwd.size := by omega
    have h4 : m - j < rev.size := by omega
    dsimp only [dL, dR]; simp only [h1, h2, h3, h4, ↓reduceDIte]
    rw [← hdOut_eq]; exact hMinAll j hj

/-! ### Single-Character Zero-Allocation Base Case (`qLen == 1`) -/

def findCharInSliceLoop (qByte : UInt8) (t : @& ByteArray) (tStart tLen k : Nat) : Option Nat :=
  if _hk : k < tLen then
    if ht : tStart + k < t.size then
      if qByte == t[tStart + k]'ht then
        some k
      else
        findCharInSliceLoop qByte t tStart tLen (k + 1)
    else
      none
  else
    none
termination_by tLen - k

def alignSingleQueryChar (qByte : UInt8) (t : @& ByteArray) (tStart tLen : Nat) (acc : Trace) : Trace :=
  if tLen == 0 then
    .ins :: acc
  else
    match findCharInSliceLoop qByte t tStart tLen 0 with
    | some pos =>
      let acc1 := prependDelLoop (tLen - 1 - pos) acc
      let acc2 := .eq :: acc1
      prependDelLoop pos acc2
    | none =>
      let acc1 := prependDelLoop (tLen - 1) acc
      .diff :: acc1

private theorem findCharInSliceLoop_spec (qByte : UInt8) (t : ByteArray) (tStart tLen k : Nat)
    (htBnd : tStart + tLen ≤ t.size) (hk_le : k ≤ tLen)
    (hNoneBefore : ∀ r (_hr : r < k), qByte ≠ t[tStart + r]'(by omega)) :
    match findCharInSliceLoop qByte t tStart tLen k with
    | some pos => ∃ (hpos : pos < tLen), qByte = t[tStart + pos]'(by omega)
    | none     => ∀ r (_hr : r < tLen), qByte ≠ t[tStart + r]'(by omega) := by
  induction hrem : tLen - k generalizing k with
  | zero =>
    have hkeq : k = tLen := by omega
    subst k
    unfold findCharInSliceLoop
    have hnlt : ¬(tLen < tLen) := by omega
    simp only [hnlt, ↓reduceDIte]
    exact hNoneBefore
  | succ rem ih =>
    have hk_lt : k < tLen := by omega
    have ht_lt : tStart + k < t.size := by omega
    unfold findCharInSliceLoop
    simp only [hk_lt, ht_lt, ↓reduceDIte]
    by_cases hqt : (qByte == t[tStart + k]'ht_lt) = true
    · simp only [hqt, ↓reduceIte]
      exact ⟨hk_lt, beq_iff_eq.mp hqt⟩
    · have hqtf : (qByte == t[tStart + k]'ht_lt) = false := Bool.eq_false_iff.mpr hqt
      simp only [hqtf, Bool.false_eq_true, ↓reduceIte]
      exact ih (k + 1) (by omega) (fun r hr => by
        by_cases hrk : r < k
        · exact hNoneBefore r hrk
        · have hreq : r = k := by omega
          subst r; exact fun he => hqt (beq_iff_eq.mpr he)) (by omega)

private theorem singleChar_no_match_lb (c : UInt8) (ys : List UInt8) (tr : Trace)
    (hv : ValidGlobalTrace [c] ys tr)
    (hNoMatch : ∀ y, y ∈ ys → c ≠ y) :
    ys.length ≤ traceEditCost tr := by
  generalize hxs : ([c] : List UInt8) = xs at hv
  induction hv generalizing c with
  | nil => cases hxs
  | eq hxy _ =>
    injection hxs with hc_eq hnil
    subst hc_eq
    exact False.elim (hNoMatch _ List.mem_cons_self hxy)
  | diff _ hrest _ =>
    injection hxs with _ hnil
    rw [← hnil] at hrest
    have hlb := hrest.length_dist_le_cost
    simp only [List.length_nil, List.length_cons, traceEditCost, EditOp.editCost] at hlb ⊢
    omega
  | ins hrest _ =>
    injection hxs with _ hnil
    rw [← hnil] at hrest
    have hlb := hrest.length_dist_le_cost
    simp only [List.length_nil, traceEditCost, EditOp.editCost] at hlb ⊢
    omega
  | del hrest ih =>
    have hrec := ih c (fun y hy => hNoMatch y (List.mem_cons_of_mem _ hy)) hxs
    simp only [List.length_cons, traceEditCost, EditOp.editCost]
    omega

private theorem alignSingleQueryChar_certified (q : ByteArray) (qStart : Nat)
    (t : ByteArray) (tStart tLen : Nat) (acc : Trace)
    (hqBnd : qStart + 1 ≤ q.size) (htBnd : tStart + tLen ≤ t.size) :
    ∃ trLocal,
      alignSingleQueryChar (q[qStart]'(by omega)) t tStart tLen acc = trLocal ++ acc ∧
      ValidGlobalTrace (subsliceBytes q qStart 1) (subsliceBytes t tStart tLen) trLocal ∧
      IsOptimalEditDistance (subsliceBytes q qStart 1) (subsliceBytes t tStart tLen)
        (traceEditCost trLocal) := by
  let qByte := q[qStart]'(by omega)
  have hqs1 : subsliceBytes q qStart 1 = [qByte] := by
    apply List.ext_getElem
    · rw [subsliceBytes_length q qStart 1 hqBnd]; rfl
    · intro k hk1 _
      rw [subsliceBytes_length q qStart 1 hqBnd] at hk1
      have hk0 : k = 0 := by omega
      subst k
      simpa using subsliceBytes_getElem q qStart 1 0 hqBnd (by decide)
  unfold alignSingleQueryChar
  by_cases ht0 : (tLen == 0) = true
  · have htz : tLen = 0 := beq_iff_eq.mp ht0
    subst tLen
    simp only [beq_self_eq_true, ↓reduceIte]
    refine ⟨[.ins], rfl, ?_, ?_⟩
    · rw [hqs1, subsliceBytes_zero_len]; exact .ins .nil
    · rw [hqs1, subsliceBytes_zero_len]
      simpa [traceEditCost, EditOp.editCost] using IsOptimalEditDistance.empty_right [qByte]
  · have htPos : 1 ≤ tLen := by
      have : tLen ≠ 0 := fun h => ht0 (beq_iff_eq.mpr h)
      omega
    simp only [ht0, Bool.false_eq_true, ↓reduceIte]
    have hSpec := findCharInSliceLoop_spec qByte t tStart tLen 0 htBnd (Nat.zero_le _) (fun _ hr => by omega)
    cases hFind : findCharInSliceLoop qByte t tStart tLen 0 with
    | some pos =>
      rw [hFind] at hSpec
      rcases hSpec with ⟨hpos_lt, hq_eq_t⟩
      let trLocal := List.replicate pos EditOp.del ++ [.eq] ++ List.replicate (tLen - 1 - pos) EditOp.del
      have hout_eq :
          prependDelLoop pos (.eq :: prependDelLoop (tLen - 1 - pos) acc) = trLocal ++ acc := by
        rw [prependDelLoop_eq_append, prependDelLoop_eq_append]
        dsimp only [trLocal]
        simp [List.append_assoc]
      have hts_decomp : subsliceBytes t tStart tLen =
          subsliceBytes t tStart pos ++ [t[tStart + pos]'(by omega)] ++
          subsliceBytes t (tStart + pos + 1) (tLen - 1 - pos) := by
        have hlen_eq : tLen = (pos + 1) + (tLen - 1 - pos) := by omega
        conv => lhs; rw [hlen_eq]
        rw [subsliceBytes_split t tStart (pos + 1) (tLen - 1 - pos) (by omega),
            subsliceBytes_split t tStart pos 1 (by omega)]
        have h1 : subsliceBytes t (tStart + pos) 1 = [t[tStart + pos]'(by omega)] := by
          apply List.ext_getElem
          · rw [subsliceBytes_length t (tStart + pos) 1 (by omega)]; rfl
          · intro k hk1 _
            rw [subsliceBytes_length t (tStart + pos) 1 (by omega)] at hk1
            have hk0 : k = 0 := by omega
            subst k
            simpa using subsliceBytes_getElem t (tStart + pos) 1 0 (by omega) (by decide)
        rw [h1, show tStart + (pos + 1) = tStart + pos + 1 by omega]
      have hv1 : ValidGlobalTrace ([] : List UInt8) (subsliceBytes t tStart pos)
          (List.replicate pos .del) := by
        simpa [subsliceBytes_length t tStart pos (by omega)] using
          ValidGlobalTrace.empty_left_replicate (subsliceBytes t tStart pos)
      have hv2 : ValidGlobalTrace [qByte] [t[tStart + pos]'(by omega)] [.eq] :=
        .eq hq_eq_t .nil
      have hv3 : ValidGlobalTrace ([] : List UInt8) (subsliceBytes t (tStart + pos + 1) (tLen - 1 - pos))
          (List.replicate (tLen - 1 - pos) .del) := by
        simpa [subsliceBytes_length t (tStart + pos + 1) (tLen - 1 - pos) (by omega)] using
          ValidGlobalTrace.empty_left_replicate (subsliceBytes t (tStart + pos + 1) (tLen - 1 - pos))
      have hvAll : ValidGlobalTrace (subsliceBytes q qStart 1) (subsliceBytes t tStart tLen) trLocal := by
        rw [hqs1, hts_decomp]
        simpa [trLocal, List.append_assoc] using (hv1.append hv2).append hv3
      have hcost : traceEditCost trLocal = tLen - 1 := by
        dsimp only [trLocal]
        rw [traceEditCost_append, traceEditCost_append,
            traceEditCost_replicate_del, traceEditCost_replicate_del]
        simp only [traceEditCost, EditOp.editCost]
        omega
      refine ⟨trLocal, hout_eq, hvAll, ⟨⟨trLocal, hvAll, rfl⟩, ?_⟩⟩
      intro tr' hv'
      have hlb := hv'.length_dist_le_cost
      rw [subsliceBytes_length q qStart 1 hqBnd,
          subsliceBytes_length t tStart tLen htBnd] at hlb
      rw [hcost]; omega
    | none =>
      rw [hFind] at hSpec
      let trLocal := EditOp.diff :: List.replicate (tLen - 1) EditOp.del
      have hout_eq : EditOp.diff :: prependDelLoop (tLen - 1) acc = trLocal ++ acc := by
        rw [prependDelLoop_eq_append]; rfl
      have hts_cons : subsliceBytes t tStart tLen =
          (t[tStart]'(by omega)) :: subsliceBytes t (tStart + 1) (tLen - 1) := by
        have hlen_eq : tLen = 1 + (tLen - 1) := by omega
        conv => lhs; rw [hlen_eq]
        rw [subsliceBytes_split t tStart 1 (tLen - 1) (by omega)]
        have h1 : subsliceBytes t tStart 1 = [t[tStart]'(by omega)] := by
          apply List.ext_getElem
          · rw [subsliceBytes_length t tStart 1 (by omega)]; rfl
          · intro k hk1 _
            rw [subsliceBytes_length t tStart 1 (by omega)] at hk1
            have hk0 : k = 0 := by omega
            subst k
            simpa using subsliceBytes_getElem t tStart 1 0 (by omega) (by decide)
        rw [h1]; rfl
      have hne0 : qByte ≠ t[tStart]'(by omega) := by
        simpa using hSpec 0 (by omega)
      have hvRest : ValidGlobalTrace ([] : List UInt8) (subsliceBytes t (tStart + 1) (tLen - 1))
          (List.replicate (tLen - 1) .del) := by
        simpa [subsliceBytes_length t (tStart + 1) (tLen - 1) (by omega)] using
          ValidGlobalTrace.empty_left_replicate (subsliceBytes t (tStart + 1) (tLen - 1))
      have hvAll : ValidGlobalTrace (subsliceBytes q qStart 1) (subsliceBytes t tStart tLen) trLocal := by
        rw [hqs1, hts_cons]
        exact .diff hne0 hvRest
      have hcost : traceEditCost trLocal = tLen := by
        dsimp only [trLocal]
        simp only [traceEditCost, EditOp.editCost, traceEditCost_replicate_del]
        omega
      refine ⟨trLocal, hout_eq, hvAll, ⟨⟨trLocal, hvAll, rfl⟩, ?_⟩⟩
      intro tr' hv'
      rw [hqs1] at hv'
      have hNoMem : ∀ y, y ∈ subsliceBytes t tStart tLen → qByte ≠ y := by
        intro y hy
        rcases List.mem_iff_getElem.mp hy with ⟨k, hk, rfl⟩
        rw [subsliceBytes_length t tStart tLen htBnd] at hk
        rw [subsliceBytes_getElem t tStart tLen k htBnd hk]
        exact hSpec k hk
      have hlb := singleChar_no_match_lb qByte (subsliceBytes t tStart tLen) tr' hv' hNoMem
      rw [subsliceBytes_length t tStart tLen htBnd] at hlb
      rw [hcost]; exact hlb

/-! ### Recursive Hirschberg Divide-and-Conquer with Right-to-Left Accumulator -/

def execHirschbergLoop (q : @& ByteArray) (qStart qLen : Nat)
    (t : @& ByteArray) (tStart tLen : Nat) (acc : Trace) : Trace :=
  let lcp := min (Simd.lcpSkip q (UInt64.ofNat qStart) t (UInt64.ofNat tStart)).toNat (min qLen tLen)
  let qs1 := qStart + lcp
  let ql1 := qLen - lcp
  let ts1 := tStart + lcp
  let tl1 := tLen - lcp
  let lcs := (Simd.lcsSkip q (UInt64.ofNat qs1) (UInt64.ofNat ql1)
                           t (UInt64.ofNat ts1) (UInt64.ofNat tl1)).toNat
  let ql := ql1 - lcs
  let tl := tl1 - lcs
  let accSuf := prependEqLoop lcs acc
  let accMid :=
    if ql = 0 then
      prependDelLoop tl accSuf
    else if tl = 0 then
      prependInsLoop ql accSuf
    else if ql = 1 then
      if hq1 : qs1 < q.size then
        alignSingleQueryChar (q[qs1]'hq1) t ts1 tl accSuf
      else
        prependInsLoop ql (prependDelLoop tl accSuf)
    else if ql + tl ≤ 64 then
      let qSub := sliceByteArray q qs1 (qs1 + ql)
      let tSub := sliceByteArray t ts1 (ts1 + tl)
      execMyersTracebackNW qSub tSub ++ accSuf
    else
      let raw := Simd.myersHirschbergSplit q (UInt64.ofNat qs1) (UInt64.ofNat ql)
                                           t (UInt64.ofNat ts1) (UInt64.ofNat tl)
      let jMid := min tl (raw &&& 0xFFFFFFFF).toNat
      let mid := ql / 2
      let accR := execHirschbergLoop q (qs1 + mid) (ql - mid) t (ts1 + jMid) (tl - jMid) accSuf
      execHirschbergLoop q qs1 mid t ts1 jMid accR
  prependEqLoop lcp accMid
termination_by qLen
decreasing_by
  all_goals omega

private theorem subsliceBytes_eq_sliceByteArray (b : ByteArray) (start len : Nat)
    (hbnd : start + len ≤ b.size) :
    bytesToList (sliceByteArray b start (start + len)) = subsliceBytes b start len := by
  rw [bytesToList_sliceByteArray b start (start + len) (by omega) hbnd]
  unfold subsliceBytes
  apply List.ext_getElem
  · simp [bytesToList_length]; omega
  · intro k hk1 hk2
    simp only [List.getElem_drop, List.getElem_take]

private theorem execHirschbergLoop_certified (q : ByteArray) (qStart qLen : Nat)
    (t : ByteArray) (tStart tLen : Nat) (acc : Trace)
    (hqBnd : qStart + qLen ≤ q.size) (htBnd : tStart + tLen ≤ t.size)
    (hBound32 : q.size + t.size < UInt32.size) :
    ∃ trSub,
      execHirschbergLoop q qStart qLen t tStart tLen acc = trSub ++ acc ∧
      ValidGlobalTrace (subsliceBytes q qStart qLen) (subsliceBytes t tStart tLen) trSub ∧
      IsOptimalEditDistance (subsliceBytes q qStart qLen) (subsliceBytes t tStart tLen)
        (traceEditCost trSub) := by
  induction qLen using Nat.strongRecOn generalizing qStart tStart tLen acc with
  | ind qLen ih =>
    have hSzU64 : q.size < UInt64.size ∧ t.size < UInt64.size := by
      have : UInt32.size < UInt64.size := by decide
      omega
    have hlcpCert := lcpSkip_slice_certified q qStart qLen t tStart tLen hqBnd htBnd hSzU64
    dsimp only at hlcpCert
    let lcp := min (Simd.lcpSkip q (UInt64.ofNat qStart) t (UInt64.ofNat tStart)).toNat (min qLen tLen)
    rcases hlcpCert with ⟨hlcpQ, hlcpT, hlcpEq⟩
    let qs1 := qStart + lcp
    let ql1 := qLen - lcp
    let ts1 := tStart + lcp
    let tl1 := tLen - lcp
    have hlcsCert := lcsSkip_slice_certified q qs1 ql1 t ts1 tl1 (by omega) (by omega) hSzU64
    dsimp only at hlcsCert
    let lcs := (Simd.lcsSkip q (UInt64.ofNat qs1) (UInt64.ofNat ql1)
                             t (UInt64.ofNat ts1) (UInt64.ofNat tl1)).toNat
    rcases hlcsCert with ⟨hlcsQ, hlcsT, hlcsEq⟩
    let ql := ql1 - lcs
    let tl := tl1 - lcs
    let accSuf := prependEqLoop lcs acc
    -- Prove interior `(qs1, ql, ts1, tl)` produces `trMid ++ accSuf` with valid & optimal `trMid`!
    have hMid : ∃ trMid,
        (if ql = 0 then prependDelLoop tl accSuf
         else if tl = 0 then prependInsLoop ql accSuf
         else if ql = 1 then
           if hq1 : qs1 < q.size then alignSingleQueryChar (q[qs1]'hq1) t ts1 tl accSuf
           else prependInsLoop ql (prependDelLoop tl accSuf)
         else if ql + tl ≤ 64 then
           let qSub := sliceByteArray q qs1 (qs1 + ql)
           let tSub := sliceByteArray t ts1 (ts1 + tl)
           execMyersTracebackNW qSub tSub ++ accSuf
         else
           let raw := Simd.myersHirschbergSplit q (UInt64.ofNat qs1) (UInt64.ofNat ql)
                                                t (UInt64.ofNat ts1) (UInt64.ofNat tl)
           let jMid := min tl (raw &&& 0xFFFFFFFF).toNat
           let mid := ql / 2
           let accR := execHirschbergLoop q (qs1 + mid) (ql - mid) t (ts1 + jMid) (tl - jMid) accSuf
           execHirschbergLoop q qs1 mid t ts1 jMid accR) = trMid ++ accSuf ∧
        ValidGlobalTrace (subsliceBytes q qs1 ql) (subsliceBytes t ts1 tl) trMid ∧
        IsOptimalEditDistance (subsliceBytes q qs1 ql) (subsliceBytes t ts1 tl) (traceEditCost trMid) := by
      by_cases hql0 : ql = 0
      · simp only [hql0, ↓reduceIte]
        refine ⟨List.replicate tl .del, prependDelLoop_eq_append tl accSuf, ?_, ?_⟩
        · rw [subsliceBytes_zero_len]
          simpa [subsliceBytes_length t ts1 tl (by omega)] using
            ValidGlobalTrace.empty_left_replicate (subsliceBytes t ts1 tl)
        · rw [subsliceBytes_zero_len, traceEditCost_replicate_del]
          simpa [subsliceBytes_length t ts1 tl (by omega)] using
            IsOptimalEditDistance.empty_left (subsliceBytes t ts1 tl)
      · simp only [hql0, ↓reduceIte]
        by_cases htl0 : tl = 0
        · simp only [htl0, ↓reduceIte]
          refine ⟨List.replicate ql .ins, prependInsLoop_eq_append ql accSuf, ?_, ?_⟩
          · rw [subsliceBytes_zero_len]
            simpa [subsliceBytes_length q qs1 ql (by omega)] using
              ValidGlobalTrace.empty_right_replicate (subsliceBytes q qs1 ql)
          · rw [subsliceBytes_zero_len, traceEditCost_replicate_ins]
            simpa [subsliceBytes_length q qs1 ql (by omega)] using
              IsOptimalEditDistance.empty_right (subsliceBytes q qs1 ql)
        · simp only [htl0, ↓reduceIte]
          by_cases hql1 : ql = 1
          · have hqs1_lt : qs1 < q.size := by omega
            simp only [hql1, hqs1_lt, ↓reduceIte, ↓reduceDIte]
            exact alignSingleQueryChar_certified q qs1 t ts1 tl accSuf (by omega) (by omega)
          · simp only [hql1, ↓reduceIte]
            by_cases hSmall : ql + tl ≤ 64
            · simp only [hSmall, ↓reduceIte]
              let qSub := sliceByteArray q qs1 (qs1 + ql)
              let tSub := sliceByteArray t ts1 (ts1 + tl)
              have hqSubL := subsliceBytes_eq_sliceByteArray q qs1 ql (by omega)
              have htSubL := subsliceBytes_eq_sliceByteArray t ts1 tl (by omega)
              have htSub32 : tSub.size < UInt32.size := by
                have hlen := bytesToList_length tSub
                rw [htSubL, subsliceBytes_length t ts1 tl (by omega)] at hlen
                have : 64 < UInt32.size := by decide
                omega
              rcases execMyersTracebackNW_certified qSub tSub htSub32 with ⟨hV, hC⟩
              rw [hqSubL, htSubL] at hV hC
              refine ⟨execMyersTracebackNW qSub tSub, rfl, hV, ?_⟩
              rw [hC]
              exact refEditDistList_isOptimal (subsliceBytes q qs1 ql) (subsliceBytes t ts1 tl)
            · simp only [hSmall, ↓reduceIte]
              have hql_ge2 : 2 ≤ ql := by omega
              have hSplitCert := myersHirschbergSplit_certified q qs1 ql t ts1 tl
                (by omega) (by omega) (by omega) hSzU64
              dsimp only at hSplitCert
              let raw := Simd.myersHirschbergSplit q (UInt64.ofNat qs1) (UInt64.ofNat ql)
                                                   t (UInt64.ofNat ts1) (UInt64.ofNat tl)
              rcases hSplitCert with ⟨hjMid_le, dL, dR, hOptL, hOptR, _, hMinMid⟩
              have hjmin : min tl (raw &&& 0xFFFFFFFF).toNat = (raw &&& 0xFFFFFFFF).toNat :=
                Nat.min_eq_right hjMid_le
              let jMid := (raw &&& 0xFFFFFFFF).toNat
              let mid := ql / 2
              have hmid_lt : mid < qLen := by dsimp only [mid, ql, ql1]; omega
              have hrem_lt : ql - mid < qLen := by dsimp only [mid, ql, ql1]; omega
              rcases ih (ql - mid) hrem_lt (qs1 + mid) (ts1 + jMid) (tl - jMid) accSuf
                (by omega) (by omega) with ⟨trR, hEqR, hvR, hOptTrR⟩
              let accR := execHirschbergLoop q (qs1 + mid) (ql - mid) t (ts1 + jMid) (tl - jMid) accSuf
              rcases ih mid hmid_lt qs1 ts1 jMid accR (by omega) (by omega) with
                ⟨trL, hEqL, hvL, hOptTrL⟩
              have hts_take : (subsliceBytes t ts1 tl).take jMid = subsliceBytes t ts1 jMid := by
                have hlen_tl : tl = jMid + (tl - jMid) := by omega
                conv => lhs; arg 2; rw [hlen_tl]
                rw [subsliceBytes_split t ts1 jMid (tl - jMid) (by omega),
                    List.take_left' (subsliceBytes_length t ts1 jMid (by omega))]
              have hts_drop : (subsliceBytes t ts1 tl).drop jMid = subsliceBytes t (ts1 + jMid) (tl - jMid) := by
                have hlen_tl : tl = jMid + (tl - jMid) := by omega
                conv => lhs; arg 2; rw [hlen_tl]
                rw [subsliceBytes_split t ts1 jMid (tl - jMid) (by omega),
                    List.drop_left' (subsliceBytes_length t ts1 jMid (by omega))]
              have hqs_app : subsliceBytes q qs1 ql =
                  subsliceBytes q qs1 mid ++ subsliceBytes q (qs1 + mid) (ql - mid) := by
                have hlen_ql : ql = mid + (ql - mid) := by omega
                conv => lhs; rw [hlen_ql]
                exact subsliceBytes_split q qs1 mid (ql - mid) (by omega)
              have hjMid_ts : jMid ≤ (subsliceBytes t ts1 tl).length := by
                rw [subsliceBytes_length t ts1 tl (by omega)]; exact hjMid_le
              have hcL : traceEditCost trL = dL jMid := by
                rw [← hts_take] at hOptTrL
                exact IsOptimalEditDistance.unique hOptTrL (hOptL jMid hjMid_ts)
              have hcR : traceEditCost trR = dR jMid := by
                rw [← hts_drop] at hOptTrR
                exact IsOptimalEditDistance.unique hOptTrR (hOptR jMid hjMid_ts)
              rw [← hts_take] at hvL
              rw [← hts_drop] at hvR
              rcases hirschberg_split_optimal dL dR hOptL hOptR hjMid_ts hMinMid hvL hcL hvR hcR with
                ⟨hvJoin, hOptJoin⟩
              rw [← hqs_app] at hvJoin hOptJoin
              refine ⟨trL ++ trR, ?_, hvJoin, hOptJoin⟩
              have hjmin' : min tl ((Simd.myersHirschbergSplit q (UInt64.ofNat qs1) (UInt64.ofNat ql)
                                      t (UInt64.ofNat ts1) (UInt64.ofNat tl) &&& 0xFFFFFFFF).toNat) = jMid := hjmin
              rw [hjmin']
              change execHirschbergLoop q qs1 mid t ts1 jMid accR = (trL ++ trR) ++ accSuf
              rw [hEqL, show accR = trR ++ accSuf from hEqR, List.append_assoc]
    rcases hMid with ⟨trMid, hMidEq, hvMid, hOptMid⟩
    -- Reassemble `lcp` prefix + `trMid` + `lcs` suffix!
    let trFull := List.replicate lcp .eq ++ trMid ++ List.replicate lcs .eq
    have hLoopEq : execHirschbergLoop q qStart qLen t tStart tLen acc = trFull ++ acc := by
      conv => lhs; unfold execHirschbergLoop
      dsimp only [lcp, qs1, ql1, ts1, tl1, lcs, ql, tl]
      change prependEqLoop lcp _ = _
      rw [hMidEq, prependEqLoop_eq_append]
      dsimp only [accSuf, trFull]
      rw [prependEqLoop_eq_append]
      simp [List.append_assoc]
    have hDecompQ : subsliceBytes q qStart qLen =
        subsliceBytes q qStart lcp ++ (subsliceBytes q qs1 ql ++ subsliceBytes q (qs1 + ql) lcs) := by
      have h1 : qLen = lcp + ql1 := by omega
      have h2 : ql1 = ql + lcs := by omega
      conv => lhs; rw [h1]
      rw [subsliceBytes_split q qStart lcp ql1 (by omega)]
      conv => lhs; rhs; rw [h2]
      rw [subsliceBytes_split q qs1 ql lcs (by omega)]
    have hDecompT : subsliceBytes t tStart tLen =
        subsliceBytes t tStart lcp ++ (subsliceBytes t ts1 tl ++ subsliceBytes t (ts1 + tl) lcs) := by
      have h1 : tLen = lcp + tl1 := by omega
      have h2 : tl1 = tl + lcs := by omega
      conv => lhs; rw [h1]
      rw [subsliceBytes_split t tStart lcp tl1 (by omega)]
      conv => lhs; rhs; rw [h2]
      rw [subsliceBytes_split t ts1 tl lcs (by omega)]
    rcases validGlobalTrace_replicate_eq (subsliceBytes q qStart lcp) with ⟨hvPref, hcPref⟩
    rw [subsliceBytes_length q qStart lcp (by omega)] at hvPref hcPref
    rcases validGlobalTrace_replicate_eq (subsliceBytes q (qs1 + ql) lcs) with ⟨hvSuf, hcSuf⟩
    rw [subsliceBytes_length q (qs1 + ql) lcs (by omega)] at hvSuf hcSuf
    have hvFull : ValidGlobalTrace (subsliceBytes q qStart qLen) (subsliceBytes t tStart tLen) trFull := by
      rw [hDecompQ, hDecompT, ← hlcpEq,
          show ts1 + tl = ts1 + (tl1 - lcs) from rfl,
          show qs1 + ql = qs1 + (ql1 - lcs) from rfl,
          ← hlcsEq]
      simpa [trFull, List.append_assoc] using hvPref.append (hvMid.append hvSuf)
    have hCostEq : traceEditCost trFull = traceEditCost trMid := by
      dsimp only [trFull]
      rw [traceEditCost_append, traceEditCost_append, hcPref, hcSuf]
      omega
    have hOptFull : IsOptimalEditDistance (subsliceBytes q qStart qLen) (subsliceBytes t tStart tLen)
        (traceEditCost trFull) := by
      rw [hDecompQ, hDecompT, hlcpEq,
          show qs1 + ql = qs1 + (ql1 - lcs) from rfl,
          show ts1 + tl = ts1 + (tl1 - lcs) from rfl,
          hlcsEq, hCostEq,
          IsOptimalEditDistance_append_eq_left,
          IsOptimalEditDistance_append_eq_right]
      exact hOptMid
    exact ⟨trFull, hLoopEq, hvFull, hOptFull⟩

/-- **Linear-Space Hirschberg + Bidirectional Myers Global Alignment Engine**:
    Computes exact optimal global edit distance AND certified Extended/Classic CIGAR in
    $O(n + m)$ Workspace memory! -/
def execHirschbergAlign (q t : @& ByteArray) (cigarFormat : UInt8)
    (_hBound : q.size + t.size < UInt32.size) : MyersAlignOutput :=
  let tr := execHirschbergLoop q 0 q.size t 0 t.size []
  let d := traceEditCost tr
  { distance  := UInt32.ofNat d
    tStart    := 0
    tEnd      := t.size
    locations := #[(0, t.size)]
    trace     := tr
    cigar     := traceToCigar tr (cigarFormat == 1) }

/-- **End-to-End Hirschberg Linear-Space Global Alignment Certification Theorem**. -/
theorem execHirschbergAlign_certified (q t : ByteArray) (cigarFormat : UInt8)
    (hBound : q.size + t.size < UInt32.size) :
    let out := execHirschbergAlign q t cigarFormat hBound
    IsOptimalEditDistance (bytesToList q) (bytesToList t) out.distance.toNat ∧
    ValidGlobalTrace (bytesToList q) (bytesToList t) out.trace ∧
    traceEditCost out.trace = out.distance.toNat := by
  unfold execHirschbergAlign
  rcases execHirschbergLoop_certified q 0 q.size t 0 t.size [] (by omega) (by omega) hBound with
    ⟨trSub, hEq, hv, hOpt⟩
  rw [List.append_nil] at hEq
  rw [subsliceBytes_zero_full q, subsliceBytes_zero_full t, ← hEq] at hv hOpt
  have hd_le := IsOptimalEditDistance.le_length_add hOpt
  rw [bytesToList_length, bytesToList_length] at hd_le
  have hu32 : (UInt32.ofNat (traceEditCost (execHirschbergLoop q 0 q.size t 0 t.size []))).toNat =
      traceEditCost (execHirschbergLoop q 0 q.size t 0 t.size []) :=
    UInt32.toNat_ofNat_of_lt (by omega)
  dsimp only
  rw [hu32]
  exact ⟨hOpt, hv, rfl⟩

end LeanAlign.ExecDP
