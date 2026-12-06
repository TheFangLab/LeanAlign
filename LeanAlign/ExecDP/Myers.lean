import LeanAlign.RefDP
import LeanAlign.ExecDP.Levenshtein
import LeanAlign.ExecDP.Traceback
import LeanAlign.Primitives.Simd

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP
open LeanAlign.Primitives
open LeanAlign.Primitives.Simd

/-!
# Layer 3 Extension: Arbitrary-Length Multi-Block 64-Bit Myers Engine & Edlib Full Mode Closure

Connects the `bv_decide`-certified 64-bit register algebra (`LeanAlign.Primitives.BitVecSimd`)
and whitelisted `@[extern]` slice micro-kernels (`LeanAlign.Primitives.Simd`) to the Layer 2
column-major reference DP (`refNWColAt` / `refHWColAt`) and Layer 1 declarative specifications
(`IsOptimalEditDistance`, `IsOptimalPrefixDistance`, `IsOptimalInfixDistance`).

Supports all three Edlib alignment modes:
- `NW`  (`mode = 0`): Global end-to-end alignment
- `SHW` (`mode = 1`): Prefix semi-global alignment (free trailing target deletions)
- `HW`  (`mode = 2`): Infix semi-global alignment (free leading & trailing target deletions)
across all three task granularities (`DISTANCE`, `LOCATIONS` optimal end-set, `PATH` verified CIGAR).
-/

/-! ## 1. `Peq` Equality Bitmask Lemma -/

private theorem getLsbD_one_shift (k m : Nat) (hk : k < 64) :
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

private theorem buildPeqWordLoop_getLsbD (q : ByteArray) (base k : Nat) (hk : k ≤ 64)
    (ch : UInt8) (acc : BitVec 64) (m : Nat) (hm : m < 64) :
    (buildPeqWordLoop q base k ch acc).getLsbD m =
      if m < k then
        acc.getLsbD m
      else
        (acc.getLsbD m ||
          if hidx : base + m < q.size then q[base + m]'hidx == ch else false) := by
  induction hrem : 64 - k generalizing k acc with
  | zero =>
    have hkeq : k = 64 := by omega
    subst k
    unfold buildPeqWordLoop
    have hnlt : ¬(64 < 64) := by omega
    simp [hnlt, hm]
  | succ rem ih =>
    have hk_lt : k < 64 := by omega
    unfold buildPeqWordLoop
    simp only [hk_lt, ↓reduceDIte]
    let acc' :=
      if hidx : base + k < q.size then
        if q[base + k]'hidx == ch then acc ||| (1#64 <<< k) else acc
      else
        acc
    have hacc'_bit : ∀ r (hr : r < 64),
        acc'.getLsbD r =
          if r = k then
            (acc.getLsbD k || if hidx : base + k < q.size then q[base + k]'hidx == ch else false)
          else
            acc.getLsbD r := by
      intro r hr
      dsimp only [acc']
      by_cases hidx : base + k < q.size
      · simp only [hidx, ↓reduceDIte]
        by_cases hqc : q[base + k]'hidx == ch
        · simp only [hqc, ↓reduceIte, BitVec.getLsbD_or, getLsbD_one_shift k r hk_lt]
          by_cases hrk : r = k
          · subst r; simp
          · simp [hrk]
        · simp only [hqc, Bool.false_eq_true, ↓reduceIte]
          by_cases hrk : r = k
          · subst r; simp
          · simp [hrk]
      · simp only [hidx, ↓reduceDIte]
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

theorem buildPeqWord_getLsbD (q : ByteArray) (b : Nat) (ch : UInt8) (k : Nat) (hk : k < 64) :
    (buildPeqWord q b ch).getLsbD k =
      (if hidx : 64 * b + k < q.size then q[64 * b + k]'hidx == ch else false) := by
  unfold buildPeqWord
  rw [buildPeqWordLoop_getLsbD q (64 * b) 0 (by omega) ch 0#64 k hk]
  simp

/-! ## 2. Representation Invariant `MyersMatchesCol` & Multi-Block Step Proof -/

theorem div64_lt_myersNumBlocks (i n : Nat) (hi : i < n) :
    i / 64 < myersNumBlocks n := by
  unfold myersNumBlocks
  omega

/-- Exact representation invariant relating a `MyersColState` to a mathematical column `col : List Nat`. -/
structure MyersMatchesCol (q : ByteArray) (col : List Nat) (st : MyersColState) : Prop where
  hlen   : col.length = q.size + 1
  hvpSz  : st.vp.size = myersNumBlocks q.size
  hvnSz  : st.vn.size = myersNumBlocks q.size
  hdisj  : ∀ b (_hb : b < myersNumBlocks q.size),
             (st.vp[b]'(by omega)) &&& (st.vn[b]'(by omega)) = 0#64
  hdelta : ∀ i (hi : i < q.size),
             ((col[i + 1]'(by omega) : Int) - (col[i]'(by omega) : Int)) =
               deltaOfBits ((st.vp[i / 64]'(by rw [hvpSz]; exact div64_lt_myersNumBlocks i q.size hi)).getLsbD (i % 64))
                           ((st.vn[i / 64]'(by rw [hvnSz]; exact div64_lt_myersNumBlocks i q.size hi)).getLsbD (i % 64))
  hscore : st.score = col[q.size]'(by omega)

theorem initMyersColState_matches (q : ByteArray) :
    MyersMatchesCol q (initCol q.size) (initMyersColState q.size) := by
  unfold initMyersColState
  refine ⟨initCol_length q.size, by simp, by simp, ?_, ?_, ?_⟩
  · intro b _hb
    simp
  · intro i hi
    have hmod : i % 64 < 64 := Nat.mod_lt i (by decide)
    have h18 : (18446744073709551615#64 : BitVec 64) = BitVec.allOnes 64 := rfl
    simp [initCol, deltaOfBits]
    rw [h18, BitVec.getLsbD_allOnes]
    simp only [hmod, decide_true, ↓reduceIte]
    omega
  · simp [initCol]

private theorem bv_and_eq_zero_disjoint (P M : BitVec 64) (hPM : P &&& M = 0#64) (k : Nat) :
    !(P.getLsbD k && M.getLsbD k) = true := by
  have hz : (P &&& M).getLsbD k = false := by rw [hPM]; simp
  rw [BitVec.getLsbD_and] at hz
  simp [hz]

private theorem hin_word_props (posBit negBit : Bool) (hDisj : !(posBit && negBit) = true) :
    let hinP : BitVec 64 := if posBit then 1#64 else 0#64
    let hinN : BitVec 64 := if negBit then 1#64 else 0#64
    hinP &&& ~~~1#64 = 0#64 ∧
    hinN &&& ~~~1#64 = 0#64 ∧
    hinP &&& hinN = 0#64 ∧
    hinP.getLsbD 0 = posBit ∧
    hinN.getLsbD 0 = negBit := by
  cases posBit <;> cases negBit <;> (try simp at hDisj) <;> decide

/-- Single 64-row Myers block theorem: given incoming carry `(hinP, hinN)` encoding
    `curCol[64*b] - prevCol[64*b]`, `myersStep64` computes exact vertical deltas `(Pout, Mout)`
    and horizontal deltas `(Ph, Mh)` for all valid rows `k < 64` (`64*b + k < q.size`)! -/
private theorem myersStep64_matches_block (q : ByteArray) (tByte : UInt8)
    (prevCol : List Nat) (hprevLen : prevCol.length = q.size + 1)
    (cur0 : Nat) (b : Nat)
    (P M hinP hinN : BitVec 64)
    (hPM : P &&& M = 0#64)
    (hHinP : hinP &&& ~~~1#64 = 0#64)
    (hHinN : hinN &&& ~~~1#64 = 0#64)
    (hHinDisj : hinP &&& hinN = 0#64)
    (hBaseH : ∀ (h64 : 64 * b ≤ q.size),
      (((stepCol (bytesToList q) tByte cur0 prevCol)[64 * b]'(by
        rw [stepCol_length _ _ _ _ (by rw [bytesToList_length]; exact hprevLen), bytesToList_length]; omega) : Int) -
       (prevCol[64 * b]'(by omega) : Int)) =
        deltaOfBits (hinP.getLsbD 0) (hinN.getLsbD 0))
    (hPrevV : ∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
      ((prevCol[64 * b + k + 1]'(by omega) : Int) - (prevCol[64 * b + k]'(by omega) : Int)) =
        deltaOfBits (P.getLsbD k) (M.getLsbD k)) :
    let Eq := buildPeqWord q b tByte
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    let curCol := stepCol (bytesToList q) tByte cur0 prevCol
    (Pout &&& Mout = 0#64) ∧
    (Ph &&& Mh = 0#64) ∧
    (∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
      ((curCol[64 * b + k + 1]'(by
        rw [stepCol_length _ _ _ _ (by rw [bytesToList_length]; exact hprevLen), bytesToList_length]; omega) : Int) -
       (prevCol[64 * b + k + 1]'(by omega) : Int)) =
        deltaOfBits (Ph.getLsbD k) (Mh.getLsbD k) ∧
      ((curCol[64 * b + k + 1]'(by
        rw [stepCol_length _ _ _ _ (by rw [bytesToList_length]; exact hprevLen), bytesToList_length]; omega) : Int) -
       (curCol[64 * b + k]'(by
        rw [stepCol_length _ _ _ _ (by rw [bytesToList_length]; exact hprevLen), bytesToList_length]; omega) : Int)) =
        deltaOfBits (Pout.getLsbD k) (Mout.getLsbD k)) := by
  intro Eq
  rcases hStep : myersStep64 P M Eq hinP hinN with ⟨Pout, Mout, Ph, Mh⟩
  dsimp only
  let curCol := stepCol (bytesToList q) tByte cur0 prevCol
  have hcurLen : curCol.length = q.size + 1 := by
    dsimp only [curCol]
    rw [stepCol_length _ _ _ _ (by rw [bytesToList_length]; exact hprevLen), bytesToList_length]
  have hDisjPair : Pout &&& Mout = 0#64 ∧ Ph &&& Mh = 0#64 := by
    have hd := myersStep64_disjoint P M Eq hinP hinN hPM hHinP hHinN hHinDisj
    simpa [hStep] using hd
  refine ⟨hDisjPair.1, hDisjPair.2, ?_⟩
  intro k hk hidx
  induction k with
  | zero =>
    have hL0 := myersStep64_lane0 P M Eq hinP hinN hPM hHinP hHinN hHinDisj
    rw [hStep] at hL0
    dsimp only at hL0
    rcases hL0 with ⟨hPh0, hMh0, hPv0, hMv0⟩
    have hEq0 : Eq.getLsbD 0 = ((q[64 * b]'(by omega)) == tByte) := by
      have hpeq := buildPeqWord_getLsbD q b tByte 0 (by decide)
      have hb0 : 64 * b < q.size := by omega
      simpa [Eq, hb0] using hpeq
    have hrec := stepCol_getElem_succ (bytesToList q) tByte cur0 prevCol
      (by rw [bytesToList_length]; exact hprevLen) (64 * b)
      (by rw [bytesToList_length]; omega)
    dsimp only at hrec
    rw [getElem_bytesToList q (64 * b) (by omega)] at hrec
    have hDisjV0 := bv_and_eq_zero_disjoint P M hPM 0
    have hDisjH0 := bv_and_eq_zero_disjoint hinP hinN hHinDisj 0
    have hdp := scalarCell_dp_step
      (prevCol[64 * b]'(by omega))
      (prevCol[64 * b + 1]'(by omega))
      (curCol[64 * b]'(by omega))
      (P.getLsbD 0) (M.getLsbD 0) (Eq.getLsbD 0) (hinP.getLsbD 0) (hinN.getLsbD 0)
      hDisjV0 hDisjH0 (hPrevV 0 (by decide) hidx) (hBaseH (by omega))
    dsimp only at hdp
    rw [← hPh0, ← hMh0, ← hPv0, ← hMv0, hEq0] at hdp
    have hcur_eq : curCol[64 * b + 1]'(by omega) =
        min (prevCol[64 * b]'(by omega) + if (q[64 * b]'(by omega) == tByte) = true then 0 else 1)
            (min (curCol[64 * b]'(by omega) + 1) (prevCol[64 * b + 1]'(by omega) + 1)) := hrec
    rw [← hcur_eq] at hdp
    exact ⟨hdp.2.2.1, hdp.2.2.2⟩
  | succ k' ih =>
    have hk'_lt63 : k' < 63 := by omega
    rcases ih (by omega) (by omega) with ⟨hPrevH_k, _⟩
    have hLs := myersStep64_lane_succ P M Eq hinP hinN k' hk'_lt63 hPM hHinP hHinN hHinDisj
    rw [hStep] at hLs
    dsimp only at hLs
    rcases hLs with ⟨hPhS, hMhS, hPvS, hMvS⟩
    have hEqS : Eq.getLsbD (k' + 1) = ((q[64 * b + (k' + 1)]'hidx) == tByte) := by
      have hpeq := buildPeqWord_getLsbD q b tByte (k' + 1) hk
      simpa [Eq, hidx] using hpeq
    have hrec := stepCol_getElem_succ (bytesToList q) tByte cur0 prevCol
      (by rw [bytesToList_length]; exact hprevLen) (64 * b + (k' + 1))
      (by rw [bytesToList_length]; omega)
    dsimp only at hrec
    rw [getElem_bytesToList q (64 * b + (k' + 1)) hidx] at hrec
    have hDisjVS := bv_and_eq_zero_disjoint P M hPM (k' + 1)
    have hDisjHS := bv_and_eq_zero_disjoint Ph Mh hDisjPair.2 k'
    have hassoc1 : 64 * b + k' + 1 = 64 * b + (k' + 1) := by omega
    have hdp := scalarCell_dp_step
      (prevCol[64 * b + (k' + 1)]'(by omega))
      (prevCol[64 * b + (k' + 1) + 1]'(by omega))
      (curCol[64 * b + (k' + 1)]'(by omega))
      (P.getLsbD (k' + 1)) (M.getLsbD (k' + 1)) (Eq.getLsbD (k' + 1))
      (Ph.getLsbD k') (Mh.getLsbD k')
      hDisjVS hDisjHS
      (hPrevV (k' + 1) hk hidx)
      (by simpa [hassoc1] using hPrevH_k)
    dsimp only at hdp
    rw [← hPhS, ← hMhS, ← hPvS, ← hMvS, hEqS] at hdp
    have hcur_eq : curCol[64 * b + (k' + 1) + 1]'(by omega) =
        min (prevCol[64 * b + (k' + 1)]'(by omega) + if (q[64 * b + (k' + 1)]'hidx == tByte) = true then 0 else 1)
            (min (curCol[64 * b + (k' + 1)]'(by omega) + 1) (prevCol[64 * b + (k' + 1) + 1]'(by omega) + 1)) := hrec
    rw [← hcur_eq] at hdp
    exact ⟨hdp.2.2.1, hdp.2.2.2⟩

/-- Multi-block Myers column step theorem (`NW`/`SHW` with `hin0Pos = true`, `HW` with `hin0Pos = false`):
    advances `MyersMatchesCol` across arbitrary block counts `nBlk = (q.size + 63) / 64`! -/
theorem stepMyersCol_matches (q : ByteArray) (hqPos : 0 < q.size)
    (tByte : UInt8) (hin0Pos : Bool)
    (prevCol : List Nat) (st : MyersColState)
    (hst : MyersMatchesCol q prevCol st)
    (hHW0 : hin0Pos = false → prevCol[0]'(by have := hst.hlen; omega) = 0) :
    let cur0 := if hin0Pos then prevCol.headD 0 + 1 else 0
    MyersMatchesCol q (stepCol (bytesToList q) tByte cur0 prevCol)
      (stepMyersCol q tByte hin0Pos st) := by
  intro cur0
  let curCol := stepCol (bytesToList q) tByte cur0 prevCol
  have hprevL_q : prevCol.length = (bytesToList q).length + 1 := by
    rw [bytesToList_length]; exact hst.hlen
  have hcurLen : curCol.length = q.size + 1 := by
    dsimp only [curCol]
    rw [stepCol_length _ _ _ _ hprevL_q, bytesToList_length]
  let nBlk := myersNumBlocks q.size
  have hnBlk_pos : 0 < nBlk := by dsimp only [nBlk, myersNumBlocks]; omega
  let remBit := (q.size - 1) % 64
  have hlast_blk : (q.size - 1) / 64 = nBlk - 1 := by
    dsimp only [nBlk, myersNumBlocks]; omega
  have hlast_idx : 64 * (nBlk - 1) + remBit = q.size - 1 := by
    dsimp only [remBit]
    rw [← hlast_blk]
    have := Nat.div_add_mod (q.size - 1) 64
    omega
  have hloop : ∀ (rem : Nat) (b : Nat) (hb_le : b < nBlk) (hrem : nBlk - b = rem + 1)
      (hinP hinN : BitVec 64)
      (vp vn : Array (BitVec 64))
      (hvpSz : vp.size = nBlk) (hvnSz : vn.size = nBlk)
      (hHinP : hinP &&& ~~~1#64 = 0#64)
      (hHinN : hinN &&& ~~~1#64 = 0#64)
      (hHinDisj : hinP &&& hinN = 0#64)
      (hCarry : ((curCol[64 * b]'(by dsimp only [nBlk, myersNumBlocks] at hb_le; omega) : Int) -
                 (prevCol[64 * b]'(by have := hst.hlen; dsimp only [nBlk, myersNumBlocks] at hb_le; omega) : Int)) =
                deltaOfBits (hinP.getLsbD 0) (hinN.getLsbD 0))
      (hPrefDisj : ∀ r (hr : r < b), (vp[r]'(by omega)) &&& (vn[r]'(by omega)) = 0#64)
      (hSuffSame : ∀ r (_hr1 : b ≤ r) (hr2 : r < nBlk),
        vp[r]'(by omega) = st.vp[r]'(by have := hst.hvpSz; omega) ∧
        vn[r]'(by omega) = st.vn[r]'(by have := hst.hvnSz; omega))
      (hPrefDelta : ∀ i (_hi : i < 64 * b) (hiq : i < q.size),
        ((curCol[i + 1]'(by omega) : Int) - (curCol[i]'(by omega) : Int)) =
          deltaOfBits ((vp[i / 64]'(by omega)).getLsbD (i % 64))
                      ((vn[i / 64]'(by omega)).getLsbD (i % 64))),
      ∃ vpF vnF scF,
        stepMyersBlocksLoop q tByte nBlk remBit b hinP hinN vp vn st.score = (vpF, vnF, scF) ∧
        ∃ (hvpFSz : vpF.size = nBlk) (hvnFSz : vnF.size = nBlk),
          (∀ r (_hr : r < nBlk), (vpF[r]'(by omega)) &&& (vnF[r]'(by omega)) = 0#64) ∧
          (∀ i (hi : i < q.size),
            ((curCol[i + 1]'(by omega) : Int) - (curCol[i]'(by omega) : Int)) =
              deltaOfBits ((vpF[i / 64]'(by rw [hvpFSz]; exact div64_lt_myersNumBlocks i q.size hi)).getLsbD (i % 64))
                          ((vnF[i / 64]'(by rw [hvnFSz]; exact div64_lt_myersNumBlocks i q.size hi)).getLsbD (i % 64))) ∧
          scF = curCol[q.size]'(by omega) := by
    intro rem
    induction rem with
    | zero =>
      intro b hb_le hrem hinP hinN vp vn hvpSz hvnSz hHinP hHinN hHinDisj hCarry hPrefDisj hSuffSame hPrefDelta
      have hbeq : b = nBlk - 1 := by omega
      have hbnlt1 : ¬(b + 1 < nBlk) := by omega
      unfold stepMyersBlocksLoop
      have hb_v : b < vp.size := by omega
      have hb_n : b < vn.size := by omega
      simp only [hb_le, hb_v, hb_n, hbnlt1, ↓reduceDIte, ↓reduceIte]
      rcases hSuffSame b (Nat.le_refl b) hb_le with ⟨hvp_b, hvn_b⟩
      have hPM : (vp[b]'hb_v) &&& (vn[b]'hb_n) = 0#64 := by
        rw [hvp_b, hvn_b]; exact hst.hdisj b hb_le
      have hPrevV_b : ∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
          ((prevCol[64 * b + k + 1]'(by have := hst.hlen; omega) : Int) -
           (prevCol[64 * b + k]'(by have := hst.hlen; omega) : Int)) =
            deltaOfBits ((vp[b]'hb_v).getLsbD k) ((vn[b]'hb_n).getLsbD k) := by
        intro k hk hidx
        have hdiv : (64 * b + k) / 64 = b := by omega
        have hmod : (64 * b + k) % 64 = k := by omega
        have hd := hst.hdelta (64 * b + k) hidx
        simpa [hdiv, hmod, hvp_b, hvn_b] using hd
      have hBlk := myersStep64_matches_block q tByte prevCol hst.hlen cur0 b
        (vp[b]'hb_v) (vn[b]'hb_n) hinP hinN hPM hHinP hHinN hHinDisj
        (fun _ => hCarry) hPrevV_b
      dsimp only at hBlk
      rcases hStep : myersStep64 (vp[b]'hb_v) (vn[b]'hb_n) (buildPeqWord q b tByte) hinP hinN with
        ⟨Pout, Mout, Ph, Mh⟩
      rw [hStep] at hBlk
      dsimp only at hBlk ⊢
      rcases hBlk with ⟨hDisjOut, hDisjH, hLanes⟩
      let vp' := vp.setIfInBounds b Pout
      let vn' := vn.setIfInBounds b Mout
      have hvp'Sz : vp'.size = nBlk := by simp [vp', hvpSz]
      have hvn'Sz : vn'.size = nBlk := by simp [vn', hvnSz]
      refine ⟨vp', vn', _, rfl, hvp'Sz, hvn'Sz, ?_, ?_, ?_⟩
      · intro r hr
        by_cases hrb : r = b
        · subst hrb
          have hg1 : vp'[r]'(by omega) = Pout := Array.getElem_setIfInBounds_self ..
          have hg2 : vn'[r]'(by omega) = Mout := Array.getElem_setIfInBounds_self ..
          rw [hg1, hg2]; exact hDisjOut
        · have hr_lt : r < b := by omega
          have hg1 : vp'[r]'(by omega) = vp[r]'(by omega) :=
            Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hrb)
          have hg2 : vn'[r]'(by omega) = vn[r]'(by omega) :=
            Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hrb)
          rw [hg1, hg2]; exact hPrefDisj r hr_lt
      · intro i hi
        by_cases hib : i < 64 * b
        · have hne_b : b ≠ i / 64 := by omega
          have hdiv_lt : i / 64 < vp.size := by rw [hvpSz]; exact div64_lt_myersNumBlocks i q.size hi
          have hdiv_lt_n : i / 64 < vn.size := by rw [hvnSz]; exact div64_lt_myersNumBlocks i q.size hi
          have hg1 : vp'[i / 64]'(by rw [hvp'Sz]; exact div64_lt_myersNumBlocks i q.size hi) =
              vp[i / 64]'hdiv_lt :=
            Array.getElem_setIfInBounds_ne hdiv_lt hne_b
          have hg2 : vn'[i / 64]'(by rw [hvn'Sz]; exact div64_lt_myersNumBlocks i q.size hi) =
              vn[i / 64]'hdiv_lt_n :=
            Array.getElem_setIfInBounds_ne hdiv_lt_n hne_b
          rw [hg1, hg2]; exact hPrefDelta i hib hi
        · have hdiv_eq : i / 64 = b := by
            dsimp only [nBlk, myersNumBlocks] at hb_le hbeq; omega
          have hk_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
          have hid : 64 * b + (i % 64) = i := by
            have := Nat.div_add_mod i 64; omega
          have hl := (hLanes (i % 64) hk_lt (by omega)).2
          have hg1 : vp'[i / 64]'(by omega) = Pout := by
            simp only [vp', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          have hg2 : vn'[i / 64]'(by omega) = Mout := by
            simp only [vn', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          rw [hg1, hg2]
          simpa [hid] using hl
      · -- Final score update at `remBit = (q.size - 1) % 64`
        have hrem_lt : remBit < 64 := Nat.mod_lt _ (by decide)
        have hidx_last : 64 * b + remBit = q.size - 1 := by rw [hbeq]; exact hlast_idx
        have hl_last := (hLanes remBit hrem_lt (by omega)).1
        have hp1 : 64 * b + remBit + 1 = q.size := by omega
        have hsc_prev := hst.hscore
        have hdisj_rem := bv_and_eq_zero_disjoint Ph Mh hDisjH remBit
        cases hPh : Ph.getLsbD remBit <;> cases hMh : Mh.getLsbD remBit
        · simp only [hPh, hMh, Bool.false_eq_true, ↓reduceIte, deltaOfBits] at hl_last ⊢
          have : (curCol[q.size]'(by omega) : Int) - (prevCol[q.size]'(by have := hst.hlen; omega) : Int) = 0 := by
            simpa [hp1] using hl_last
          omega
        · simp only [hPh, hMh, Bool.false_eq_true, ↓reduceIte, deltaOfBits] at hl_last ⊢
          have : (curCol[q.size]'(by omega) : Int) - (prevCol[q.size]'(by have := hst.hlen; omega) : Int) = -1 := by
            simpa [hp1] using hl_last
          omega
        · simp only [hPh, hMh, Bool.false_eq_true, ↓reduceIte, deltaOfBits] at hl_last ⊢
          have : (curCol[q.size]'(by omega) : Int) - (prevCol[q.size]'(by have := hst.hlen; omega) : Int) = 1 := by
            simpa [hp1] using hl_last
          omega
        · rw [hPh, hMh] at hdisj_rem; simp at hdisj_rem
    | succ rem' ih =>
      intro b hb_le hrem hinP hinN vp vn hvpSz hvnSz hHinP hHinN hHinDisj hCarry hPrefDisj hSuffSame hPrefDelta
      have hblt1 : b + 1 < nBlk := by omega
      unfold stepMyersBlocksLoop
      have hb_v : b < vp.size := by omega
      have hb_n : b < vn.size := by omega
      simp only [hb_le, hb_v, hb_n, hblt1, ↓reduceDIte, ↓reduceIte]
      rcases hSuffSame b (Nat.le_refl b) hb_le with ⟨hvp_b, hvn_b⟩
      have hPM : (vp[b]'hb_v) &&& (vn[b]'hb_n) = 0#64 := by
        rw [hvp_b, hvn_b]; exact hst.hdisj b hb_le
      have hPrevV_b : ∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
          ((prevCol[64 * b + k + 1]'(by have := hst.hlen; omega) : Int) -
           (prevCol[64 * b + k]'(by have := hst.hlen; omega) : Int)) =
            deltaOfBits ((vp[b]'hb_v).getLsbD k) ((vn[b]'hb_n).getLsbD k) := by
        intro k hk hidx
        have hdiv : (64 * b + k) / 64 = b := by omega
        have hmod : (64 * b + k) % 64 = k := by omega
        have hd := hst.hdelta (64 * b + k) hidx
        simpa [hdiv, hmod, hvp_b, hvn_b] using hd
      have hBlk := myersStep64_matches_block q tByte prevCol hst.hlen cur0 b
        (vp[b]'hb_v) (vn[b]'hb_n) hinP hinN hPM hHinP hHinN hHinDisj
        (fun _ => hCarry) hPrevV_b
      dsimp only at hBlk
      rcases hStep : myersStep64 (vp[b]'hb_v) (vn[b]'hb_n) (buildPeqWord q b tByte) hinP hinN with
        ⟨Pout, Mout, Ph, Mh⟩
      rw [hStep] at hBlk
      dsimp only at hBlk ⊢
      rcases hBlk with ⟨hDisjOut, hDisjH, hLanes⟩
      let vp' := vp.setIfInBounds b Pout
      let vn' := vn.setIfInBounds b Mout
      have hvp'Sz : vp'.size = nBlk := by simp [vp', hvpSz]
      have hvn'Sz : vn'.size = nBlk := by simp [vn', hvnSz]
      rcases shift63_hin_props Ph Mh hDisjH with
        ⟨hNHinP, hNHinN, hNHinDisj, hNHinP0, hNHinN0, _⟩
      have h63_lt_q : 64 * b + 63 < q.size := by
        dsimp only [nBlk, myersNumBlocks] at hblt1; omega
      have hNextCarry : ((curCol[64 * (b + 1)]'(by dsimp only [nBlk, myersNumBlocks] at hblt1; omega) : Int) -
          (prevCol[64 * (b + 1)]'(by have := hst.hlen; dsimp only [nBlk, myersNumBlocks] at hblt1; omega) : Int)) =
          deltaOfBits (((Ph >>> 63) &&& 1#64).getLsbD 0) (((Mh >>> 63) &&& 1#64).getLsbD 0) := by
        rw [hNHinP0, hNHinN0]
        have hl63 := (hLanes 63 (by decide) h63_lt_q).1
        have h64 : 64 * b + 63 + 1 = 64 * (b + 1) := by omega
        simpa [h64] using hl63
      exact ih (b + 1) hblt1 (by omega)
        ((Ph >>> 63) &&& 1#64) ((Mh >>> 63) &&& 1#64) vp' vn' hvp'Sz hvn'Sz
        hNHinP hNHinN hNHinDisj hNextCarry
        (fun r hr => by
          by_cases hrb : r = b
          · subst hrb
            have hg1 : vp'[r]'(by omega) = Pout := Array.getElem_setIfInBounds_self ..
            have hg2 : vn'[r]'(by omega) = Mout := Array.getElem_setIfInBounds_self ..
            rw [hg1, hg2]; exact hDisjOut
          · have hg1 : vp'[r]'(by omega) = vp[r]'(by omega) :=
              Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hrb)
            have hg2 : vn'[r]'(by omega) = vn[r]'(by omega) :=
              Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hrb)
            rw [hg1, hg2]; exact hPrefDisj r (by omega))
        (fun r hr1 hr2 => by
          have hne : b ≠ r := by omega
          have hg1 : vp'[r]'(by omega) = vp[r]'(by omega) :=
            Array.getElem_setIfInBounds_ne (by omega) hne
          have hg2 : vn'[r]'(by omega) = vn[r]'(by omega) :=
            Array.getElem_setIfInBounds_ne (by omega) hne
          rw [hg1, hg2]; exact hSuffSame r (by omega) hr2)
        (fun i hi64 hiq => by
          by_cases hib : i < 64 * b
          · have hne : b ≠ i / 64 := by omega
            have hdiv_lt : i / 64 < vp.size := by rw [hvpSz]; exact div64_lt_myersNumBlocks i q.size hiq
            have hdiv_lt_n : i / 64 < vn.size := by rw [hvnSz]; exact div64_lt_myersNumBlocks i q.size hiq
            have hg1 : vp'[i / 64]'(by rw [hvp'Sz]; exact div64_lt_myersNumBlocks i q.size hiq) =
                vp[i / 64]'hdiv_lt :=
              Array.getElem_setIfInBounds_ne hdiv_lt hne
            have hg2 : vn'[i / 64]'(by rw [hvn'Sz]; exact div64_lt_myersNumBlocks i q.size hiq) =
                vn[i / 64]'hdiv_lt_n :=
              Array.getElem_setIfInBounds_ne hdiv_lt_n hne
            rw [hg1, hg2]; exact hPrefDelta i hib hiq
          · have hdiv_eq : i / 64 = b := by omega
            have hk_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
            have hid : 64 * b + (i % 64) = i := by
              have := Nat.div_add_mod i 64; omega
            have hl := (hLanes (i % 64) hk_lt (by omega)).2
            have hg1 : vp'[i / 64]'(by omega) = Pout := by
              simp only [vp', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
            have hg2 : vn'[i / 64]'(by omega) = Mout := by
              simp only [vn', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
            rw [hg1, hg2]
            simpa [hid] using hl)
  dsimp only [stepMyersCol]
  have hHin0 := hin_word_props hin0Pos false (by simp)
  rcases hHin0 with ⟨hHP0, hHN0, hHDisj0, hHP0_bit, _⟩
  have hCarry0 : ((curCol[64 * 0]'(by omega) : Int) - (prevCol[64 * 0]'(by have := hst.hlen; omega) : Int)) =
      deltaOfBits ((if hin0Pos then 1#64 else 0#64).getLsbD 0) ((0#64 : BitVec 64).getLsbD 0) := by
    rw [hHP0_bit, BitVec.getLsbD_zero]
    have hc0 : curCol[0]'(by omega) = cur0 :=
      stepCol_getElem_zero (bytesToList q) tByte cur0 prevCol hprevL_q
    simp only [Nat.mul_zero]
    rw [hc0]
    by_cases hpos : hin0Pos = true
    · have hhd : prevCol.headD 0 = prevCol[0]'(by have := hst.hlen; omega) := by
        cases prevCol with
        | nil => simp at hprevL_q
        | cons _ _ => rfl
      have hc_eq : cur0 = prevCol[0]'(by have := hst.hlen; omega) + 1 := by
        dsimp only [cur0]
        simp only [hpos, ↓reduceIte, hhd]
      have hd_eq : deltaOfBits hin0Pos false = 1 := by simp [hpos, deltaOfBits]
      rw [hc_eq, hd_eq]
      omega
    · have hf : hin0Pos = false := Bool.eq_false_iff.mpr hpos
      have hp0 := hHW0 hf
      have hc_eq : cur0 = 0 := by simp [cur0, hf]
      simp [hc_eq, hf, hp0, deltaOfBits]
  have hHN0_zero : (0#64 : BitVec 64) &&& ~~~1#64 = 0#64 := by decide
  have hHDisj0_zero : (if hin0Pos then 1#64 else 0#64) &&& 0#64 = 0#64 := by simp
  rcases hloop (nBlk - 1) 0 hnBlk_pos (by omega)
    (if hin0Pos then 1#64 else 0#64) 0#64 st.vp st.vn hst.hvpSz hst.hvnSz
    hHP0 hHN0_zero hHDisj0_zero hCarry0
    (fun _ hr => by omega)
    (fun _ _ _ => ⟨rfl, rfl⟩)
    (fun _ hi _ => by omega) with ⟨vpF, vnF, scF, hLoopEq, hvpF, hvnF, hdisjF, hdeltaF, hscF⟩
  dsimp only [nBlk, remBit] at hLoopEq
  rw [hLoopEq]
  exact ⟨hcurLen, hvpF, hvnF, hdisjF, hdeltaF, hscF⟩

/-! ## 3. Second Refinement Proofs: `myersScore` == `RefDP` (`NW`, `SHW`, `HW`) -/

private theorem myersScoreLoop_nw (q t : ByteArray) (hqPos : 0 < q.size)
    (j : Nat) (hj : j ≤ t.size)
    (st : MyersColState)
    (hst : MyersMatchesCol q (refNWColAt (bytesToList q) (bytesToList t) j) st)
    (bestD bestEnd : Nat)
    (hD : bestD = st.score) :
    (myersScoreLoop q t true false j st bestD bestEnd).1 =
      (refNWColAt (bytesToList q) (bytesToList t) t.size)[q.size]'(by
        have h := (refNWColAt_optimal (bytesToList q) (bytesToList t) t.size).hlen
        rw [bytesToList_length] at h; omega) := by
  induction hrem : t.size - j generalizing j st bestD bestEnd with
  | zero =>
    have hjeq : j = t.size := by omega
    subst j
    unfold myersScoreLoop
    have hnlt : ¬(t.size < t.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    rw [hD, hst.hscore]
  | succ rem ih =>
    have hj_lt : j < t.size := by omega
    unfold myersScoreLoop
    simp only [hj_lt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
    have hstep := stepMyersCol_matches q hqPos (t[j]'hj_lt) true
      (refNWColAt (bytesToList q) (bytesToList t) j) st hst (fun h => by cases h)
    simp only [↓reduceIte] at hstep
    have hsucc : stepCol (bytesToList q) (t[j]'hj_lt)
        ((refNWColAt (bytesToList q) (bytesToList t) j).headD 0 + 1)
        (refNWColAt (bytesToList q) (bytesToList t) j) =
        refNWColAt (bytesToList q) (bytesToList t) (j + 1) := by
      have ht_lt : j < (bytesToList t).length := by rw [bytesToList_length]; exact hj_lt
      rw [← getElem_bytesToList t j hj_lt, ← refNWColAt_succ _ _ j ht_lt]
    rw [hsucc] at hstep
    exact ih (j + 1) (by omega) _ hstep _ (j + 1) rfl (by omega)

private theorem getLastD_eq_getElem (l : List Nat) (n : Nat) (hl : l.length = n + 1) :
    l.getLastD 0 = l[n]'(by omega) := by
  induction l generalizing n with
  | nil => simp at hl
  | cons x xs ihl =>
    cases xs with
    | nil =>
      have hn : n = 0 := by simp at hl; omega
      subst hn
      rfl
    | cons y ys =>
      cases n with
      | zero => simp at hl
      | succ n' => exact ihl n' (by simp only [List.length_cons] at hl ⊢; omega)

private theorem myersScoreLoop_shw_eq_ref (q t : ByteArray) (hqPos : 0 < q.size) :
    myersScoreLoop q t true true 0 (initMyersColState q.size) q.size 0 =
      refPrefixScan (bytesToList q) (bytesToList t) := by
  have hloop : ∀ (rem : List UInt8) (j : Nat) (hj_le : j ≤ t.size)
      (hj_drop : (bytesToList t).drop j = rem)
      (st : MyersColState) (col : List Nat)
      (hst : MyersMatchesCol q col st)
      (bestD bestEnd : Nat),
      myersScoreLoop q t true true j st bestD bestEnd =
        foldMinEndAux (bytesToList q) false rem j col bestD bestEnd := by
    intro rem
    induction rem with
    | nil =>
      intro j hj_le hj_drop st col _ bestD bestEnd
      have hj_ge : (bytesToList t).length ≤ j := List.drop_eq_nil_iff.mp hj_drop
      rw [bytesToList_length] at hj_ge
      have hjeq : j = t.size := by omega
      subst j
      unfold myersScoreLoop foldMinEndAux
      have hnlt : ¬(t.size < t.size) := by omega
      simp [hnlt]
    | cons tb rest ih =>
      intro j _ hj_drop st col hst bestD bestEnd
      have hj_lt : j < t.size := by
        by_cases h : j < t.size
        · exact h
        · rw [List.drop_eq_nil_of_le (by rw [bytesToList_length]; omega)] at hj_drop
          cases hj_drop
      have htl : j < (bytesToList t).length := by rw [bytesToList_length]; exact hj_lt
      have hhd : tb :: rest = t[j]'hj_lt :: (bytesToList t).drop (j + 1) := by
        rw [← hj_drop, List.drop_eq_getElem_cons htl, getElem_bytesToList]
      have htb : tb = t[j]'hj_lt := (List.cons.inj hhd).1
      have hrest : (bytesToList t).drop (j + 1) = rest := (List.cons.inj hhd).2.symm
      unfold myersScoreLoop foldMinEndAux
      simp only [hj_lt, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      have hstep := stepMyersCol_matches q hqPos (t[j]'hj_lt) true col st hst (fun h => by cases h)
      simp only [↓reduceIte] at hstep
      rw [← htb] at hstep ⊢
      have hlast_eq : (stepMyersCol q tb true st).score =
          (stepCol (bytesToList q) tb (col.headD 0 + 1) col).getLastD 0 := by
        rw [hstep.hscore, getLastD_eq_getElem _ q.size hstep.hlen]
      rw [hlast_eq]
      by_cases hlt : (stepCol (bytesToList q) tb (col.headD 0 + 1) col).getLastD 0 < bestD
      · simp only [hlt, ↓reduceIte]
        exact ih (j + 1) (by omega) hrest _ _ hstep _ (j + 1)
      · simp only [hlt, ↓reduceIte]
        exact ih (j + 1) (by omega) hrest _ _ hstep bestD bestEnd
  dsimp only [refPrefixScan]
  have hql : (bytesToList q).length = q.size := bytesToList_length q
  have hlast0 : (initCol q.size).getLastD 0 = q.size := by
    rw [getLastD_eq_getElem (initCol q.size) q.size (initCol_length q.size),
        initCol_getElem q.size q.size (by omega)]
  rw [hql, hlast0]
  exact hloop (bytesToList t) 0 (Nat.zero_le _) (by simp)
    (initMyersColState q.size) (initCol q.size) (initMyersColState_matches q) q.size 0

private theorem hwCol_zero_is_zero (qs ts : List UInt8) (j : Nat) :
    (refHWColAt qs ts j)[0]'(by rw [(refHWColAt_optimal qs ts j).hlen]; omega) = 0 := by
  have hopt0 := (refHWColAt_optimal qs ts j).hopt 0 (Nat.zero_le _)
  simp only [List.take_zero] at hopt0
  exact IsOptimalSuffixEdit.unique hopt0 (IsOptimalSuffixEdit.empty_query (ts.take j))

private theorem myersScoreLoop_hw_eq_ref (q t : ByteArray) (hqPos : 0 < q.size) :
    myersScoreLoop q t false true 0 (initMyersColState q.size) q.size 0 =
      refInfixScan (bytesToList q) (bytesToList t) := by
  have hloop : ∀ (rem : List UInt8) (j : Nat) (hj_le : j ≤ t.size)
      (hj_drop : (bytesToList t).drop j = rem)
      (st : MyersColState)
      (hst : MyersMatchesCol q (refHWColAt (bytesToList q) (bytesToList t) j) st)
      (bestD bestEnd : Nat),
      myersScoreLoop q t false true j st bestD bestEnd =
        foldMinEndAux (bytesToList q) true rem j
          (refHWColAt (bytesToList q) (bytesToList t) j) bestD bestEnd := by
    intro rem
    induction rem with
    | nil =>
      intro j hj_le hj_drop st _ bestD bestEnd
      have hj_ge : (bytesToList t).length ≤ j := List.drop_eq_nil_iff.mp hj_drop
      rw [bytesToList_length] at hj_ge
      have hjeq : j = t.size := by omega
      subst j
      unfold myersScoreLoop foldMinEndAux
      have hnlt : ¬(t.size < t.size) := by omega
      simp [hnlt]
    | cons tb rest ih =>
      intro j _ hj_drop st hst bestD bestEnd
      have hj_lt : j < t.size := by
        by_cases h : j < t.size
        · exact h
        · rw [List.drop_eq_nil_of_le (by rw [bytesToList_length]; omega)] at hj_drop
          cases hj_drop
      have htl : j < (bytesToList t).length := by rw [bytesToList_length]; exact hj_lt
      have hhd : tb :: rest = t[j]'hj_lt :: (bytesToList t).drop (j + 1) := by
        rw [← hj_drop, List.drop_eq_getElem_cons htl, getElem_bytesToList]
      have htb : tb = t[j]'hj_lt := (List.cons.inj hhd).1
      have hrest : (bytesToList t).drop (j + 1) = rest := (List.cons.inj hhd).2.symm
      unfold myersScoreLoop foldMinEndAux
      simp only [hj_lt, ↓reduceDIte, ↓reduceIte]
      have hstep := stepMyersCol_matches q hqPos (t[j]'hj_lt) false
        (refHWColAt (bytesToList q) (bytesToList t) j) st hst
        (fun _ => hwCol_zero_is_zero (bytesToList q) (bytesToList t) j)
      simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hsucc : stepCol (bytesToList q) (t[j]'hj_lt) 0
          (refHWColAt (bytesToList q) (bytesToList t) j) =
          refHWColAt (bytesToList q) (bytesToList t) (j + 1) := by
        rw [← getElem_bytesToList t j hj_lt, ← refHWColAt_succ _ _ j htl]
      rw [← htb] at hstep ⊢
      have hlast_eq : (stepMyersCol q tb false st).score =
          (stepCol (bytesToList q) tb 0
            (refHWColAt (bytesToList q) (bytesToList t) j)).getLastD 0 := by
        rw [hstep.hscore, getLastD_eq_getElem _ q.size hstep.hlen]
      rw [hlast_eq]
      have hcol_eq : stepCol (bytesToList q) tb 0 (refHWColAt (bytesToList q) (bytesToList t) j) =
          refHWColAt (bytesToList q) (bytesToList t) (j + 1) := by
        rw [htb, hsucc]
      rw [hcol_eq] at hstep
      by_cases hlt : (stepCol (bytesToList q) tb 0 (refHWColAt (bytesToList q) (bytesToList t) j)).getLastD 0 < bestD
      · simp only [hlt, ↓reduceIte]
        rw [hcol_eq]
        exact ih (j + 1) (by omega) hrest _ hstep _ (j + 1)
      · simp only [hlt, ↓reduceIte]
        rw [hcol_eq]
        exact ih (j + 1) (by omega) hrest _ hstep bestD bestEnd
  dsimp only [refInfixScan]
  have hql : (bytesToList q).length = q.size := bytesToList_length q
  have hlast0 : (initCol q.size).getLastD 0 = q.size := by
    rw [getLastD_eq_getElem (initCol q.size) q.size (initCol_length q.size),
        initCol_getElem q.size q.size (by omega)]
  have hinit_eq : initCol (bytesToList q).length = refHWColAt (bytesToList q) (bytesToList t) 0 := rfl
  rw [hinit_eq]
  have h0_eq : refHWColAt (bytesToList q) (bytesToList t) 0 = initCol q.size := by
    simp [refHWColAt, hql]
  have hinit_st : MyersMatchesCol q (refHWColAt (bytesToList q) (bytesToList t) 0)
      (initMyersColState q.size) := by
    rw [h0_eq]; exact initMyersColState_matches q
  rw [h0_eq, hlast0]
  rw [← h0_eq]
  exact hloop (bytesToList t) 0 (Nat.zero_le _) (by simp) (initMyersColState q.size) hinit_st q.size 0

/-! ## 4. High-Speed Layer 3 Myers Execution Entrypoints & Optimality Theorems -/

/-- Bit-parallel / SIMD Myers global edit distance (`NW`, `O(n/64)` space). -/
@[inline]
def execMyersGlobalDist (q t : @& ByteArray) (_hBound : q.size + t.size < UInt32.size) : UInt32 :=
  let raw := Simd.myersScore q t 0
  (raw >>> 32).toUInt32

/-- Bit-parallel / SIMD Myers prefix semi-global (`SHW`) `(distance, firstBestEnd)`. -/
@[inline]
def execMyersPrefixScan (q t : @& ByteArray) (_hBound : q.size + t.size < UInt32.size) : UInt32 × Nat :=
  let raw := Simd.myersScore q t 1
  ((raw >>> 32).toUInt32, (raw &&& 0xFFFFFFFF).toNat)

/-- Bit-parallel / SIMD Myers infix semi-global (`HW`) `(distance, firstBestEnd)`. -/
@[inline]
def execMyersInfixScan (q t : @& ByteArray) (_hBound : q.size + t.size < UInt32.size) : UInt32 × Nat :=
  let raw := Simd.myersScore q t 2
  ((raw >>> 32).toUInt32, (raw &&& 0xFFFFFFFF).toNat)

/-- **End-to-End Myers Global (`NW`) Optimality Theorem**. -/
theorem execMyersGlobalDist_eq_ref (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    (execMyersGlobalDist q t hBound).toNat =
      refEditDistList (bytesToList q) (bytesToList t) := by
  unfold execMyersGlobalDist Simd.myersScore myersScoreCore
  by_cases hq0 : q.size == 0
  · have hqz : q.size = 0 := beq_iff_eq.mp hq0
    have hql : bytesToList q = [] := List.eq_nil_iff_length_eq_zero.mpr (by rw [bytesToList_length]; exact hqz)
    have hm0z : ((0 : UInt8) == 0) = true := rfl
    simp only [hq0, hm0z, ↓reduceIte]
    have ht_lt : t.size < UInt32.size := by omega
    rw [u64_pack_self_mask t.size ht_lt]
    have hhi := u64_pack_hi t.size t.size ht_lt
    have hu32 : ∀ (u : UInt64), u.toNat < UInt32.size → u.toUInt32.toNat = u.toNat := by
      intro u hu
      change (u.toBitVec.truncate 32).toNat = u.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt hu
    rw [hu32 _ (by rw [hhi]; exact ht_lt), hhi]
    rw [hql]
    have href := refEditDistList_isOptimal [] (bytesToList t)
    have hemp := IsOptimalEditDistance.empty_left (bytesToList t)
    rw [bytesToList_length] at hemp
    exact (IsOptimalEditDistance.unique href hemp).symm
  · have hqPos : 0 < q.size := by
      have hne : q.size ≠ 0 := fun hz => hq0 (beq_iff_eq.mpr hz)
      omega
    have hm0 : ((0 : UInt8) != 2) = true := rfl
    have hm1 : ((0 : UInt8) != 0) = false := rfl
    have hm2 : ((0 : UInt8) == 0) = true := rfl
    simp only [hq0, Bool.false_eq_true, ↓reduceIte, hm0, hm1, hm2]
    have hinit : MyersMatchesCol q (refNWColAt (bytesToList q) (bytesToList t) 0)
        (initMyersColState q.size) := by
      have h0 : refNWColAt (bytesToList q) (bytesToList t) 0 = initCol q.size := by
        simp [refNWColAt, bytesToList_length]
      rw [h0]; exact initMyersColState_matches q
    have hnw := myersScoreLoop_nw q t hqPos 0 (Nat.zero_le _) (initMyersColState q.size) hinit
      q.size 0 rfl
    rcases hLoop : myersScoreLoop q t true false 0 (initMyersColState q.size) q.size 0 with
      ⟨bestD, bestEnd⟩
    rw [hLoop] at hnw
    dsimp only at hnw ⊢
    have hts_eq : refNWColAt (bytesToList q) (bytesToList t) t.size =
        refNWColAt (bytesToList q) (bytesToList t) (bytesToList t).length := by
      rw [bytesToList_length]
    have href_eq := refNWColAt_last_eq_refEditDist (bytesToList q) (bytesToList t)
    have hbd_eq : bestD = refEditDistList (bytesToList q) (bytesToList t) := by
      rw [hnw]
      have hql : (bytesToList q).length = q.size := bytesToList_length q
      have htl : (bytesToList t).length = t.size := bytesToList_length t
      simpa [hql, htl] using href_eq
    have hd_bound : bestD < UInt32.size := by
      rw [hbd_eq]
      have hle := IsOptimalEditDistance.le_length_add
        (refEditDistList_isOptimal (bytesToList q) (bytesToList t))
      rw [bytesToList_length, bytesToList_length] at hle
      omega
    have hhi := u64_pack_hi bestD t.size hd_bound
    have hu32 : ∀ (u : UInt64), u.toNat < UInt32.size → u.toUInt32.toNat = u.toNat := by
      intro u hu
      change (u.toBitVec.truncate 32).toNat = u.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt hu
    rw [hu32 _ (by rw [hhi]; exact hd_bound), hhi, hbd_eq]

theorem execMyersGlobalDist_isOptimal (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    IsOptimalEditDistance (bytesToList q) (bytesToList t)
      (execMyersGlobalDist q t hBound).toNat := by
  rw [execMyersGlobalDist_eq_ref q t hBound]
  exact refEditDistList_isOptimal (bytesToList q) (bytesToList t)

/-- **End-to-End Myers Prefix Semi-Global (`SHW`) Optimality Theorem**. -/
theorem execMyersPrefixScan_isOptimal (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    let (d32, bestEnd) := execMyersPrefixScan q t hBound
    IsOptimalPrefixEnd (bytesToList q) (bytesToList t) d32.toNat bestEnd := by
  unfold execMyersPrefixScan Simd.myersScore myersScoreCore
  by_cases hq0 : q.size == 0
  · have hqz : q.size = 0 := beq_iff_eq.mp hq0
    have hql : bytesToList q = [] :=
      List.eq_nil_iff_length_eq_zero.mpr (by rw [bytesToList_length]; exact hqz)
    have hm1 : ((1 : UInt8) == 0) = false := rfl
    simp only [hq0, hm1, Bool.false_eq_true, ↓reduceIte, hql]
    exact ⟨IsOptimalPrefixDistance.empty_left _, Nat.zero_le _, IsOptimalEditDistance.self []⟩
  · have hqPos : 0 < q.size := by
      have hne : q.size ≠ 0 := fun hz => hq0 (beq_iff_eq.mpr hz)
      omega
    have hm0 : ((1 : UInt8) != 2) = true := rfl
    have hm1 : ((1 : UInt8) != 0) = true := rfl
    have hm2 : ((1 : UInt8) == 0) = false := rfl
    simp only [hq0, Bool.false_eq_true, ↓reduceIte, hm0, hm1, hm2]
    rw [myersScoreLoop_shw_eq_ref q t hqPos]
    have href : IsOptimalPrefixEnd (bytesToList q) (bytesToList t)
        (refPrefixScan (bytesToList q) (bytesToList t)).1
        (refPrefixScan (bytesToList q) (bytesToList t)).2 :=
      (refPrefixScan_isOptimal (bytesToList q) (bytesToList t)).1
    rcases hScan : refPrefixScan (bytesToList q) (bytesToList t) with ⟨d, bestEnd⟩
    rw [hScan] at href
    dsimp only at href ⊢
    have hd_le := IsOptimalPrefixDistance.le_query_len href.1
    rw [bytesToList_length] at hd_le
    have he_le := href.2.1
    rw [bytesToList_length] at he_le
    have hd_lt : d < UInt32.size := by omega
    have he_lt : bestEnd < UInt32.size := by omega
    have hhi := u64_pack_hi d bestEnd hd_lt
    have hlo := u64_pack_lo d bestEnd he_lt
    have hu32 : ∀ (u : UInt64), u.toNat < UInt32.size → u.toUInt32.toNat = u.toNat := by
      intro u hu
      change (u.toBitVec.truncate 32).toNat = u.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt hu
    rw [hu32 _ (by rw [hhi]; exact hd_lt), hhi, hlo]
    exact href

/-- **End-to-End Myers Infix Semi-Global (`HW`) Optimality Theorem**. -/
theorem execMyersInfixScan_isOptimal (q t : ByteArray)
    (hBound : q.size + t.size < UInt32.size) :
    let (d32, bestEnd) := execMyersInfixScan q t hBound
    IsOptimalInfixEnd (bytesToList q) (bytesToList t) d32.toNat bestEnd := by
  unfold execMyersInfixScan Simd.myersScore myersScoreCore
  by_cases hq0 : q.size == 0
  · have hqz : q.size = 0 := beq_iff_eq.mp hq0
    have hql : bytesToList q = [] :=
      List.eq_nil_iff_length_eq_zero.mpr (by rw [bytesToList_length]; exact hqz)
    have hm2 : ((2 : UInt8) == 0) = false := rfl
    simp only [hq0, hm2, Bool.false_eq_true, ↓reduceIte, hql]
    exact ⟨IsOptimalInfixDistance.empty_left _, Nat.zero_le _, IsOptimalSuffixEdit.empty_query []⟩
  · have hqPos : 0 < q.size := by
      have hne : q.size ≠ 0 := fun hz => hq0 (beq_iff_eq.mpr hz)
      omega
    have hm0 : ((2 : UInt8) != 2) = false := rfl
    have hm1 : ((2 : UInt8) != 0) = true := rfl
    have hm2 : ((2 : UInt8) == 0) = false := rfl
    simp only [hq0, Bool.false_eq_true, ↓reduceIte, hm0, hm1, hm2]
    rw [myersScoreLoop_hw_eq_ref q t hqPos]
    have href : IsOptimalInfixEnd (bytesToList q) (bytesToList t)
        (refInfixScan (bytesToList q) (bytesToList t)).1
        (refInfixScan (bytesToList q) (bytesToList t)).2 :=
      (refInfixScan_isOptimal (bytesToList q) (bytesToList t)).1
    rcases hScan : refInfixScan (bytesToList q) (bytesToList t) with ⟨d, bestEnd⟩
    rw [hScan] at href
    dsimp only at href ⊢
    have hd_le := IsOptimalSuffixEdit.le_query_len href.2.2
    rw [bytesToList_length] at hd_le
    have he_le := href.2.1
    rw [bytesToList_length] at he_le
    have hd_lt : d < UInt32.size := by omega
    have he_lt : bestEnd < UInt32.size := by omega
    have hhi := u64_pack_hi d bestEnd hd_lt
    have hlo := u64_pack_lo d bestEnd he_lt
    have hu32 : ∀ (u : UInt64), u.toNat < UInt32.size → u.toUInt32.toNat = u.toNat := by
      intro u hu
      change (u.toBitVec.truncate 32).toNat = u.toNat
      rw [BitVec.toNat_setWidth]
      exact Nat.mod_eq_of_lt hu
    rw [hu32 _ (by rw [hhi]; exact hd_lt), hhi, hlo]
    exact href

/-! ## 5. Optimal Locations Discovery & Bit-Parallel Traceback (`NW`, `SHW`, `HW`) -/

private def reverseByteArrayLoop (b : @& ByteArray) (i : Nat) (out : ByteArray) : ByteArray :=
  if h : i < b.size then
    let idx := b.size - 1 - i
    reverseByteArrayLoop b (i + 1) (out.push (b[idx]'(by omega)))
  else
    out
termination_by b.size - i

@[inline]
def reverseByteArray (b : @& ByteArray) : ByteArray :=
  reverseByteArrayLoop b 0 (ByteArray.emptyWithCapacity b.size)

private def findLastEndWithScoreLoop (scoresBytes : @& ByteArray) (m j : Nat)
    (target : UInt32) (bestIdx : Nat) : Nat :=
  if j ≤ m then
    let v := readU32LE scoresBytes j
    let best' := if v == target then j else bestIdx
    findLastEndWithScoreLoop scoresBytes m (j + 1) target best'
  else
    bestIdx
termination_by (m + 1) - j

private def sliceByteArrayLoop (b : @& ByteArray) (i stop : Nat) (out : ByteArray) : ByteArray :=
  if _hi : i < stop then
    if hb : i < b.size then
      sliceByteArrayLoop b (i + 1) stop (out.push (b[i]'hb))
    else
      out
  else
    out
termination_by stop - i

@[inline]
def sliceByteArray (b : @& ByteArray) (start stop : Nat) : ByteArray :=
  if start ≤ stop then
    sliceByteArrayLoop b start (min stop b.size) (ByteArray.emptyWithCapacity (stop - start))
  else
    ByteArray.empty

/-- Find the canonical Edlib `tStart ≤ tEnd` for an infix (`HW`) end position `tEnd` via
    windowed reverse Myers `SHW` (`win = min tEnd (q.size + bestDist)`, $O(n^2/64)$). -/
def findInfixStart (q t : @& ByteArray) (tEnd : Nat) (bestDist : UInt32) : Nat :=
  if q.size == 0 || tEnd == 0 then
    0
  else
    let win := min tEnd (q.size + bestDist.toNat)
    let qRev := reverseByteArray q
    let tWin := sliceByteArray t (tEnd - win) tEnd
    let tRev := reverseByteArray tWin
    let revScores := Simd.myersEndScores qRev tRev 1
    let maxRevLen := findLastEndWithScoreLoop revScores tRev.size 0 bestDist 0
    tEnd - maxRevLen

private def collectLocationsLoop (q t : @& ByteArray) (scoresBytes : @& ByteArray)
    (mode : UInt8) (bestDist : UInt32) (j : Nat) (acc : Array (Nat × Nat)) : Array (Nat × Nat) :=
  if j ≤ t.size then
    let sc := readU32LE scoresBytes j
    let acc' :=
      if sc == bestDist then
        let tStart := if mode == 2 then findInfixStart q t j bestDist else 0
        acc.push (tStart, j)
      else
        acc
    collectLocationsLoop q t scoresBytes mode bestDist (j + 1) acc'
  else
    acc
termination_by (t.size + 1) - j

/-- Return `(bestDist, locations)` where `locations` holds all optimal `(tStart, tEnd)` pairs
    matching Edlib's `locations` set for `NW` (`0`), `SHW` (`1`), and `HW` (`2`). -/
def execMyersLocations (q t : @& ByteArray) (mode : UInt8)
    (hBound : q.size + t.size < UInt32.size) : UInt32 × Array (Nat × Nat) :=
  if mode == 0 then
    let d := execMyersGlobalDist q t hBound
    (d, #[(0, t.size)])
  else if q.size == 0 then
    (0, #[(0, 0)])
  else
    let (d, _) :=
      if mode == 1 then execMyersPrefixScan q t hBound
      else execMyersInfixScan q t hBound
    let scoresBytes := Simd.myersEndScores q t mode
    let locs := collectLocationsLoop q t scoresBytes mode d 0 #[]
    (d, locs)

/-! ### Bit-Parallel Word-Matrix Traceback (`O(n + bestEnd)` Bit Extraction) -/

/-- Read `(Pout, Mout, Ph, Mh)` for column `j` (`0 ≤ j < effLen`) and block `b` from `traceWords`. -/
@[inline]
private def readTraceBlock (traceWords : @& ByteArray) (nBlk j b : Nat) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let base := 4 * (j * nBlk + b)
  let pOut := (readU64LE traceWords (base + 0)).toBitVec
  let mOut := (readU64LE traceWords (base + 1)).toBitVec
  let pH   := (readU64LE traceWords (base + 2)).toBitVec
  let mH   := (readU64LE traceWords (base + 3)).toBitVec
  (pOut, mOut, pH, mH)

/-- Tail-recursive $O(i + j)$ Myers bit-vector traceback for `NW`, `SHW`, and `HW`!
    When `isHW = true` (`HW` mode), stops immediately at `i = 0` returning `tStart = j`;
    when `isHW = false` (`NW` / `SHW`), consumes remaining `j` target bases as `.del` to `(0, 0)`. -/
def myersBitTracebackLoop (q t : @& ByteArray) (traceWords : @& ByteArray)
    (nBlk : Nat) (isHW : Bool)
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size)
    (acc : Trace) : Nat × Trace :=
  match i with
  | 0 =>
    if isHW then
      (j, acc)
    else
      match j with
      | 0 => (0, acc)
      | j' + 1 => myersBitTracebackLoop q t traceWords nBlk isHW 0 hi j' (by omega) (.del :: acc)
  | i' + 1 =>
    match j with
    | 0 =>
      myersBitTracebackLoop q t traceWords nBlk isHW i' (by omega) 0 hj (.ins :: acc)
    | j' + 1 =>
      let qByte := q[i']'(by omega)
      let tByte := t[j']'(by omega)
      let sub : Int := if qByte == tByte then 0 else 1
      let b := i' / 64
      let k := i' % 64
      let (pCur, _mCur, pH, mH) := readTraceBlock traceWords nBlk j' b
      let dh : Int := deltaOfBits (pH.getLsbD k) (mH.getLsbD k)
      let dvPrev : Int :=
        if j' == 0 then 1
        else
          let (pPrev, mPrev, _, _) := readTraceBlock traceWords nBlk (j' - 1) b
          deltaOfBits (pPrev.getLsbD k) (mPrev.getLsbD k)
      if dh + dvPrev == sub then
        let op := if qByte == tByte then EditOp.eq else EditOp.diff
        myersBitTracebackLoop q t traceWords nBlk isHW i' (by omega) j' (by omega) (op :: acc)
      else if pCur.getLsbD k then
        myersBitTracebackLoop q t traceWords nBlk isHW i' (by omega) (j' + 1) hj (.ins :: acc)
      else
        myersBitTracebackLoop q t traceWords nBlk isHW (i' + 1) hi j' (by omega) (.del :: acc)
termination_by i + j

/-! ### Formal Verification of `myersTraceWords` & `myersBitTracebackLoop` -/

private theorem byteArray_getElem_push_eq (bs : ByteArray) (x : UInt8) :
    (bs.push x)[bs.size]'(by rw [ByteArray.size_push]; omega) = x := by
  change (bs.data.push x)[bs.data.size]'(by simp) = x
  exact Array.getElem_push_eq ..

private theorem byteArray_getElem_push_lt (bs : ByteArray) (x : UInt8) (k : Nat) (hk : k < bs.size) :
    (bs.push x)[k]'(by rw [ByteArray.size_push]; omega) = bs[k]'hk := by
  change (bs.data.push x)[k]'(by rw [Array.size_push, ByteArray.size_data]; omega) =
    bs.data[k]'(by rw [ByteArray.size_data]; exact hk)
  exact Array.getElem_push_lt ..

private structure IsBytePrefix (a b : ByteArray) : Prop where
  hle  : a.size ≤ b.size
  hget : ∀ idx (h : idx < a.size), b[idx]'(Nat.lt_of_lt_of_le h hle) = a[idx]'h

private theorem isBytePrefix_refl (a : ByteArray) : IsBytePrefix a a :=
  ⟨Nat.le_refl _, fun _ _ => rfl⟩

private theorem isBytePrefix_trans {a b c : ByteArray}
    (hab : IsBytePrefix a b) (hbc : IsBytePrefix b c) : IsBytePrefix a c := by
  refine ⟨Nat.le_trans hab.hle hbc.hle, fun idx h => ?_⟩
  have hb := hab.hget idx h
  have hc := hbc.hget idx (Nat.lt_of_lt_of_le h hab.hle)
  exact hc.trans hb

private theorem isBytePrefix_push (bs : ByteArray) (x : UInt8) :
    IsBytePrefix bs (bs.push x) :=
  ⟨by rw [ByteArray.size_push]; omega, fun idx h => byteArray_getElem_push_lt bs x idx h⟩

private theorem pushU32LE_size (bs : ByteArray) (v : UInt32) :
    (pushU32LE bs v).size = bs.size + 4 := by
  simp [pushU32LE, ByteArray.size_push]

private theorem pushU64LE_size (bs : ByteArray) (v : UInt64) :
    (pushU64LE bs v).size = bs.size + 8 := by
  simp [pushU64LE, pushU32LE_size]

private theorem isBytePrefix_pushU32LE (bs : ByteArray) (v : UInt32) :
    IsBytePrefix bs (pushU32LE bs v) := by
  unfold pushU32LE
  exact isBytePrefix_trans (isBytePrefix_push _ _)
    (isBytePrefix_trans (isBytePrefix_push _ _)
      (isBytePrefix_trans (isBytePrefix_push _ _) (isBytePrefix_push _ _)))

private theorem isBytePrefix_pushU64LE (bs : ByteArray) (v : UInt64) :
    IsBytePrefix bs (pushU64LE bs v) := by
  unfold pushU64LE
  exact isBytePrefix_trans (isBytePrefix_pushU32LE _ _) (isBytePrefix_pushU32LE _ _)

private theorem readU64LE_of_push_prefix (bs finalBs : ByteArray) (v : UInt64) (idx : Nat)
    (hsz : bs.size = 8 * idx)
    (hpref : IsBytePrefix (pushU64LE bs v) finalBs) :
    readU64LE finalBs idx = v := by
  have hpSz := pushU64LE_size bs v
  have hfLe := hpref.hle
  have hlt7 : 8 * idx + 7 < finalBs.size := by omega
  unfold readU64LE
  simp only [hlt7, ↓reduceDIte]
  let lo : UInt32 := (v &&& 0xFFFFFFFF).toUInt32
  let hi : UInt32 := (v >>> 32).toUInt32
  let x0 : UInt8 := (lo &&& 0xFF).toUInt8
  let x1 : UInt8 := ((lo >>> 8) &&& 0xFF).toUInt8
  let x2 : UInt8 := ((lo >>> 16) &&& 0xFF).toUInt8
  let x3 : UInt8 := ((lo >>> 24) &&& 0xFF).toUInt8
  let x4 : UInt8 := (hi &&& 0xFF).toUInt8
  let x5 : UInt8 := ((hi >>> 8) &&& 0xFF).toUInt8
  let x6 : UInt8 := ((hi >>> 16) &&& 0xFF).toUInt8
  let x7 : UInt8 := ((hi >>> 24) &&& 0xFF).toUInt8
  let s1 := bs.push x0
  let s2 := s1.push x1
  let s3 := s2.push x2
  let s4 := s3.push x3
  let s5 := s4.push x4
  let s6 := s5.push x5
  let s7 := s6.push x6
  let s8 := s7.push x7
  have hs8 : pushU64LE bs v = s8 := rfl
  have hp1 := isBytePrefix_push bs x0
  have hp2 := isBytePrefix_push s1 x1
  have hp3 := isBytePrefix_push s2 x2
  have hp4 := isBytePrefix_push s3 x3
  have hp5 := isBytePrefix_push s4 x4
  have hp6 := isBytePrefix_push s5 x5
  have hp7 := isBytePrefix_push s6 x6
  have hp8 := isBytePrefix_push s7 x7
  have hpref8 : IsBytePrefix s8 finalBs := by rwa [← hs8]
  have hpref7 := isBytePrefix_trans hp8 hpref8
  have hpref6 := isBytePrefix_trans hp7 hpref7
  have hpref5 := isBytePrefix_trans hp6 hpref6
  have hpref4 := isBytePrefix_trans hp5 hpref5
  have hpref3 := isBytePrefix_trans hp4 hpref4
  have hpref2 := isBytePrefix_trans hp3 hpref3
  have hpref1 := isBytePrefix_trans hp2 hpref2
  have sz1 : s1.size = 8 * idx + 1 := by simp [s1, ByteArray.size_push, hsz]
  have sz2 : s2.size = 8 * idx + 2 := by simp [s2, ByteArray.size_push, sz1]
  have sz3 : s3.size = 8 * idx + 3 := by simp [s3, ByteArray.size_push, sz2]
  have sz4 : s4.size = 8 * idx + 4 := by simp [s4, ByteArray.size_push, sz3]
  have sz5 : s5.size = 8 * idx + 5 := by simp [s5, ByteArray.size_push, sz4]
  have sz6 : s6.size = 8 * idx + 6 := by simp [s6, ByteArray.size_push, sz5]
  have sz7 : s7.size = 8 * idx + 7 := by simp [s7, ByteArray.size_push, sz6]
  have sz8 : s8.size = 8 * idx + 8 := by simp [s8, ByteArray.size_push, sz7]
  have g0 : finalBs[8 * idx]'(by omega) = x0 := by
    rw [hpref1.hget (8 * idx) (by omega)]
    simpa [s1, hsz] using byteArray_getElem_push_eq bs x0
  have g1 : finalBs[8 * idx + 1]'(by omega) = x1 := by
    rw [hpref2.hget (8 * idx + 1) (by omega)]
    simpa [s2, sz1] using byteArray_getElem_push_eq s1 x1
  have g2 : finalBs[8 * idx + 2]'(by omega) = x2 := by
    rw [hpref3.hget (8 * idx + 2) (by omega)]
    simpa [s3, sz2] using byteArray_getElem_push_eq s2 x2
  have g3 : finalBs[8 * idx + 3]'(by omega) = x3 := by
    rw [hpref4.hget (8 * idx + 3) (by omega)]
    simpa [s4, sz3] using byteArray_getElem_push_eq s3 x3
  have g4 : finalBs[8 * idx + 4]'(by omega) = x4 := by
    rw [hpref5.hget (8 * idx + 4) (by omega)]
    simpa [s5, sz4] using byteArray_getElem_push_eq s4 x4
  have g5 : finalBs[8 * idx + 5]'(by omega) = x5 := by
    rw [hpref6.hget (8 * idx + 5) (by omega)]
    simpa [s6, sz5] using byteArray_getElem_push_eq s5 x5
  have g6 : finalBs[8 * idx + 6]'(by omega) = x6 := by
    rw [hpref7.hget (8 * idx + 6) (by omega)]
    simpa [s7, sz6] using byteArray_getElem_push_eq s6 x6
  have g7 : finalBs[8 * idx + 7]'hlt7 = x7 := by
    rw [hpref8.hget (8 * idx + 7) (by omega)]
    simpa [s8, sz7] using byteArray_getElem_push_eq s7 x7
  rw [g0, g1, g2, g3, g4, g5, g6, g7]
  exact u64_le_bytes_roundtrip v

private theorem sliceByteArrayLoop_spec (b : ByteArray) (start i stop : Nat)
    (hstart : start ≤ i) (hi_le : i ≤ stop) (hstop : stop ≤ b.size) (out : ByteArray)
    (houtSz : out.size = i - start)
    (houtGet : ∀ k (_hk : k < i - start),
      out[k]'(by omega) = b[start + k]'(by omega)) :
    let res := sliceByteArrayLoop b i stop out
    ∃ (hSz : res.size = stop - start),
      ∀ k (_hk : k < stop - start),
        res[k]'(by omega) = b[start + k]'(by omega) := by
  induction hrem : stop - i generalizing i out with
  | zero =>
    have hieq : i = stop := by omega
    subst hieq
    dsimp only
    unfold sliceByteArrayLoop
    have hnlt : ¬(i < i) := by omega
    simp only [hnlt, ↓reduceDIte]
    exact ⟨houtSz, houtGet⟩
  | succ rem ih =>
    have hi_lt : i < stop := by omega
    have hb_lt : i < b.size := by omega
    dsimp only
    unfold sliceByteArrayLoop
    simp only [hi_lt, hb_lt, ↓reduceDIte]
    let out' := out.push (b[i]'hb_lt)
    have hout'Sz : out'.size = (i + 1) - start := by
      simp [out', ByteArray.size_push, houtSz]; omega
    have hout'Get : ∀ k (_hk : k < (i + 1) - start),
        out'[k]'(by omega) = b[start + k]'(by omega) := by
      intro k hk
      by_cases hkl : k < i - start
      · have hg := byteArray_getElem_push_lt out (b[i]'hb_lt) k (by omega)
        exact hg.trans (houtGet k hkl)
      · have hkeq : k = out.size := by omega
        subst hkeq
        have hg := byteArray_getElem_push_eq out (b[i]'hb_lt)
        have hidx : start + out.size = i := by omega
        simpa [hidx] using hg
    exact ih (i + 1) (by omega) (by omega) out' hout'Sz hout'Get (by omega)

theorem bytesToList_sliceByteArray (b : ByteArray) (start stop : Nat)
    (h1 : start ≤ stop) (h2 : stop ≤ b.size) :
    bytesToList (sliceByteArray b start stop) =
      ((bytesToList b).take stop).drop start := by
  unfold sliceByteArray
  have hmin : min stop b.size = stop := Nat.min_eq_left h2
  simp only [h1, ↓reduceIte, hmin]
  have hempSz : (ByteArray.emptyWithCapacity (stop - start)).size = start - start := by
    rw [Nat.sub_self]; rfl
  rcases sliceByteArrayLoop_spec b start start stop (Nat.le_refl _) h1 h2
    (ByteArray.emptyWithCapacity (stop - start)) hempSz (fun _ hk => by omega) with ⟨hSz, hGet⟩
  apply List.ext_getElem
  · rw [bytesToList_length, hSz, List.length_drop, List.length_take, bytesToList_length,
        Nat.min_eq_left h2]
  · intro k hk1 hk2
    rw [bytesToList_length, hSz] at hk1
    rw [getElem_bytesToList _ k (by omega), hGet k hk1]
    rw [List.getElem_drop, List.getElem_take, getElem_bytesToList]

/-- Column `j` of `refHWColAt` (if `isHW`) or `refNWColAt` (if `!isHW`). -/
private def myersColAt (q t : ByteArray) (isHW : Bool) (j : Nat) : List Nat :=
  if isHW then refHWColAt (bytesToList q) (bytesToList t) j
  else refNWColAt (bytesToList q) (bytesToList t) j

private theorem myersColAt_length (q t : ByteArray) (isHW : Bool) (j : Nat) :
    (myersColAt q t isHW j).length = q.size + 1 := by
  unfold myersColAt
  cases isHW
  · have h := (refNWColAt_optimal (bytesToList q) (bytesToList t) j).hlen
    simpa [bytesToList_length] using h
  · have h := (refHWColAt_optimal (bytesToList q) (bytesToList t) j).hlen
    simpa [bytesToList_length] using h

private theorem myersColAt_zero (q t : ByteArray) (isHW : Bool) :
    myersColAt q t isHW 0 = initCol q.size := by
  unfold myersColAt
  cases isHW <;> simp [refNWColAt, refHWColAt, bytesToList_length]

private theorem myersColAt_succ (q t : ByteArray) (isHW : Bool) (j : Nat) (hj : j < t.size) :
    myersColAt q t isHW (j + 1) =
      stepCol (bytesToList q) (t[j]'hj)
        (if !isHW then (myersColAt q t isHW j).headD 0 + 1 else 0)
        (myersColAt q t isHW j) := by
  have htl : j < (bytesToList t).length := by rw [bytesToList_length]; exact hj
  unfold myersColAt
  cases isHW
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
    rw [← getElem_bytesToList t j hj, refNWColAt_succ _ _ j htl]
  · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
    rw [← getElem_bytesToList t j hj, refHWColAt_succ _ _ j htl]

private theorem nwCol_zero_eq (qs ts : List UInt8) (j : Nat) (hj : j ≤ ts.length) :
    (refNWColAt qs ts j)[0]'(by rw [(refNWColAt_optimal qs ts j).hlen]; omega) = j := by
  have hopt0 := (refNWColAt_optimal qs ts j).hopt 0 (Nat.zero_le _)
  simp only [List.take_zero] at hopt0
  have hemp := IsOptimalEditDistance.empty_left (ts.take j)
  rw [List.length_take, Nat.min_eq_left hj] at hemp
  exact IsOptimalEditDistance.unique hopt0 hemp

/-- Invariant asserting that `traceWords` encodes exact vertical & horizontal delta bits
    for columns `0 .. effLen - 1` of `myersColAt q t isHW`. -/
private def TraceWordsMatchesCols (q t traceWords : ByteArray) (effLen : Nat) (isHW : Bool) : Prop :=
  ∀ j' (_hj : j' < effLen) (_hjt : j' < t.size) b (_hb : b < myersNumBlocks q.size),
    let (pOut, mOut, pH, mH) := readTraceBlock traceWords (myersNumBlocks q.size) j' b
    pOut &&& mOut = 0#64 ∧
    pH &&& mH = 0#64 ∧
    ∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
      let i' := 64 * b + k
      (((myersColAt q t isHW (j' + 1))[i' + 1]'(by rw [myersColAt_length]; omega) : Int) -
       ((myersColAt q t isHW j')[i' + 1]'(by rw [myersColAt_length]; omega) : Int)) =
        deltaOfBits (pH.getLsbD k) (mH.getLsbD k) ∧
      (((myersColAt q t isHW (j' + 1))[i' + 1]'(by rw [myersColAt_length]; omega) : Int) -
       ((myersColAt q t isHW (j' + 1))[i']'(by rw [myersColAt_length]; omega) : Int)) =
        deltaOfBits (pOut.getLsbD k) (mOut.getLsbD k)

private theorem stepMyersTraceBlocksLoop_spec (q : ByteArray) (hqPos : 0 < q.size)
    (tByte : UInt8) (cur0 : Nat) (prevCol : List Nat) (hprevLen : prevCol.length = q.size + 1)
    (jCol : Nat)
    (st : MyersColState) (hst : MyersMatchesCol q prevCol st)
    (hin0Pos : Bool)
    (hCur0 : cur0 = if hin0Pos then prevCol.headD 0 + 1 else 0)
    (hHW0 : hin0Pos = false → prevCol[0]'(by omega) = 0)
    (out0 : ByteArray) (hout0Sz : out0.size = 32 * (jCol * myersNumBlocks q.size)) :
    let nBlk := myersNumBlocks q.size
    let hinP0 : BitVec 64 := if hin0Pos then 1#64 else 0#64
    let (vpF, vnF, outF) := stepMyersTraceBlocksLoop q tByte nBlk 0 hinP0 0#64 st.vp st.vn out0
    let curCol := stepCol (bytesToList q) tByte cur0 prevCol
    IsBytePrefix out0 outF ∧
    outF.size = 32 * ((jCol + 1) * nBlk) ∧
    (∃ scF, MyersMatchesCol q curCol { vp := vpF, vn := vnF, score := scF }) ∧
    (∀ finalBs, IsBytePrefix outF finalBs →
      ∀ b (_hb : b < nBlk),
        let (pOut, mOut, pH, mH) := readTraceBlock finalBs nBlk jCol b
        pOut &&& mOut = 0#64 ∧
        pH &&& mH = 0#64 ∧
        ∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
          (((curCol[64 * b + k + 1]'(by
            rw [stepCol_length _ _ _ _ (by rw [bytesToList_length]; exact hprevLen), bytesToList_length]; omega)) : Int) -
           (prevCol[64 * b + k + 1]'(by omega) : Int)) =
            deltaOfBits (pH.getLsbD k) (mH.getLsbD k) ∧
          (((curCol[64 * b + k + 1]'(by
            rw [stepCol_length _ _ _ _ (by rw [bytesToList_length]; exact hprevLen), bytesToList_length]; omega)) : Int) -
           (curCol[64 * b + k]'(by
            rw [stepCol_length _ _ _ _ (by rw [bytesToList_length]; exact hprevLen), bytesToList_length]; omega) : Int)) =
            deltaOfBits (pOut.getLsbD k) (mOut.getLsbD k)) := by
  let nBlk := myersNumBlocks q.size
  have hnBlk_pos : 0 < nBlk := by dsimp only [nBlk, myersNumBlocks]; omega
  let curCol := stepCol (bytesToList q) tByte cur0 prevCol
  have hprevL_q : prevCol.length = (bytesToList q).length + 1 := by
    rw [bytesToList_length]; exact hprevLen
  have hcurLen : curCol.length = q.size + 1 := by
    dsimp only [curCol]; rw [stepCol_length _ _ _ _ hprevL_q, bytesToList_length]
  have hloop : ∀ (rem b : Nat) (hb_lt : b < nBlk) (_hrem : nBlk - b = rem + 1)
      (hinP hinN : BitVec 64) (vp vn : Array (BitVec 64)) (out : ByteArray)
      (hvpSz : vp.size = nBlk) (hvnSz : vn.size = nBlk)
      (houtSz : out.size = 32 * (jCol * nBlk + b))
      (hHinP : hinP &&& ~~~1#64 = 0#64)
      (hHinN : hinN &&& ~~~1#64 = 0#64)
      (hHinDisj : hinP &&& hinN = 0#64)
      (hCarry : ((curCol[64 * b]'(by dsimp only [nBlk, myersNumBlocks] at hb_lt; omega) : Int) -
                 (prevCol[64 * b]'(by dsimp only [nBlk, myersNumBlocks] at hb_lt; omega) : Int)) =
                deltaOfBits (hinP.getLsbD 0) (hinN.getLsbD 0))
      (hPrefDisj : ∀ r (_hr : r < b), (vp[r]'(by omega)) &&& (vn[r]'(by omega)) = 0#64)
      (hSuffSame : ∀ r (_hr1 : b ≤ r) (hr2 : r < nBlk),
        vp[r]'(by omega) = st.vp[r]'(by have := hst.hvpSz; omega) ∧
        vn[r]'(by omega) = st.vn[r]'(by have := hst.hvnSz; omega))
      (hPrefDelta : ∀ i (_hi : i < 64 * b) (hiq : i < q.size),
        ((curCol[i + 1]'(by omega) : Int) - (curCol[i]'(by omega) : Int)) =
          deltaOfBits ((vp[i / 64]'(by rw [hvpSz]; exact div64_lt_myersNumBlocks i q.size hiq)).getLsbD (i % 64))
                      ((vn[i / 64]'(by rw [hvnSz]; exact div64_lt_myersNumBlocks i q.size hiq)).getLsbD (i % 64)))
      (hPrefBlocks : ∀ finalBs, IsBytePrefix out finalBs →
        ∀ r (_hr : r < b),
          let (pOut, mOut, pH, mH) := readTraceBlock finalBs nBlk jCol r
          pOut &&& mOut = 0#64 ∧ pH &&& mH = 0#64 ∧
          ∀ k (_hk : k < 64) (hidx : 64 * r + k < q.size),
            ((curCol[64 * r + k + 1]'(by omega) : Int) - (prevCol[64 * r + k + 1]'(by omega) : Int)) =
              deltaOfBits (pH.getLsbD k) (mH.getLsbD k) ∧
            ((curCol[64 * r + k + 1]'(by omega) : Int) - (curCol[64 * r + k]'(by omega) : Int)) =
              deltaOfBits (pOut.getLsbD k) (mOut.getLsbD k)),
      ∃ vpF vnF outF,
        stepMyersTraceBlocksLoop q tByte nBlk b hinP hinN vp vn out = (vpF, vnF, outF) ∧
        IsBytePrefix out outF ∧
        outF.size = 32 * ((jCol + 1) * nBlk) ∧
        ∃ (hvpFSz : vpF.size = nBlk) (hvnFSz : vnF.size = nBlk),
          (∀ r (_hr : r < nBlk), (vpF[r]'(by omega)) &&& (vnF[r]'(by omega)) = 0#64) ∧
          (∀ i (hi : i < q.size),
            ((curCol[i + 1]'(by omega) : Int) - (curCol[i]'(by omega) : Int)) =
              deltaOfBits ((vpF[i / 64]'(by rw [hvpFSz]; exact div64_lt_myersNumBlocks i q.size hi)).getLsbD (i % 64))
                          ((vnF[i / 64]'(by rw [hvnFSz]; exact div64_lt_myersNumBlocks i q.size hi)).getLsbD (i % 64))) ∧
          (∀ finalBs, IsBytePrefix outF finalBs →
            ∀ r (_hr : r < nBlk),
              let (pOut, mOut, pH, mH) := readTraceBlock finalBs nBlk jCol r
              pOut &&& mOut = 0#64 ∧ pH &&& mH = 0#64 ∧
              ∀ k (_hk : k < 64) (hidx : 64 * r + k < q.size),
                ((curCol[64 * r + k + 1]'(by omega) : Int) - (prevCol[64 * r + k + 1]'(by omega) : Int)) =
                  deltaOfBits (pH.getLsbD k) (mH.getLsbD k) ∧
                ((curCol[64 * r + k + 1]'(by omega) : Int) - (curCol[64 * r + k]'(by omega) : Int)) =
                  deltaOfBits (pOut.getLsbD k) (mOut.getLsbD k)) := by
    intro rem
    induction rem with
    | zero =>
      intro b hb_lt hrem hinP hinN vp vn out hvpSz hvnSz houtSz hHinP hHinN hHinDisj hCarry
        hPrefDisj hSuffSame hPrefDelta hPrefBlocks
      have hbeq : b = nBlk - 1 := by omega
      have hbnlt1 : ¬(b + 1 < nBlk) := by omega
      unfold stepMyersTraceBlocksLoop
      have hb_v : b < vp.size := by omega
      have hb_n : b < vn.size := by omega
      simp only [hb_lt, hb_v, hb_n, ↓reduceDIte]
      rcases hSuffSame b (Nat.le_refl b) hb_lt with ⟨hvp_b, hvn_b⟩
      have hPM : (vp[b]'hb_v) &&& (vn[b]'hb_n) = 0#64 := by
        rw [hvp_b, hvn_b]; exact hst.hdisj b hb_lt
      have hPrevV_b : ∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
          ((prevCol[64 * b + k + 1]'(by omega) : Int) - (prevCol[64 * b + k]'(by omega) : Int)) =
            deltaOfBits ((vp[b]'hb_v).getLsbD k) ((vn[b]'hb_n).getLsbD k) := by
        intro k _ hidx
        have hdiv : (64 * b + k) / 64 = b := by omega
        have hmod : (64 * b + k) % 64 = k := by omega
        simpa [hdiv, hmod, hvp_b, hvn_b] using hst.hdelta (64 * b + k) hidx
      have hBlk := myersStep64_matches_block q tByte prevCol hprevLen cur0 b
        (vp[b]'hb_v) (vn[b]'hb_n) hinP hinN hPM hHinP hHinN hHinDisj (fun _ => hCarry) hPrevV_b
      dsimp only at hBlk
      rcases hStep : myersStep64 (vp[b]'hb_v) (vn[b]'hb_n) (buildPeqWord q b tByte) hinP hinN with
        ⟨Pout, Mout, Ph, Mh⟩
      rw [hStep] at hBlk
      dsimp only at hBlk ⊢
      rcases hBlk with ⟨hDisjOut, hDisjH, hLanes⟩
      unfold stepMyersTraceBlocksLoop
      simp only [hbnlt1, ↓reduceDIte]
      let vp' := vp.setIfInBounds b Pout
      let vn' := vn.setIfInBounds b Mout
      let out1 := pushU64LE out (UInt64.ofBitVec Pout)
      let out2 := pushU64LE out1 (UInt64.ofBitVec Mout)
      let out3 := pushU64LE out2 (UInt64.ofBitVec Ph)
      let out4 := pushU64LE out3 (UInt64.ofBitVec Mh)
      have hp1 := isBytePrefix_pushU64LE out (UInt64.ofBitVec Pout)
      have hp2 := isBytePrefix_pushU64LE out1 (UInt64.ofBitVec Mout)
      have hp3 := isBytePrefix_pushU64LE out2 (UInt64.ofBitVec Ph)
      have hp4 := isBytePrefix_pushU64LE out3 (UInt64.ofBitVec Mh)
      have hpOut4 : IsBytePrefix out out4 :=
        isBytePrefix_trans hp1 (isBytePrefix_trans hp2 (isBytePrefix_trans hp3 hp4))
      have hout4Sz : out4.size = 32 * ((jCol + 1) * nBlk) := by
        have s1 := pushU64LE_size out (UInt64.ofBitVec Pout)
        have s2 := pushU64LE_size out1 (UInt64.ofBitVec Mout)
        have s3 := pushU64LE_size out2 (UInt64.ofBitVec Ph)
        have s4 := pushU64LE_size out3 (UInt64.ofBitVec Mh)
        have hmul : jCol * nBlk + b + 1 = (jCol + 1) * nBlk := by
          rw [Nat.add_one_mul]; omega
        dsimp only [out1, out2, out3, out4] at *
        omega
      have hvp'Sz : vp'.size = nBlk := by simp [vp', hvpSz]
      have hvn'Sz : vn'.size = nBlk := by simp [vn', hvnSz]
      refine ⟨vp', vn', out4, rfl, hpOut4, hout4Sz, hvp'Sz, hvn'Sz, ?_, ?_, ?_⟩
      · intro r _hr
        by_cases hrb : r = b
        · subst hrb
          rw [Array.getElem_setIfInBounds_self .., Array.getElem_setIfInBounds_self ..]
          exact hDisjOut
        · rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hrb),
              Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hrb)]
          exact hPrefDisj r (by omega)
      · intro i hi
        by_cases hib : i < 64 * b
        · have hne_b : b ≠ i / 64 := by omega
          have hdiv_lt : i / 64 < vp.size := by rw [hvpSz]; exact div64_lt_myersNumBlocks i q.size hi
          have hdiv_lt_n : i / 64 < vn.size := by rw [hvnSz]; exact div64_lt_myersNumBlocks i q.size hi
          have hg1 : vp'[i / 64]'(by rw [hvp'Sz]; exact div64_lt_myersNumBlocks i q.size hi) = vp[i / 64]'hdiv_lt :=
            Array.getElem_setIfInBounds_ne hdiv_lt hne_b
          have hg2 : vn'[i / 64]'(by rw [hvn'Sz]; exact div64_lt_myersNumBlocks i q.size hi) = vn[i / 64]'hdiv_lt_n :=
            Array.getElem_setIfInBounds_ne hdiv_lt_n hne_b
          rw [hg1, hg2]; exact hPrefDelta i hib hi
        · have hdiv_eq : i / 64 = b := by dsimp only [nBlk, myersNumBlocks] at hb_lt hbeq; omega
          have hk_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
          have hid : 64 * b + (i % 64) = i := by have := Nat.div_add_mod i 64; omega
          have hl := (hLanes (i % 64) hk_lt (by omega)).2
          have hg1 : vp'[i / 64]'(by omega) = Pout := by
            simp only [vp', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          have hg2 : vn'[i / 64]'(by omega) = Mout := by
            simp only [vn', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
          rw [hg1, hg2]; simpa [hid] using hl
      · intro finalBs hprefF r hr
        by_cases hrb : r = b
        · subst hrb
          let base := 4 * (jCol * nBlk + r)
          have hr0 : readU64LE finalBs (base + 0) = UInt64.ofBitVec Pout :=
            readU64LE_of_push_prefix out finalBs _ (base + 0)
              (by dsimp only [base]; omega)
              (isBytePrefix_trans (isBytePrefix_trans hp2 (isBytePrefix_trans hp3 hp4)) hprefF)
          have hr1 : readU64LE finalBs (base + 1) = UInt64.ofBitVec Mout :=
            readU64LE_of_push_prefix out1 finalBs _ (base + 1)
              (by have := pushU64LE_size out (UInt64.ofBitVec Pout); dsimp only [out1, base] at *; omega)
              (isBytePrefix_trans (isBytePrefix_trans hp3 hp4) hprefF)
          have hr2 : readU64LE finalBs (base + 2) = UInt64.ofBitVec Ph :=
            readU64LE_of_push_prefix out2 finalBs _ (base + 2)
              (by
                have s1 := pushU64LE_size out (UInt64.ofBitVec Pout)
                have s2 := pushU64LE_size out1 (UInt64.ofBitVec Mout)
                dsimp only [out1, out2, base] at *; omega)
              (isBytePrefix_trans hp4 hprefF)
          have hr3 : readU64LE finalBs (base + 3) = UInt64.ofBitVec Mh :=
            readU64LE_of_push_prefix out3 finalBs _ (base + 3)
              (by
                have s1 := pushU64LE_size out (UInt64.ofBitVec Pout)
                have s2 := pushU64LE_size out1 (UInt64.ofBitVec Mout)
                have s3 := pushU64LE_size out2 (UInt64.ofBitVec Ph)
                dsimp only [out1, out2, out3, base] at *; omega)
              hprefF
          unfold readTraceBlock
          dsimp only
          change _ = _ at hr0 hr1 hr2 hr3
          rw [hr0, hr1, hr2, hr3]
          exact ⟨hDisjOut, hDisjH, hLanes⟩
        · exact hPrefBlocks finalBs (isBytePrefix_trans hpOut4 hprefF) r (by omega)
    | succ rem' ih =>
      intro b hb_lt hrem hinP hinN vp vn out hvpSz hvnSz houtSz hHinP hHinN hHinDisj hCarry
        hPrefDisj hSuffSame hPrefDelta hPrefBlocks
      have hblt1 : b + 1 < nBlk := by omega
      unfold stepMyersTraceBlocksLoop
      have hb_v : b < vp.size := by omega
      have hb_n : b < vn.size := by omega
      simp only [hb_lt, hb_v, hb_n, ↓reduceDIte]
      rcases hSuffSame b (Nat.le_refl b) hb_lt with ⟨hvp_b, hvn_b⟩
      have hPM : (vp[b]'hb_v) &&& (vn[b]'hb_n) = 0#64 := by
        rw [hvp_b, hvn_b]; exact hst.hdisj b hb_lt
      have hPrevV_b : ∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
          ((prevCol[64 * b + k + 1]'(by omega) : Int) - (prevCol[64 * b + k]'(by omega) : Int)) =
            deltaOfBits ((vp[b]'hb_v).getLsbD k) ((vn[b]'hb_n).getLsbD k) := by
        intro k _ hidx
        have hdiv : (64 * b + k) / 64 = b := by omega
        have hmod : (64 * b + k) % 64 = k := by omega
        simpa [hdiv, hmod, hvp_b, hvn_b] using hst.hdelta (64 * b + k) hidx
      have hBlk := myersStep64_matches_block q tByte prevCol hprevLen cur0 b
        (vp[b]'hb_v) (vn[b]'hb_n) hinP hinN hPM hHinP hHinN hHinDisj (fun _ => hCarry) hPrevV_b
      dsimp only at hBlk
      rcases hStep : myersStep64 (vp[b]'hb_v) (vn[b]'hb_n) (buildPeqWord q b tByte) hinP hinN with
        ⟨Pout, Mout, Ph, Mh⟩
      rw [hStep] at hBlk
      dsimp only at hBlk ⊢
      rcases hBlk with ⟨hDisjOut, hDisjH, hLanes⟩
      let vp' := vp.setIfInBounds b Pout
      let vn' := vn.setIfInBounds b Mout
      let out1 := pushU64LE out (UInt64.ofBitVec Pout)
      let out2 := pushU64LE out1 (UInt64.ofBitVec Mout)
      let out3 := pushU64LE out2 (UInt64.ofBitVec Ph)
      let out4 := pushU64LE out3 (UInt64.ofBitVec Mh)
      have hp1 := isBytePrefix_pushU64LE out (UInt64.ofBitVec Pout)
      have hp2 := isBytePrefix_pushU64LE out1 (UInt64.ofBitVec Mout)
      have hp3 := isBytePrefix_pushU64LE out2 (UInt64.ofBitVec Ph)
      have hp4 := isBytePrefix_pushU64LE out3 (UInt64.ofBitVec Mh)
      have hpOut4 : IsBytePrefix out out4 :=
        isBytePrefix_trans hp1 (isBytePrefix_trans hp2 (isBytePrefix_trans hp3 hp4))
      have hout4Sz : out4.size = 32 * (jCol * nBlk + (b + 1)) := by
        have s1 := pushU64LE_size out (UInt64.ofBitVec Pout)
        have s2 := pushU64LE_size out1 (UInt64.ofBitVec Mout)
        have s3 := pushU64LE_size out2 (UInt64.ofBitVec Ph)
        have s4 := pushU64LE_size out3 (UInt64.ofBitVec Mh)
        dsimp only [out1, out2, out3, out4] at *
        omega
      have hvp'Sz : vp'.size = nBlk := by simp [vp', hvpSz]
      have hvn'Sz : vn'.size = nBlk := by simp [vn', hvnSz]
      rcases shift63_hin_props Ph Mh hDisjH with
        ⟨hNHinP, hNHinN, hNHinDisj, hNHinP0, hNHinN0, _⟩
      have h63_lt_q : 64 * b + 63 < q.size := by dsimp only [nBlk, myersNumBlocks] at hblt1; omega
      have hNextCarry : ((curCol[64 * (b + 1)]'(by dsimp only [nBlk, myersNumBlocks] at hblt1; omega) : Int) -
          (prevCol[64 * (b + 1)]'(by dsimp only [nBlk, myersNumBlocks] at hblt1; omega) : Int)) =
          deltaOfBits (((Ph >>> 63) &&& 1#64).getLsbD 0) (((Mh >>> 63) &&& 1#64).getLsbD 0) := by
        rw [hNHinP0, hNHinN0]
        have hl63 := (hLanes 63 (by decide) h63_lt_q).1
        have h64 : 64 * b + 63 + 1 = 64 * (b + 1) := by omega
        simpa [h64] using hl63
      rcases ih (b + 1) hblt1 (by omega)
        ((Ph >>> 63) &&& 1#64) ((Mh >>> 63) &&& 1#64) vp' vn' out4 hvp'Sz hvn'Sz hout4Sz
        hNHinP hNHinN hNHinDisj hNextCarry
        (fun r hr => by
          by_cases hrb : r = b
          · subst hrb
            rw [Array.getElem_setIfInBounds_self .., Array.getElem_setIfInBounds_self ..]
            exact hDisjOut
          · rw [Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hrb),
                Array.getElem_setIfInBounds_ne (by omega) (Ne.symm hrb)]
            exact hPrefDisj r (by omega))
        (fun r hr1 hr2 => by
          have hne : b ≠ r := by omega
          rw [Array.getElem_setIfInBounds_ne (by omega) hne,
              Array.getElem_setIfInBounds_ne (by omega) hne]
          exact hSuffSame r (by omega) hr2)
        (fun i hi64 hiq => by
          by_cases hib : i < 64 * b
          · have hne : b ≠ i / 64 := by omega
            have hdiv_lt : i / 64 < vp.size := by rw [hvpSz]; exact div64_lt_myersNumBlocks i q.size hiq
            have hdiv_lt_n : i / 64 < vn.size := by rw [hvnSz]; exact div64_lt_myersNumBlocks i q.size hiq
            have hg1 : vp'[i / 64]'(by rw [hvp'Sz]; exact div64_lt_myersNumBlocks i q.size hiq) = vp[i / 64]'hdiv_lt :=
              Array.getElem_setIfInBounds_ne hdiv_lt hne
            have hg2 : vn'[i / 64]'(by rw [hvn'Sz]; exact div64_lt_myersNumBlocks i q.size hiq) = vn[i / 64]'hdiv_lt_n :=
              Array.getElem_setIfInBounds_ne hdiv_lt_n hne
            rw [hg1, hg2]; exact hPrefDelta i hib hiq
          · have hdiv_eq : i / 64 = b := by omega
            have hk_lt : i % 64 < 64 := Nat.mod_lt i (by decide)
            have hid : 64 * b + (i % 64) = i := by have := Nat.div_add_mod i 64; omega
            have hl := (hLanes (i % 64) hk_lt (by omega)).2
            have hg1 : vp'[i / 64]'(by omega) = Pout := by
              simp only [vp', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
            have hg2 : vn'[i / 64]'(by omega) = Mout := by
              simp only [vn', hdiv_eq]; exact Array.getElem_setIfInBounds_self ..
            rw [hg1, hg2]; simpa [hid] using hl)
        (fun finalBs hpref4 r hr => by
          by_cases hrb : r = b
          · subst hrb
            let base := 4 * (jCol * nBlk + r)
            have hr0 : readU64LE finalBs (base + 0) = UInt64.ofBitVec Pout :=
              readU64LE_of_push_prefix out finalBs _ (base + 0)
                (by dsimp only [base]; omega)
                (isBytePrefix_trans (isBytePrefix_trans hp2 (isBytePrefix_trans hp3 hp4)) hpref4)
            have hr1 : readU64LE finalBs (base + 1) = UInt64.ofBitVec Mout :=
              readU64LE_of_push_prefix out1 finalBs _ (base + 1)
                (by have := pushU64LE_size out (UInt64.ofBitVec Pout); dsimp only [out1, base] at *; omega)
                (isBytePrefix_trans (isBytePrefix_trans hp3 hp4) hpref4)
            have hr2 : readU64LE finalBs (base + 2) = UInt64.ofBitVec Ph :=
              readU64LE_of_push_prefix out2 finalBs _ (base + 2)
                (by
                  have s1 := pushU64LE_size out (UInt64.ofBitVec Pout)
                  have s2 := pushU64LE_size out1 (UInt64.ofBitVec Mout)
                  dsimp only [out1, out2, base] at *; omega)
                (isBytePrefix_trans hp4 hpref4)
            have hr3 : readU64LE finalBs (base + 3) = UInt64.ofBitVec Mh :=
              readU64LE_of_push_prefix out3 finalBs _ (base + 3)
                (by
                  have s1 := pushU64LE_size out (UInt64.ofBitVec Pout)
                  have s2 := pushU64LE_size out1 (UInt64.ofBitVec Mout)
                  have s3 := pushU64LE_size out2 (UInt64.ofBitVec Ph)
                  dsimp only [out1, out2, out3, base] at *; omega)
                hpref4
            unfold readTraceBlock
            dsimp only
            change _ = _ at hr0 hr1 hr2 hr3
            rw [hr0, hr1, hr2, hr3]
            exact ⟨hDisjOut, hDisjH, hLanes⟩
          · exact hPrefBlocks finalBs (isBytePrefix_trans hpOut4 hpref4) r (by omega))
        with ⟨vpF, vnF, outF, hEqF, hp4F, houtFSz, hvpFSz, hvnFSz, hDisjF, hDeltaF, hBlkF⟩
      exact ⟨vpF, vnF, outF, hEqF, isBytePrefix_trans hpOut4 hp4F, houtFSz,
             hvpFSz, hvnFSz, hDisjF, hDeltaF, hBlkF⟩
  have hHin0 := hin_word_props hin0Pos false (by simp)
  rcases hHin0 with ⟨hHP0, _, _, hHP0_bit, _⟩
  have hCarry0 : ((curCol[64 * 0]'(by omega) : Int) - (prevCol[64 * 0]'(by rw [hprevLen]; omega) : Int)) =
      deltaOfBits ((if hin0Pos then 1#64 else 0#64).getLsbD 0) ((0#64 : BitVec 64).getLsbD 0) := by
    rw [hHP0_bit, BitVec.getLsbD_zero]
    have hc0 : curCol[0]'(by omega) = cur0 :=
      stepCol_getElem_zero (bytesToList q) tByte cur0 prevCol hprevL_q
    simp only [Nat.mul_zero]
    rw [hc0]
    by_cases hpos : hin0Pos = true
    · have hhd : prevCol.headD 0 = prevCol[0]'(by rw [hprevLen]; omega) := by
        cases prevCol with
        | nil => simp at hprevL_q
        | cons _ _ => rfl
      have hc_val : cur0 = prevCol[0]'(by rw [hprevLen]; omega) + 1 :=
        hCur0.trans (by simp only [hpos, ↓reduceIte, hhd])
      have hd_eq : deltaOfBits hin0Pos false = 1 := by simp [hpos, deltaOfBits]
      rw [hd_eq]
      omega
    · have hf : hin0Pos = false := Bool.eq_false_iff.mpr hpos
      have hp0 : prevCol[0]'(by rw [hprevLen]; omega) = 0 := hHW0 hf
      have hc_val : cur0 = 0 := hCur0.trans (by simp [hf])
      have hd_eq : deltaOfBits hin0Pos false = 0 := by simp [hf, deltaOfBits]
      rw [hd_eq]
      omega
  have hHN0_zero : (0#64 : BitVec 64) &&& ~~~1#64 = 0#64 := by decide
  have hHDisj0_zero : (if hin0Pos then 1#64 else 0#64) &&& 0#64 = 0#64 := by simp
  rcases hloop (nBlk - 1) 0 hnBlk_pos (by omega)
    (if hin0Pos then 1#64 else 0#64) 0#64 st.vp st.vn out0 hst.hvpSz hst.hvnSz
    (by simpa [nBlk] using hout0Sz)
    hHP0 hHN0_zero hHDisj0_zero hCarry0
    (fun _ hr => by omega) (fun _ _ _ => ⟨rfl, rfl⟩) (fun _ hi _ => by omega)
    (fun _ _ _ hr => by omega)
    with ⟨vpF, vnF, outF, hEq, hpOut, houtFSz, hvpFSz, hvnFSz, hDisjF, hDeltaF, hBlkF⟩
  dsimp only
  dsimp only [nBlk] at hEq
  rw [hEq]
  exact ⟨hpOut, houtFSz,
    ⟨curCol[q.size]'(by omega), ⟨hcurLen, hvpFSz, hvnFSz, hDisjF, hDeltaF, rfl⟩⟩,
    hBlkF⟩

private theorem myersTraceWords_matches_cols (q t : ByteArray) (effLen : Nat) (mode : UInt8)
    (hqPos : 0 < q.size) (hEff : effLen ≤ t.size) (hEff32 : effLen < UInt32.size) :
    TraceWordsMatchesCols q t
      (Simd.myersTraceWords q t (UInt64.ofNat effLen) mode) effLen (mode == 2) := by
  unfold Simd.myersTraceWords myersTraceWordsCore
  have hu64 : (UInt64.ofNat effLen).toNat = effLen := by
    change (BitVec.ofNat 64 effLen).toNat = effLen
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by change effLen < 4294967296 at hEff32; omega)
  have hmin : min t.size (UInt64.ofNat effLen).toNat = effLen := by rw [hu64]; exact Nat.min_eq_right hEff
  have hnBlk_pos : 0 < myersNumBlocks q.size := by unfold myersNumBlocks; omega
  have hnBlk_nz : (myersNumBlocks q.size == 0) = false := beq_false_of_ne (by omega)
  by_cases hEff0 : effLen == 0
  · have hz : effLen = 0 := beq_iff_eq.mp hEff0
    subst hz
    intro j' hj; omega
  · have hEff_pos : 0 < effLen := by
      have hne : effLen ≠ 0 := fun hz => hEff0 (beq_iff_eq.mpr hz)
      omega
    dsimp only
    rw [hmin]
    simp only [hnBlk_nz, hEff0, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
    let isHW := mode == 2
    let hin0Pos := mode != 2
    have hnotHW : (!isHW) = hin0Pos := by
      dsimp only [isHW, hin0Pos]
      cases h : (mode == 2) <;> simp [bne, h]
    let nBlk := myersNumBlocks q.size
    have hcols : ∀ (j : Nat) (hj_le : j ≤ effLen)
        (st : MyersColState) (hst : MyersMatchesCol q (myersColAt q t isHW j) st)
        (out : ByteArray) (houtSz : out.size = 32 * (j * nBlk))
        (hPrevCols : ∀ finalBs, IsBytePrefix out finalBs →
          ∀ j' (_hj' : j' < j) (_hjt : j' < t.size) b (_hb : b < nBlk),
            let (pOut, mOut, pH, mH) := readTraceBlock finalBs nBlk j' b
            pOut &&& mOut = 0#64 ∧ pH &&& mH = 0#64 ∧
            ∀ k (_hk : k < 64) (hidx : 64 * b + k < q.size),
              let i' := 64 * b + k
              (((myersColAt q t isHW (j' + 1))[i' + 1]'(by rw [myersColAt_length]; omega) : Int) -
               ((myersColAt q t isHW j')[i' + 1]'(by rw [myersColAt_length]; omega) : Int)) =
                deltaOfBits (pH.getLsbD k) (mH.getLsbD k) ∧
              (((myersColAt q t isHW (j' + 1))[i' + 1]'(by rw [myersColAt_length]; omega) : Int) -
               ((myersColAt q t isHW (j' + 1))[i']'(by rw [myersColAt_length]; omega) : Int)) =
                deltaOfBits (pOut.getLsbD k) (mOut.getLsbD k)),
        let res := myersTraceColsLoop q t effLen hin0Pos nBlk j st.vp st.vn out
        IsBytePrefix out res ∧
        TraceWordsMatchesCols q t res effLen isHW := by
      intro j
      induction hrem : effLen - j generalizing j with
      | zero =>
        intro hj_le st _ out _ hPrevCols
        have hjeq : j = effLen := by omega
        subst hjeq
        unfold myersTraceColsLoop
        have hnlt : ¬(j < j) := by omega
        simp only [hnlt, ↓reduceDIte]
        exact ⟨isBytePrefix_refl out, hPrevCols out (isBytePrefix_refl out)⟩
      | succ rem ih =>
        intro hj_le st hst out houtSz hPrevCols
        have hj_lt : j < effLen := by omega
        have hjt : j < t.size := by omega
        unfold myersTraceColsLoop
        simp only [hj_lt, hjt, ↓reduceDIte]
        let cur0 := if hin0Pos then (myersColAt q t isHW j).headD 0 + 1 else 0
        have hHW0 : hin0Pos = false → (myersColAt q t isHW j)[0]'(by rw [myersColAt_length]; omega) = 0 := by
          intro hf
          have hisHW : isHW = true := by
            rw [← hnotHW] at hf
            cases his : isHW <;> simp [his] at hf ⊢
          unfold myersColAt
          simp only [hisHW, ↓reduceIte]
          exact hwCol_zero_is_zero (bytesToList q) (bytesToList t) j
        have hStep := stepMyersTraceBlocksLoop_spec q hqPos (t[j]'hjt) cur0
          (myersColAt q t isHW j) (myersColAt_length q t isHW j) j st hst hin0Pos rfl hHW0 out houtSz
        dsimp only at hStep
        rcases hTraceEq : stepMyersTraceBlocksLoop q (t[j]'hjt) nBlk 0
            (if hin0Pos then 1#64 else 0#64) 0#64 st.vp st.vn out with ⟨vp', vn', out'⟩
        dsimp only [nBlk] at hTraceEq
        rw [hTraceEq] at hStep
        rcases hStep with ⟨hpOut', hout'Sz, ⟨sc', hst'⟩, hBlkJ⟩
        have hColSucc : stepCol (bytesToList q) (t[j]'hjt) cur0 (myersColAt q t isHW j) =
            myersColAt q t isHW (j + 1) := by
          rw [myersColAt_succ q t isHW j hjt, hnotHW]
        rw [hColSucc] at hst'
        let st' : MyersColState := { vp := vp', vn := vn', score := sc' }
        have hNext := ih (j + 1) (by omega) (by omega) st' hst' out' hout'Sz
          (fun finalBs hpref' j' hj'1 hjt' b hb => by
            by_cases hje : j' = j
            · subst hje
              have hbJ := hBlkJ finalBs hpref' b hb
              simpa [hColSucc] using hbJ
            · exact hPrevCols finalBs (isBytePrefix_trans hpOut' hpref') j' (by omega) hjt' b hb)
        dsimp only [st'] at hNext
        exact ⟨isBytePrefix_trans hpOut' hNext.1, hNext.2⟩
    let st0 := initMyersColState q.size
    have hst0 : MyersMatchesCol q (myersColAt q t isHW 0) st0 := by
      rw [myersColAt_zero]; exact initMyersColState_matches q
    have hout0Sz : (ByteArray.emptyWithCapacity (32 * nBlk * effLen)).size = 32 * (0 * nBlk) := by
      change 0 = 32 * (0 * nBlk); simp
    exact (hcols 0 (Nat.zero_le _) st0 hst0 _ hout0Sz (fun _ _ _ hj' => by omega)).2

/-- **Core Bit-Parallel Myers Traceback Soundness & Cost-Exactness Theorem**:
    Reconstructs a valid alignment trace with `traceEditCost tr = (myersColAt q t isHW j)[i] + traceEditCost acc`
    in $O(i + j)$ bit operations for BOTH `NW`/`SHW` (`isHW = false`) and `HW` (`isHW = true`)! -/
theorem myersBitTracebackLoop_sound (q t traceWords : ByteArray)
    (effLen : Nat) (isHW : Bool)
    (hqPos : 0 < q.size) (hEff : effLen ≤ t.size)
    (hTW : TraceWordsMatchesCols q t traceWords effLen isHW)
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ effLen)
    (acc : Trace)
    (hAcc : ValidGlobalTrace ((bytesToList q).drop i) (((bytesToList t).take effLen).drop j) acc) :
    let (tStart, tr) :=
      myersBitTracebackLoop q t traceWords (myersNumBlocks q.size) isHW i hi j (Nat.le_trans hj hEff) acc
    tStart ≤ j ∧
    (isHW = false → tStart = 0) ∧
    ValidGlobalTrace (bytesToList q) (((bytesToList t).take effLen).drop tStart) tr ∧
    traceEditCost tr =
      (myersColAt q t isHW j)[i]'(by rw [myersColAt_length]; omega) + traceEditCost acc := by
  suffices hmain : ∀ (bnd : Nat) (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ effLen)
      (acc : Trace) (_hbnd : i + j ≤ bnd)
      (_hAcc : ValidGlobalTrace ((bytesToList q).drop i) (((bytesToList t).take effLen).drop j) acc),
      let (tStart, tr) :=
        myersBitTracebackLoop q t traceWords (myersNumBlocks q.size) isHW i hi j (Nat.le_trans hj hEff) acc
      tStart ≤ j ∧
      (isHW = false → tStart = 0) ∧
      ValidGlobalTrace (bytesToList q) (((bytesToList t).take effLen).drop tStart) tr ∧
      traceEditCost tr =
        (myersColAt q t isHW j)[i]'(by rw [myersColAt_length]; omega) + traceEditCost acc from
    hmain (i + j) i hi j hj acc (Nat.le_refl _) hAcc
  intro bnd
  induction bnd with
  | zero =>
    intro i hi j hj acc hbnd hAcc
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    unfold myersBitTracebackLoop
    simp only [List.drop_zero] at hAcc
    have hc0 : (myersColAt q t isHW 0)[0]'(by rw [myersColAt_length]; omega) = 0 := by
      simp [myersColAt_zero, initCol]
    cases isHW <;> simp [hAcc, hc0]
  | succ s ih =>
    intro i hi j hj acc hbnd hAcc
    cases i with
    | zero =>
      cases isHW
      · -- `i = 0, isHW = false`: `j = j' + 1` consumes `.del`
        cases j with
        | zero =>
          unfold myersBitTracebackLoop
          simp only [Bool.false_eq_true, ↓reduceIte]
          simp only [List.drop_zero] at hAcc
          have hc0 : (myersColAt q t false 0)[0]'(by rw [myersColAt_length]; omega) = 0 := by
            simp [myersColAt_zero, initCol]
          refine ⟨Nat.le_refl 0, fun _ => trivial, hAcc, ?_⟩
          rw [hc0, Nat.zero_add]
        | succ j' =>
          unfold myersBitTracebackLoop
          simp only [Bool.false_eq_true, ↓reduceIte]
          have htl_len : ((bytesToList t).take effLen).length = effLen := by
            rw [List.length_take, bytesToList_length, Nat.min_eq_left hEff]
          have hdrop_t : ((bytesToList t).take effLen).drop j' =
              ((bytesToList t).take effLen)[j']'(by omega) ::
                (((bytesToList t).take effLen).drop (j' + 1)) :=
            List.drop_eq_getElem_cons (by omega)
          have hAcc' : ValidGlobalTrace ((bytesToList q).drop 0)
              (((bytesToList t).take effLen).drop j') (.del :: acc) := by
            rw [hdrop_t]
            exact ValidGlobalTrace.del hAcc
          have hrec := ih 0 hi j' (by omega) (.del :: acc) (by omega) hAcc'
          dsimp only at hrec ⊢
          rcases hrec with ⟨hts_le, hts0, hV, hCost⟩
          refine ⟨by omega, fun _ => hts0 rfl, hV, ?_⟩
          rw [hCost]
          have hc_j : (myersColAt q t false j')[0]'(by rw [myersColAt_length]; omega) = j' := by
            unfold myersColAt; simp only [Bool.false_eq_true, ↓reduceIte]
            exact nwCol_zero_eq _ _ j' (by rw [bytesToList_length]; omega)
          have hc_jp1 : (myersColAt q t false (j' + 1))[0]'(by rw [myersColAt_length]; omega) = j' + 1 := by
            unfold myersColAt; simp only [Bool.false_eq_true, ↓reduceIte]
            exact nwCol_zero_eq _ _ (j' + 1) (by rw [bytesToList_length]; omega)
          rw [hc_j, hc_jp1]
          simp only [traceEditCost, EditOp.editCost]
          omega
      · -- `i = 0, isHW = true`: returns `(j, acc)` immediately!
        unfold myersBitTracebackLoop
        simp only [↓reduceIte]
        simp only [List.drop_zero] at hAcc
        have hc0 : (myersColAt q t true j)[0]'(by rw [myersColAt_length]; omega) = 0 := by
          unfold myersColAt; simp only [↓reduceIte]
          exact hwCol_zero_is_zero (bytesToList q) (bytesToList t) j
        refine ⟨Nat.le_refl j, fun h => Bool.noConfusion h, hAcc, ?_⟩
        rw [hc0, Nat.zero_add]
    | succ i' =>
      cases j with
      | zero =>
        -- `i = i' + 1, j = 0`: consumes `.ins`
        unfold myersBitTracebackLoop
        have hi'_lt : i' < (bytesToList q).length := by rw [bytesToList_length]; omega
        have hdrop_q : (bytesToList q).drop i' =
            (bytesToList q)[i']'hi'_lt :: (bytesToList q).drop (i' + 1) :=
          List.drop_eq_getElem_cons hi'_lt
        have hAcc' : ValidGlobalTrace ((bytesToList q).drop i')
            (((bytesToList t).take effLen).drop 0) (.ins :: acc) := by
          rw [hdrop_q]; exact ValidGlobalTrace.ins hAcc
        have hrec := ih i' (by omega) 0 (Nat.zero_le _) (.ins :: acc) (by omega) hAcc'
        dsimp only at hrec ⊢
        rcases hrec with ⟨hts_le, hts0, hV, hCost⟩
        refine ⟨hts_le, hts0, hV, ?_⟩
        rw [hCost]
        have hc_i : (myersColAt q t isHW 0)[i']'(by rw [myersColAt_length]; omega) = i' := by
          simp [myersColAt_zero, initCol]
        have hc_ip1 : (myersColAt q t isHW 0)[i' + 1]'(by rw [myersColAt_length]; omega) = i' + 1 := by
          simp [myersColAt_zero, initCol]
        rw [hc_i, hc_ip1]
        simp only [traceEditCost, EditOp.editCost]
        omega
      | succ j' =>
        -- Interior cell `(i' + 1, j' + 1)`
        unfold myersBitTracebackLoop
        dsimp only
        have hi'_lt_q : i' < q.size := by omega
        have hj'_lt_eff : j' < effLen := by omega
        have hj'_lt_t : j' < t.size := by omega
        let b := i' / 64
        let k := i' % 64
        have hb_lt : b < myersNumBlocks q.size := div64_lt_myersNumBlocks i' q.size hi'_lt_q
        have hk_lt : k < 64 := Nat.mod_lt i' (by decide)
        have hbk_eq : 64 * b + k = i' := by
          dsimp only [b, k]; have := Nat.div_add_mod i' 64; omega
        have hBlkCur := hTW j' hj'_lt_eff hj'_lt_t b hb_lt
        rcases hReadCur : readTraceBlock traceWords (myersNumBlocks q.size) j' b with
          ⟨pCur, mCur, pH, mH⟩
        dsimp only [b] at hReadCur
        rw [hReadCur] at hBlkCur
        dsimp only at hBlkCur ⊢
        rcases hBlkCur with ⟨hDisjCur, _, hLanesCur⟩
        have hCurPair := hLanesCur k hk_lt (by rw [hbk_eq]; exact hi'_lt_q)
        simp only [hbk_eq] at hCurPair
        rcases hCurPair with ⟨hDhEq, hDvCurEq⟩
        -- Compute `dvPrev = (col j')[i' + 1] - (col j')[i']`
        have hDvPrevEq :
            (if j' == 0 then (1 : Int)
             else
               let (pPrev, mPrev, _, _) := readTraceBlock traceWords (myersNumBlocks q.size) (j' - 1) b
               deltaOfBits (pPrev.getLsbD k) (mPrev.getLsbD k)) =
            (((myersColAt q t isHW j')[i' + 1]'(by rw [myersColAt_length]; omega) : Int) -
             ((myersColAt q t isHW j')[i']'(by rw [myersColAt_length]; omega) : Int)) := by
          by_cases hjz : j' == 0
          · have hj0 : j' = 0 := beq_iff_eq.mp hjz
            subst hj0
            simp [myersColAt_zero, initCol]
            omega
          · have hjpos : 0 < j' := by
              have hne : j' ≠ 0 := fun hz => hjz (beq_iff_eq.mpr hz)
              omega
            simp only [hjz, Bool.false_eq_true, ↓reduceIte]
            have hBlkPrev := hTW (j' - 1) (by omega) (by omega) b hb_lt
            rcases hReadPrev : readTraceBlock traceWords (myersNumBlocks q.size) (j' - 1) b with
              ⟨pPrev, mPrev, pHp, mHp⟩
            dsimp only [b] at hReadPrev
            rw [hReadPrev] at hBlkPrev
            dsimp only at hBlkPrev ⊢
            have hPrevPair := (hBlkPrev.2.2 k hk_lt (by rw [hbk_eq]; exact hi'_lt_q)).2
            have hjp : j' - 1 + 1 = j' := by omega
            simpa [hbk_eq, hjp] using hPrevPair.symm
        -- DP Bellman equation at `(i' + 1, j' + 1)`
        have hColStep : (myersColAt q t isHW (j' + 1))[i' + 1]'(by rw [myersColAt_length]; omega) =
            min ((myersColAt q t isHW j')[i']'(by rw [myersColAt_length]; omega) +
                  if (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = true then 0 else 1)
                (min ((myersColAt q t isHW (j' + 1))[i']'(by rw [myersColAt_length]; omega) + 1)
                     ((myersColAt q t isHW j')[i' + 1]'(by rw [myersColAt_length]; omega) + 1)) := by
          have hms := myersColAt_succ q t isHW j' hj'_lt_t
          have hlenJ : (myersColAt q t isHW j').length = (bytesToList q).length + 1 := by
            rw [myersColAt_length, bytesToList_length]
          have hs := stepCol_getElem_succ (bytesToList q) (t[j']'hj'_lt_t)
            (if !isHW then (myersColAt q t isHW j').headD 0 + 1 else 0)
            (myersColAt q t isHW j') hlenJ i' (by rw [bytesToList_length]; exact hi'_lt_q)
          dsimp only at hs
          rw [getElem_bytesToList q i' hi'_lt_q] at hs
          simpa [hms] using hs
        have hdrop_q : (bytesToList q).drop i' =
            (q[i']'hi'_lt_q) :: (bytesToList q).drop (i' + 1) := by
          rw [List.drop_eq_getElem_cons (by rw [bytesToList_length]; exact hi'_lt_q),
              getElem_bytesToList]
        have hdrop_t : ((bytesToList t).take effLen).drop j' =
            (t[j']'hj'_lt_t) :: (((bytesToList t).take effLen).drop (j' + 1)) := by
          have htl_len : ((bytesToList t).take effLen).length = effLen := by
            rw [List.length_take, bytesToList_length, Nat.min_eq_left hEff]
          rw [List.drop_eq_getElem_cons (by omega), List.getElem_take, getElem_bytesToList]
        let dh : Int := deltaOfBits (pH.getLsbD k) (mH.getLsbD k)
        let dvPrev : Int :=
          if j' == 0 then 1
          else
            let (pPrev, mPrev, _, _) := readTraceBlock traceWords (myersNumBlocks q.size) (j' - 1) b
            deltaOfBits (pPrev.getLsbD k) (mPrev.getLsbD k)
        let sub : Int := if (q[i']'hi'_lt_q == t[j']'hj'_lt_t) then 0 else 1
        have hSumDiag : dh + dvPrev =
            (((myersColAt q t isHW (j' + 1))[i' + 1]'(by rw [myersColAt_length]; omega) : Int) -
             ((myersColAt q t isHW j')[i']'(by rw [myersColAt_length]; omega) : Int)) := by
          dsimp only [dh, dvPrev]
          rw [← hDhEq, hDvPrevEq]
          omega
        by_cases hDiag : (dh + dvPrev == sub) = true
        · -- Branch 1: Diagonal match/mismatch
          dsimp only [dh, dvPrev, sub, b, k] at hDiag
          simp only [hDiag, ↓reduceIte]
          have hDiagEq : dh + dvPrev = sub := beq_iff_eq.mp (by simpa [dh, dvPrev, sub, b, k] using hDiag)
          have hAcc' : ValidGlobalTrace ((bytesToList q).drop i')
              (((bytesToList t).take effLen).drop j')
              ((if (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = true then EditOp.eq else EditOp.diff) :: acc) := by
            rw [hdrop_q, hdrop_t]
            by_cases hqt : (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = true
            · have heq_b : q[i']'hi'_lt_q = t[j']'hj'_lt_t := beq_iff_eq.mp hqt
              simp only [hqt, ↓reduceIte]
              exact ValidGlobalTrace.eq heq_b hAcc
            · have hne_b : q[i']'hi'_lt_q ≠ t[j']'hj'_lt_t := fun he => hqt (beq_iff_eq.mpr he)
              have hqtf : (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = false := Bool.eq_false_iff.mpr hqt
              simp only [hqtf, Bool.false_eq_true, ↓reduceIte]
              exact ValidGlobalTrace.diff hne_b hAcc
          have hrec := ih i' (by omega) j' (by omega)
            ((if (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = true then EditOp.eq else EditOp.diff) :: acc)
            (by omega) hAcc'
          dsimp only at hrec ⊢
          rcases hrec with ⟨hts_le, hts0, hV, hCost⟩
          refine ⟨by omega, hts0, hV, ?_⟩
          rw [hCost]
          by_cases hqt : (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = true
          · have hsub0 : sub = 0 := by simp [sub, hqt]
            rw [hSumDiag, hsub0] at hDiagEq
            simp only [traceEditCost, hqt, ↓reduceIte, EditOp.editCost]
            omega
          · have hqtf : (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = false := Bool.eq_false_iff.mpr hqt
            have hsub1 : sub = 1 := by simp [sub, hqtf]
            rw [hSumDiag, hsub1] at hDiagEq
            simp only [traceEditCost, hqtf, Bool.false_eq_true, ↓reduceIte, EditOp.editCost]
            omega
        · -- Not diagonal
          have hDiagF : (dh + dvPrev == sub) = false := Bool.eq_false_iff.mpr hDiag
          have hDiagNe : dh + dvPrev ≠ sub := fun he => by
            have hb : (dh + dvPrev == sub) = true := beq_iff_eq.mpr he
            rw [hb] at hDiagF; cases hDiagF
          dsimp only [dh, dvPrev, sub, b, k] at hDiagF
          simp only [hDiagF, Bool.false_eq_true, ↓reduceIte]
          by_cases hpBit : pCur.getLsbD k = true
          · -- Branch 2: Vertical insertion (`pCur[k] = true`)
            dsimp only [k] at hpBit
            simp only [hpBit, ↓reduceIte]
            have hAcc' : ValidGlobalTrace ((bytesToList q).drop i')
                (((bytesToList t).take effLen).drop (j' + 1)) (.ins :: acc) := by
              rw [hdrop_q]; exact ValidGlobalTrace.ins hAcc
            have hrec := ih i' (by omega) (j' + 1) hj (.ins :: acc) (by omega) hAcc'
            dsimp only at hrec ⊢
            rcases hrec with ⟨hts_le, hts0, hV, hCost⟩
            refine ⟨hts_le, hts0, hV, ?_⟩
            rw [hCost]
            have hdisj_k := bv_and_eq_zero_disjoint pCur mCur hDisjCur k
            have hmF : mCur.getLsbD k = false := by
              dsimp only [k] at hdisj_k ⊢
              rw [hpBit] at hdisj_k; simpa using hdisj_k
            have hdv1 : deltaOfBits (pCur.getLsbD k) (mCur.getLsbD k) = 1 := by
              dsimp only [k] at *; simp [hpBit, hmF, deltaOfBits]
            rw [hdv1] at hDvCurEq
            simp only [traceEditCost, EditOp.editCost]
            omega
          · -- Branch 3: Horizontal deletion (`dh + dvPrev != sub` and `pCur[k] = false`)
            have hpF : pCur.getLsbD (i' % 64) = false := Bool.eq_false_iff.mpr hpBit
            simp only [hpF, Bool.false_eq_true, ↓reduceIte]
            have hAcc' : ValidGlobalTrace ((bytesToList q).drop (i' + 1))
                (((bytesToList t).take effLen).drop j') (.del :: acc) := by
              rw [hdrop_t]; exact ValidGlobalTrace.del hAcc
            have hrec := ih (i' + 1) hi j' (by omega) (.del :: acc) (by omega) hAcc'
            dsimp only at hrec ⊢
            rcases hrec with ⟨hts_le, hts0, hV, hCost⟩
            refine ⟨by omega, hts0, hV, ?_⟩
            rw [hCost]
            have hdv_le0 : deltaOfBits (pCur.getLsbD k) (mCur.getLsbD k) ≤ 0 := by
              dsimp only [k] at *
              rw [hpF]
              cases mCur.getLsbD (i' % 64) <;> simp [deltaOfBits]
            rw [hSumDiag] at hDiagNe
            have hsub_nat : sub = ((if (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = true then 0 else 1 : Nat) : Int) := by
              by_cases hqt : (q[i']'hi'_lt_q == t[j']'hj'_lt_t) = true <;> simp [sub, hqt]
            rw [hsub_nat] at hDiagNe
            simp only [traceEditCost, EditOp.editCost]
            omega

/-- Certified Myers global (`NW`) traceback on arbitrary slices `(q, tSub)`. -/
def execMyersTracebackNW (q tSub : @& ByteArray) : Trace :=
  if q.size == 0 then
    List.replicate tSub.size EditOp.del
  else
    let nBlk := myersNumBlocks q.size
    let traceWords := Simd.myersTraceWords q tSub (UInt64.ofNat tSub.size) 0
    (myersBitTracebackLoop q tSub traceWords nBlk false q.size (Nat.le_refl _) tSub.size (Nat.le_refl _) []).2

theorem execMyersTracebackNW_certified (q tSub : ByteArray)
    (htSub32 : tSub.size < UInt32.size) :
    let tr := execMyersTracebackNW q tSub
    ValidGlobalTrace (bytesToList q) (bytesToList tSub) tr ∧
    traceEditCost tr = refEditDistList (bytesToList q) (bytesToList tSub) := by
  unfold execMyersTracebackNW
  by_cases hq0 : q.size == 0
  · have hqz : q.size = 0 := beq_iff_eq.mp hq0
    have hql : bytesToList q = [] :=
      List.eq_nil_iff_length_eq_zero.mpr (by rw [bytesToList_length]; exact hqz)
    simp only [hq0, ↓reduceIte, hql]
    have hV : ValidGlobalTrace [] (bytesToList tSub) (List.replicate tSub.size EditOp.del) := by
      simpa [bytesToList_length] using ValidGlobalTrace.empty_left_replicate (bytesToList tSub)
    have hC : traceEditCost (List.replicate tSub.size EditOp.del) = tSub.size :=
      traceEditCost_replicate_del tSub.size
    have href := refEditDistList_isOptimal [] (bytesToList tSub)
    have hemp := IsOptimalEditDistance.empty_left (bytesToList tSub)
    rw [bytesToList_length] at hemp
    exact ⟨hV, hC.trans (IsOptimalEditDistance.unique href hemp).symm⟩
  · have hqPos : 0 < q.size := by
      have hne : q.size ≠ 0 := fun hz => hq0 (beq_iff_eq.mpr hz)
      omega
    simp only [hq0, Bool.false_eq_true, ↓reduceIte]
    have hTW := myersTraceWords_matches_cols q tSub tSub.size 0 hqPos (Nat.le_refl _) htSub32
    have hm02 : ((0 : UInt8) == 2) = false := rfl
    rw [hm02] at hTW
    have hAcc0 : ValidGlobalTrace ((bytesToList q).drop q.size)
        (((bytesToList tSub).take tSub.size).drop tSub.size) [] := by
      have hd1 : (bytesToList q).drop q.size = [] := by simp [bytesToList_length]
      have hd2 : ((bytesToList tSub).take tSub.size).drop tSub.size = [] := by simp
      rw [hd1, hd2]; exact ValidGlobalTrace.nil
    have hSound := myersBitTracebackLoop_sound q tSub
      (Simd.myersTraceWords q tSub (UInt64.ofNat tSub.size) 0)
      tSub.size false hqPos (Nat.le_refl _) hTW q.size (Nat.le_refl _) tSub.size (Nat.le_refl _) [] hAcc0
    rcases hRes : myersBitTracebackLoop q tSub
        (Simd.myersTraceWords q tSub (UInt64.ofNat tSub.size) 0)
        (myersNumBlocks q.size) false q.size (Nat.le_refl _) tSub.size (Nat.le_refl _) [] with
      ⟨tStart, tr⟩
    rw [hRes] at hSound
    dsimp only at hSound ⊢
    rcases hSound with ⟨_, hts0, hV, hCost⟩
    rw [hts0 rfl, List.drop_zero, show tSub.size = (bytesToList tSub).length from (bytesToList_length tSub).symm,
        List.take_length] at hV
    refine ⟨hV, ?_⟩
    rw [hCost]
    simp only [traceEditCost, Nat.add_zero, myersColAt, Bool.false_eq_true, ↓reduceIte]
    have href_eq := refNWColAt_last_eq_refEditDist (bytesToList q) (bytesToList tSub)
    simpa [bytesToList_length] using href_eq

/-- Verified Edlib-mode alignment output (`NW`, `SHW`, `HW`). -/
structure MyersAlignOutput where
  distance    : UInt32
  tStart      : Nat
  tEnd        : Nat
  locations   : Array (Nat × Nat)
  trace       : Trace
  cigar       : String

/-- Unified Myers execution engine for `NW` (`0`), `SHW` (`1`), and `HW` (`2`) across
    `DISTANCE` (`0`), `LOCATIONS` (`1`), and `PATH` (`2`). -/
def execMyersAlign (q t : @& ByteArray) (mode task cigarFormat : UInt8)
    (hBound : q.size + t.size < UInt32.size) : MyersAlignOutput :=
  if task == 0 then
    if mode == 0 then
      let d := execMyersGlobalDist q t hBound
      { distance := d, tStart := 0, tEnd := t.size, locations := #[(0, t.size)], trace := [], cigar := "" }
    else if mode == 1 then
      let (d, bestEnd) := execMyersPrefixScan q t hBound
      { distance := d, tStart := 0, tEnd := bestEnd, locations := #[(0, bestEnd)], trace := [], cigar := "" }
    else
      let (d, bestEnd) := execMyersInfixScan q t hBound
      { distance := d, tStart := 0, tEnd := bestEnd, locations := #[(0, bestEnd)], trace := [], cigar := "" }
  else if task == 1 then
    let (d, locs) := execMyersLocations q t mode hBound
    let (ts0, te0) := if h0 : 0 < locs.size then locs[0]'h0 else (0, 0)
    { distance := d, tStart := ts0, tEnd := te0, locations := locs, trace := [], cigar := "" }
  else
    -- Full `PATH` + `locations` reconstruction
    if mode == 0 then
      let d := execMyersGlobalDist q t hBound
      let tr := execMyersTracebackNW q t
      { distance  := d
        tStart    := 0
        tEnd      := t.size
        locations := #[(0, t.size)]
        trace     := tr
        cigar     := traceToCigar tr (cigarFormat == 1) }
    else if mode == 1 then
      let (d, firstEnd) := execMyersPrefixScan q t hBound
      let (_, locs) := execMyersLocations q t 1 hBound
      let tPref := sliceByteArray t 0 firstEnd
      let tr := execMyersTracebackNW q tPref
      { distance  := d
        tStart    := 0
        tEnd      := firstEnd
        locations := locs
        trace     := tr
        cigar     := traceToCigar tr (cigarFormat == 1) }
    else
      let (d, firstEnd) := execMyersInfixScan q t hBound
      let (_, locs) := execMyersLocations q t 2 hBound
      if q.size == 0 then
        { distance  := d
          tStart    := 0
          tEnd      := firstEnd
          locations := locs
          trace     := []
          cigar     := "" }
      else
        let tsCand := findInfixStart q t firstEnd d
        if hCand : tsCand ≤ firstEnd ∧ firstEnd ≤ t.size then
          let tSub := sliceByteArray t tsCand firstEnd
          if hSubBound : q.size + tSub.size < UInt32.size then
            if execMyersGlobalDist q tSub hSubBound == d then
              let tr := execMyersTracebackNW q tSub
              { distance  := d
                tStart    := tsCand
                tEnd      := firstEnd
                locations := locs
                trace     := tr
                cigar     := traceToCigar tr (cigarFormat == 1) }
            else
              let nBlk := myersNumBlocks q.size
              let traceWords := Simd.myersTraceWords q t (UInt64.ofNat firstEnd) 2
              let (tStartTb, tr) :=
                myersBitTracebackLoop q t traceWords nBlk true
                  q.size (Nat.le_refl _) firstEnd hCand.2 []
              { distance  := d
                tStart    := tStartTb
                tEnd      := firstEnd
                locations := locs
                trace     := tr
                cigar     := traceToCigar tr (cigarFormat == 1) }
          else
            let nBlk := myersNumBlocks q.size
            let traceWords := Simd.myersTraceWords q t (UInt64.ofNat firstEnd) 2
            let (tStartTb, tr) :=
              myersBitTracebackLoop q t traceWords nBlk true
                q.size (Nat.le_refl _) firstEnd hCand.2 []
            { distance  := d
              tStart    := tStartTb
              tEnd      := firstEnd
              locations := locs
              trace     := tr
              cigar     := traceToCigar tr (cigarFormat == 1) }
        else
          { distance := d, tStart := 0, tEnd := 0, locations := locs, trace := [], cigar := "" }

/-- **End-to-End Myers `NW` Path Certification Theorem** (`mode = 0, task = 2`). -/
theorem execMyersAlign_nw_certified (q t : ByteArray) (cigarFormat : UInt8)
    (hBound : q.size + t.size < UInt32.size) :
    let out := execMyersAlign q t 0 2 cigarFormat hBound
    IsOptimalEditDistance (bytesToList q) (bytesToList t) out.distance.toNat ∧
    ValidGlobalTrace (bytesToList q) (bytesToList t) out.trace ∧
    traceEditCost out.trace = out.distance.toNat := by
  unfold execMyersAlign
  have ht0 : ((2 : UInt8) == 0) = false := rfl
  have ht1 : ((2 : UInt8) == 1) = false := rfl
  have hm0 : ((0 : UInt8) == 0) = true := rfl
  simp only [ht0, ht1, hm0, Bool.false_eq_true, ↓reduceIte]
  have hOpt := execMyersGlobalDist_isOptimal q t hBound
  have hEq := execMyersGlobalDist_eq_ref q t hBound
  rcases execMyersTracebackNW_certified q t (by omega) with ⟨hV, hC⟩
  exact ⟨hOpt, hV, hC.trans hEq.symm⟩

/-- **End-to-End Myers `SHW` (Prefix Semi-Global) Path Certification Theorem** (`mode = 1, task = 2`). -/
theorem execMyersAlign_shw_certified (q t : ByteArray) (cigarFormat : UInt8)
    (hBound : q.size + t.size < UInt32.size) :
    let out := execMyersAlign q t 1 2 cigarFormat hBound
    IsOptimalPrefixDistance (bytesToList q) (bytesToList t) out.distance.toNat ∧
    ValidPrefixTrace (bytesToList q) (bytesToList t) out.tEnd out.trace ∧
    traceEditCost out.trace = out.distance.toNat := by
  unfold execMyersAlign
  have ht0 : ((2 : UInt8) == 0) = false := rfl
  have ht1 : ((2 : UInt8) == 1) = false := rfl
  have hm0 : ((1 : UInt8) == 0) = false := rfl
  have hm1 : ((1 : UInt8) == 1) = true := rfl
  simp only [ht0, ht1, hm0, hm1, Bool.false_eq_true, ↓reduceIte]
  have hScanOpt := execMyersPrefixScan_isOptimal q t hBound
  rcases hScan : execMyersPrefixScan q t hBound with ⟨d, firstEnd⟩
  rw [hScan] at hScanOpt
  dsimp only at hScanOpt ⊢
  rcases hScanOpt with ⟨hPrefOpt, hEndLe, hGlobalPre⟩
  have hEndT : firstEnd ≤ t.size := by rw [bytesToList_length] at hEndLe; exact hEndLe
  have hSliceList := bytesToList_sliceByteArray t 0 firstEnd (Nat.zero_le _) hEndT
  simp only [List.drop_zero] at hSliceList
  have hSliceSz : (sliceByteArray t 0 firstEnd).size < UInt32.size := by
    have hlen := bytesToList_length (sliceByteArray t 0 firstEnd)
    rw [hSliceList, List.length_take, bytesToList_length, Nat.min_eq_left hEndT] at hlen
    omega
  rcases execMyersTracebackNW_certified q (sliceByteArray t 0 firstEnd) hSliceSz with ⟨hV, hC⟩
  rw [hSliceList] at hV hC
  have href := refEditDistList_isOptimal (bytesToList q) ((bytesToList t).take firstEnd)
  have hd_eq := IsOptimalEditDistance.unique href hGlobalPre
  exact ⟨hPrefOpt, ⟨hEndLe, hV⟩, hC.trans hd_eq⟩

/-- **End-to-End Myers `HW` (Infix Semi-Global) Path Certification Theorem** (`mode = 2, task = 2`). -/
theorem execMyersAlign_hw_certified (q t : ByteArray) (cigarFormat : UInt8)
    (hBound : q.size + t.size < UInt32.size) :
    let out := execMyersAlign q t 2 2 cigarFormat hBound
    IsOptimalInfixDistance (bytesToList q) (bytesToList t) out.distance.toNat ∧
    ValidInfixTrace (bytesToList q) (bytesToList t) out.tStart out.tEnd out.trace ∧
    traceEditCost out.trace = out.distance.toNat := by
  unfold execMyersAlign
  have hm0 : ((2 : UInt8) == 0) = false := rfl
  have hm1 : ((2 : UInt8) == 1) = false := rfl
  simp only [hm0, hm1, Bool.false_eq_true, ↓reduceIte]
  have hScanOpt := execMyersInfixScan_isOptimal q t hBound
  rcases hScan : execMyersInfixScan q t hBound with ⟨d, firstEnd⟩
  rw [hScan] at hScanOpt
  dsimp only at hScanOpt ⊢
  rcases hScanOpt with ⟨hInfixOpt, hEndLe, hSuffOpt⟩
  have hEndT : firstEnd ≤ t.size := by rw [bytesToList_length] at hEndLe; exact hEndLe
  by_cases hq0 : q.size == 0
  · have hqz : q.size = 0 := beq_iff_eq.mp hq0
    have hql : bytesToList q = [] :=
      List.eq_nil_iff_length_eq_zero.mpr (by rw [bytesToList_length]; exact hqz)
    simp only [hq0, ↓reduceIte]
    have hd0 : d.toNat = 0 := by
      rw [hql] at hInfixOpt
      exact IsOptimalInfixDistance.unique hInfixOpt (IsOptimalInfixDistance.empty_left _)
    refine ⟨hInfixOpt, ?_, ?_⟩
    · rw [hql]
      exact ⟨Nat.zero_le _, hEndLe, by
        have hsub : subslice (bytesToList t) 0 firstEnd = [] := by
          -- Wait: when `q.size == 0`, `execMyersInfixScan` returns `firstEnd = 0`!
          have hf0 : firstEnd = 0 := by
            unfold execMyersInfixScan Simd.myersScore myersScoreCore at hScan
            simp only [hq0, hm0, Bool.false_eq_true, ↓reduceIte] at hScan
            exact (Prod.mk.inj hScan).2.symm
          subst hf0
          simp [subslice]
        rw [hsub]; exact ValidGlobalTrace.nil⟩
    · simp [traceEditCost, hd0]
  · have hqPos : 0 < q.size := by
      have hne : q.size ≠ 0 := fun hz => hq0 (beq_iff_eq.mpr hz)
      omega
    simp only [hq0, Bool.false_eq_true, ↓reduceIte]
    have hFallback :
        let traceWords := Simd.myersTraceWords q t (UInt64.ofNat firstEnd) 2
        let (tStartTb, tr) :=
          myersBitTracebackLoop q t traceWords (myersNumBlocks q.size) true
            q.size (Nat.le_refl _) firstEnd hEndT []
        ValidInfixTrace (bytesToList q) (bytesToList t) tStartTb firstEnd tr ∧
        traceEditCost tr = d.toNat := by
      dsimp only
      have hTW := myersTraceWords_matches_cols q t firstEnd 2 hqPos hEndT (by omega)
      have hm22 : ((2 : UInt8) == 2) = true := rfl
      rw [hm22] at hTW
      have hAcc0 : ValidGlobalTrace ((bytesToList q).drop q.size)
          (((bytesToList t).take firstEnd).drop firstEnd) [] := by
        have hd1 : (bytesToList q).drop q.size = [] := by simp [bytesToList_length]
        have hd2 : ((bytesToList t).take firstEnd).drop firstEnd = [] := by
          rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
        rw [hd1, hd2]; exact ValidGlobalTrace.nil
      have hSound := myersBitTracebackLoop_sound q t
        (Simd.myersTraceWords q t (UInt64.ofNat firstEnd) 2)
        firstEnd true hqPos hEndT hTW q.size (Nat.le_refl _) firstEnd (Nat.le_refl _) [] hAcc0
      rcases hTb : myersBitTracebackLoop q t
          (Simd.myersTraceWords q t (UInt64.ofNat firstEnd) 2)
          (myersNumBlocks q.size) true q.size (Nat.le_refl _) firstEnd hEndT [] with
        ⟨tStartTb, tr⟩
      rw [hTb] at hSound
      dsimp only at hSound ⊢
      rcases hSound with ⟨htsLe, _, hV, hCost⟩
      rw [← subslice_eq_take_drop _ _ _ htsLe] at hV
      have hInfixV : ValidInfixTrace (bytesToList q) (bytesToList t) tStartTb firstEnd tr :=
        ⟨htsLe, hEndLe, hV⟩
      have hColOpt := (refHWColAt_optimal (bytesToList q) (bytesToList t) firstEnd).hopt
        q.size (by rw [bytesToList_length]; exact Nat.le_refl _)
      have htakeQ : (bytesToList q).take q.size = bytesToList q := by
        simpa [bytesToList_length] using List.take_length (l := bytesToList q)
      rw [htakeQ] at hColOpt
      have hColEqD := IsOptimalSuffixEdit.unique hColOpt hSuffOpt
      rw [hCost]
      simp only [traceEditCost, Nat.add_zero, myersColAt, ↓reduceIte]
      exact ⟨hInfixV, hColEqD⟩
    split
    · rename_i hCand
      split
      · rename_i hSubBound
        split
        · rename_i hEqD
          dsimp only
          have hd_eq : execMyersGlobalDist q (sliceByteArray t (findInfixStart q t firstEnd d) firstEnd) hSubBound = d :=
            beq_iff_eq.mp hEqD
          have hSliceList := bytesToList_sliceByteArray t (findInfixStart q t firstEnd d) firstEnd hCand.1 hCand.2
          rcases execMyersTracebackNW_certified q (sliceByteArray t (findInfixStart q t firstEnd d) firstEnd) (by omega) with
            ⟨hV, hC⟩
          rw [hSliceList, ← subslice_eq_take_drop _ _ _ hCand.1] at hV
          have hInfixV : ValidInfixTrace (bytesToList q) (bytesToList t) (findInfixStart q t firstEnd d) firstEnd
              (execMyersTracebackNW q (sliceByteArray t (findInfixStart q t firstEnd d) firstEnd)) :=
            ⟨hCand.1, hEndLe, hV⟩
          have hRefEq := execMyersGlobalDist_eq_ref q (sliceByteArray t (findInfixStart q t firstEnd d) firstEnd) hSubBound
          refine ⟨hInfixOpt, hInfixV, ?_⟩
          rw [hC, ← hRefEq, hd_eq]
        · dsimp only
          exact ⟨hInfixOpt, hFallback.1, hFallback.2⟩
      · dsimp only
        exact ⟨hInfixOpt, hFallback.1, hFallback.2⟩
    · rename_i hCand
      have hCandAlways : findInfixStart q t firstEnd d ≤ firstEnd ∧ firstEnd ≤ t.size := by
        refine ⟨?_, hEndT⟩
        unfold findInfixStart
        by_cases hz : (q.size == 0 || firstEnd == 0) = true
        · simp [hz]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]; omega
      exact absurd hCandAlways hCand

end LeanAlign.ExecDP
