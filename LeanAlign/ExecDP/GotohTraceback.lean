import LeanAlign.ExecDP.Gotoh

namespace LeanAlign.ExecDP

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.RefDP

/-!
# Layer 3 Extension: Verified 3-State Bit-Packed Gotoh CIGAR Traceback (`NW` & `SW`)

Maintains a compact 1-byte-per-cell bit-packed `ByteArray` direction matrix (`(n + 1) * (m + 1)`
raw bytes, 12x smaller than storing three `Int32` score matrices) alongside the single 1D rolling
`GotohVec`, and reconstructs optimal alignments via a unified tail-recursive 3-state automaton
(`TBState`: `.main | .ins | .del`).

Establishes **End-to-End Traceback Soundness, Exact Score, and Optimality Theorems**:
- `execGotohGlobalTrace_valid_and_optimal`
- `execGotohLocalTrace_valid_and_optimal`
-/

/-! ## 3-State Automaton & Bit-Packed `UInt8` Direction Encoding -/

/-- Explicit state of the reverse Gotoh traceback machine. -/
inductive TBState where
  | main -- in matrix H(i, j)
  | ins  -- in vertical insertion matrix E(i, j)
  | del  -- in horizontal deletion matrix F(i, j)
  deriving DecidableEq, Repr, Inhabited

/-- Well-founded rank ensuring `main -> ins` and `main -> del` strictly decrease measure. -/
@[simp]
def stateRank : TBState → Nat
  | .main => 1
  | .ins  => 0
  | .del  => 0

/-- 2-bit transition code from `H(i, j)`. -/
inductive HDir where
  | stop0 -- halt traceback at (i, j)
  | diag  -- consume (q[i - 1], t[j - 1]) and remain in .main
  | toIns -- enter .ins at (i, j)
  | toDel -- enter .del at (i, j)
  deriving DecidableEq, Repr, Inhabited

/-- Pack `HDir` (bits `0..1`), `insExt` (bit `2`), and `delExt` (bit `3`) into a single `UInt8`. -/
@[inline]
def packDir (hd : HDir) (insExt delExt : Bool) : UInt8 :=
  let c : UInt8 := match hd with
    | .stop0 => 0
    | .diag  => 1
    | .toIns => 2
    | .toDel => 3
  c ||| (if insExt then 4 else 0) ||| (if delExt then 8 else 0)

@[inline]
def unpackHDir (b : UInt8) : HDir :=
  let m := b &&& 3
  if m == 0 then .stop0 else if m == 1 then .diag else if m == 2 then .toIns else .toDel

@[inline]
def unpackInsExt (b : UInt8) : Bool := (b &&& 4) != 0

@[inline]
def unpackDelExt (b : UInt8) : Bool := (b &&& 8) != 0

@[simp]
theorem unpackHDir_pack (hd : HDir) (i d : Bool) : unpackHDir (packDir hd i d) = hd := by
  cases hd <;> cases i <;> cases d <;> decide

@[simp]
theorem unpackInsExt_pack (hd : HDir) (i d : Bool) : unpackInsExt (packDir hd i d) = i := by
  cases hd <;> cases i <;> cases d <;> decide

@[simp]
theorem unpackDelExt_pack (hd : HDir) (i d : Bool) : unpackDelExt (packDir hd i d) = d := by
  cases hd <;> cases i <;> cases d <;> decide

/-! ## `ByteArray.push` Indexing Lemmas -/

private theorem ba_push_lt (bs : ByteArray) (b : UInt8) (k : Nat) (hk : k < bs.size) :
    (bs.push b)[k]'(by rw [ByteArray.size_push]; omega) = bs[k]'hk := by
  cases bs with | mk data =>
  change (data.push b)[k]'(by simp [ByteArray.size] at hk; simp; omega) = data[k]'hk
  exact Array.getElem_push_lt hk

private theorem ba_push_eq (bs : ByteArray) (b : UInt8) :
    (bs.push b)[bs.size]'(by rw [ByteArray.size_push]; omega) = b := by
  cases bs with | mk data =>
  change (data.push b)[data.size]'(by simp) = b
  exact Array.getElem_push_eq

/-! ## Forward Direction-Matrix Builders (`NW` & `SW`) -/

private def buildNWRow0DirLoop (m c : Nat) (dir : ByteArray) : ByteArray :=
  if _hc : c ≤ m then
    let b := if c == 0 then packDir .stop0 false false
             else if c == 1 then packDir .toDel false false
             else packDir .toDel false true
    buildNWRow0DirLoop m (c + 1) (dir.push b)
  else
    dir
termination_by (m + 1) - c

private def initNWDirRow (n m : Nat) : ByteArray :=
  buildNWRow0DirLoop m 0 (ByteArray.emptyWithCapacity ((n + 1) * (m + 1)))

@[specialize]
private def buildNWInnerDir (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (t : @& ByteArray)
    (j : Nat) (diagH leftH leftDel : Int32)
    (dp : GotohVec t.size) (dir : ByteArray) : GotohVec t.size × ByteArray :=
  if hj : j < t.size then
    let tByte := t[j]'hj
    have hIdxH : 2 * (j + 1) < dp.val.size := by have := dp.property; omega
    have hIdxI : 2 * (j + 1) + 1 < dp.val.size := by have := dp.property; omega
    let upH    := dp.val[2 * (j + 1)]'hIdxH
    let upIns  := dp.val[2 * (j + 1) + 1]'hIdxI
    let mVal   := addInt32 diagH (sub32 qByte tByte)
    let iExt   := subNat32 upIns ext32
    let insVal := maxI32 (subNat32 upH openExt32) iExt
    let dExt   := subNat32 leftDel ext32
    let delVal := maxI32 (subNat32 leftH openExt32) dExt
    let hVal   := maxI32 mVal (maxI32 insVal delVal)
    let insExt := insVal == iExt
    let delExt := delVal == dExt
    let hDir   := if hVal == mVal then HDir.diag
                  else if hVal == insVal then HDir.toIns
                  else HDir.toDel
    let dp'    := setPair dp (j + 1) (by omega) hVal insVal
    buildNWInnerDir sub32 openExt32 ext32 qByte t (j + 1) upH hVal delVal
      dp' (dir.push (packDir hDir insExt delExt))
  else
    (dp, dir)
termination_by t.size - j

@[inline, specialize]
private def stepNWDirRow (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (t : @& ByteArray)
    (dp : GotohVec t.size) (dir : ByteArray) : GotohVec t.size × ByteArray :=
  have h0 : 0 < dp.val.size := by have := dp.property; omega
  have h1 : 1 < dp.val.size := by have := dp.property; omega
  let prevH0   := dp.val[0]'h0
  let prevIns0 := dp.val[1]'h1
  let iExt0    := subNat32 prevIns0 ext32
  let ins0     := maxI32 (subNat32 prevH0 openExt32) iExt0
  let insExt0  := ins0 == iExt0
  let dp0      := setPair dp 0 (Nat.zero_le _) ins0 ins0
  let dir0     := dir.push (packDir .toIns insExt0 false)
  buildNWInnerDir sub32 openExt32 ext32 qByte t 0 prevH0 ins0 negInf32 dp0 dir0

@[specialize]
private def outerNWDirLoop (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (q t : @& ByteArray) (i : Nat)
    (dp : GotohVec t.size) (dir : ByteArray) : GotohVec t.size × ByteArray :=
  if hi : i < q.size then
    let (nextDP, nextDir) := stepNWDirRow sub32 openExt32 ext32 (q[i]'hi) t dp dir
    outerNWDirLoop sub32 openExt32 ext32 q t (i + 1) nextDP nextDir
  else
    (dp, dir)
termination_by q.size - i

private def buildSWRow0DirLoop (e m c : Nat) (dir : ByteArray) : ByteArray :=
  if _hc : c ≤ m then
    let delExt := if c ≥ 2 then e == 0 else false
    buildSWRow0DirLoop e m (c + 1) (dir.push (packDir .stop0 false delExt))
  else
    dir
termination_by (m + 1) - c

private def initSWDirRow (e n m : Nat) : ByteArray :=
  buildSWRow0DirLoop e m 0 (ByteArray.emptyWithCapacity ((n + 1) * (m + 1)))

@[specialize]
private def buildSWInnerDir (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (qIdx : Nat) (t : @& ByteArray)
    (j : Nat) (diagH leftH leftDel : Int32)
    (dp : GotohVec t.size) (best : SWBest) (dir : ByteArray) :
    GotohVec t.size × SWBest × ByteArray :=
  if hj : j < t.size then
    let tByte := t[j]'hj
    have hIdxH : 2 * (j + 1) < dp.val.size := by have := dp.property; omega
    have hIdxI : 2 * (j + 1) + 1 < dp.val.size := by have := dp.property; omega
    let upH    := dp.val[2 * (j + 1)]'hIdxH
    let upIns  := dp.val[2 * (j + 1) + 1]'hIdxI
    let mVal   := addInt32 diagH (sub32 qByte tByte)
    let iExt   := subNat32 upIns ext32
    let insVal := maxI32 (subNat32 upH openExt32) iExt
    let dExt   := subNat32 leftDel ext32
    let delVal := maxI32 (subNat32 leftH openExt32) dExt
    let hVal   := maxI32 0 (maxI32 mVal (maxI32 insVal delVal))
    let insExt := insVal == iExt
    let delExt := delVal == dExt
    let hDir   := if hVal == 0 then HDir.stop0
                  else if hVal == mVal then HDir.diag
                  else if hVal == insVal then HDir.toIns
                  else HDir.toDel
    let dp'    := setPair dp (j + 1) (by omega) hVal insVal
    let best'  := if hVal > best.score then
                    { score := hVal, qEnd := qIdx + 1, tEnd := j + 1 }
                  else
                    best
    buildSWInnerDir sub32 openExt32 ext32 qByte qIdx t (j + 1) upH hVal delVal
      dp' best' (dir.push (packDir hDir insExt delExt))
  else
    (dp, best, dir)
termination_by t.size - j

@[inline, specialize]
private def stepSWDirRow (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (qIdx : Nat) (t : @& ByteArray)
    (dp : GotohVec t.size) (best : SWBest) (dir : ByteArray) :
    GotohVec t.size × SWBest × ByteArray :=
  have h0 : 0 < dp.val.size := by have := dp.property; omega
  have h1 : 1 < dp.val.size := by have := dp.property; omega
  let prevH0   := dp.val[0]'h0
  let prevIns0 := dp.val[1]'h1
  let iExt0    := subNat32 prevIns0 ext32
  let ins0     := maxI32 (subNat32 prevH0 openExt32) iExt0
  let h0Val    := maxI32 0 ins0
  let insExt0  := ins0 == iExt0
  let dp0      := setPair dp 0 (Nat.zero_le _) h0Val ins0
  let dir0     := dir.push (packDir .stop0 insExt0 false)
  buildSWInnerDir sub32 openExt32 ext32 qByte qIdx t 0 prevH0 h0Val negInf32 dp0 best dir0

@[specialize]
private def outerSWDirLoop (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (q t : @& ByteArray) (i : Nat)
    (dp : GotohVec t.size) (best : SWBest) (dir : ByteArray) :
    SWBest × ByteArray :=
  if hi : i < q.size then
    let (nextDP, nextBest, nextDir) := stepSWDirRow sub32 openExt32 ext32 (q[i]'hi) i t dp best dir
    outerSWDirLoop sub32 openExt32 ext32 q t (i + 1) nextDP nextBest nextDir
  else
    (best, dir)
termination_by q.size - i

/-! ## Unified Tail-Recursive 3-State Traceback Automaton -/

private theorem flat_idx_lt {n m i j : Nat} (hi : i ≤ n) (hj : j ≤ m) :
    i * (m + 1) + j < (n + 1) * (m + 1) := by
  have hm : i * (m + 1) ≤ n * (m + 1) := Nat.mul_le_mul_right _ hi
  have htot : (n + 1) * (m + 1) = n * (m + 1) + m + 1 := by
    rw [Nat.add_mul, Nat.one_mul]; omega
  omega

/-- Tail-recursive 3-state Gotoh traceback reconstructing `(qStart, tStart, coreTr ++ acc)`
    in O(n + m) time and O(1) call-stack space. -/
def tbLoop (q t : @& ByteArray) (dirMat : @& ByteArray)
    (hDirSize : dirMat.size = (q.size + 1) * (t.size + 1))
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size)
    (st : TBState) (acc : Trace) : Nat × Nat × Trace :=
  let b := dirMat[i * (t.size + 1) + j]'(by rw [hDirSize]; exact flat_idx_lt hi hj)
  match st with
  | .main =>
    match unpackHDir b with
    | .stop0 => (i, j, acc)
    | .diag =>
      match i, j with
      | i' + 1, j' + 1 =>
        let qb := q[i']'(by omega)
        let tb := t[j']'(by omega)
        let op := if qb == tb then EditOp.eq else EditOp.diff
        tbLoop q t dirMat hDirSize i' (by omega) j' (by omega) .main (op :: acc)
      | _, _ => (i, j, acc)
    | .toIns =>
      tbLoop q t dirMat hDirSize i hi j hj .ins acc
    | .toDel =>
      tbLoop q t dirMat hDirSize i hi j hj .del acc
  | .ins =>
    match i with
    | 0 => (0, j, acc)
    | i' + 1 =>
      let nextSt := if unpackInsExt b then TBState.ins else TBState.main
      tbLoop q t dirMat hDirSize i' (by omega) j hj nextSt (.ins :: acc)
  | .del =>
    match j with
    | 0 => (i, 0, acc)
    | j' + 1 =>
      let nextSt := if unpackDelExt b then TBState.del else TBState.main
      tbLoop q t dirMat hDirSize i hi j' (by omega) nextSt (.del :: acc)
termination_by 2 * (i + j) + stateRank st
decreasing_by all_goals (try cases unpackInsExt b) <;> (try cases unpackDelExt b) <;> simp [stateRank] <;> omega

/-- Pure right-snoc specification counterpart of `tbLoop`. -/
def tbSpec (q t : ByteArray) (dirMat : ByteArray)
    (hDirSize : dirMat.size = (q.size + 1) * (t.size + 1))
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size)
    (st : TBState) : Nat × Nat × Trace :=
  let b := dirMat[i * (t.size + 1) + j]'(by rw [hDirSize]; exact flat_idx_lt hi hj)
  match st with
  | .main =>
    match unpackHDir b with
    | .stop0 => (i, j, [])
    | .diag =>
      match i, j with
      | i' + 1, j' + 1 =>
        let qb := q[i']'(by omega)
        let tb := t[j']'(by omega)
        let op := if qb == tb then EditOp.eq else EditOp.diff
        let prev := tbSpec q t dirMat hDirSize i' (by omega) j' (by omega) .main
        (prev.1, prev.2.1, prev.2.2 ++ [op])
      | _, _ => (i, j, [])
    | .toIns =>
      tbSpec q t dirMat hDirSize i hi j hj .ins
    | .toDel =>
      tbSpec q t dirMat hDirSize i hi j hj .del
  | .ins =>
    match i with
    | 0 => (0, j, [])
    | i' + 1 =>
      let nextSt := if unpackInsExt b then TBState.ins else TBState.main
      let prev := tbSpec q t dirMat hDirSize i' (by omega) j hj nextSt
      (prev.1, prev.2.1, prev.2.2 ++ [.ins])
  | .del =>
    match j with
    | 0 => (i, 0, [])
    | j' + 1 =>
      let nextSt := if unpackDelExt b then TBState.del else TBState.main
      let prev := tbSpec q t dirMat hDirSize i hi j' (by omega) nextSt
      (prev.1, prev.2.1, prev.2.2 ++ [.del])
termination_by 2 * (i + j) + stateRank st
decreasing_by all_goals (try cases unpackInsExt b) <;> (try cases unpackDelExt b) <;> simp [stateRank] <;> omega

theorem tbLoop_eq_tbSpec (q t : ByteArray) (dirMat : ByteArray)
    (hDirSize : dirMat.size = (q.size + 1) * (t.size + 1))
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size)
    (st : TBState) (acc : Trace) :
    tbLoop q t dirMat hDirSize i hi j hj st acc =
      ((tbSpec q t dirMat hDirSize i hi j hj st).1,
       (tbSpec q t dirMat hDirSize i hi j hj st).2.1,
       (tbSpec q t dirMat hDirSize i hi j hj st).2.2 ++ acc) := by
  unfold tbLoop tbSpec
  dsimp only
  cases st with
  | main =>
    cases unpackHDir (dirMat[i * (t.size + 1) + j]'(by rw [hDirSize]; exact flat_idx_lt hi hj)) with
    | stop0 => simp
    | diag =>
      cases i with
      | zero => simp
      | succ i' =>
        cases j with
        | zero => simp
        | succ j' =>
          dsimp only
          rw [tbLoop_eq_tbSpec]
          simp [List.append_assoc]
    | toIns => exact tbLoop_eq_tbSpec q t dirMat hDirSize i hi j hj .ins acc
    | toDel => exact tbLoop_eq_tbSpec q t dirMat hDirSize i hi j hj .del acc
  | ins =>
    cases i with
    | zero => simp
    | succ i' =>
      dsimp only
      rw [tbLoop_eq_tbSpec]
      simp [List.append_assoc]
  | del =>
    cases j with
    | zero => simp
    | succ j' =>
      dsimp only
      rw [tbLoop_eq_tbSpec]
      simp [List.append_assoc]
termination_by 2 * (i + j) + stateRank st
decreasing_by all_goals (try split) <;> simp [stateRank] <;> omega

/-! ## Size Proofs for `outerNWDirLoop` and `outerSWDirLoop` -/

private theorem buildNWRow0DirLoop_size (m c : Nat) (hc : c ≤ m + 1)
    (dir : ByteArray) (hsz : dir.size = c) :
    (buildNWRow0DirLoop m c dir).size = m + 1 := by
  unfold buildNWRow0DirLoop
  split
  · exact buildNWRow0DirLoop_size m (c + 1) (by omega) _ (by rw [ByteArray.size_push]; omega)
  · omega
termination_by (m + 1) - c

private theorem buildNWInnerDir_size (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (t : ByteArray) (i j : Nat) (hj : j ≤ t.size)
    (diagH leftH leftDel : Int32) (dp : GotohVec t.size) (dir : ByteArray)
    (hsz : dir.size = (i + 1) * (t.size + 1) + (j + 1)) :
    (buildNWInnerDir sub32 openExt32 ext32 qByte t j diagH leftH leftDel dp dir).2.size =
      (i + 2) * (t.size + 1) := by
  unfold buildNWInnerDir
  split
  · exact buildNWInnerDir_size sub32 openExt32 ext32 qByte t i (j + 1) (by omega)
      _ _ _ _ _ (by rw [ByteArray.size_push]; omega)
  · dsimp only
    have hjeq : j = t.size := by omega
    subst hjeq
    have hmul : (i + 2) * (t.size + 1) = (i + 1) * (t.size + 1) + (t.size + 1) := by
      have : i + 2 = (i + 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    omega
termination_by t.size - j

private theorem outerNWDirLoop_size (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (q t : ByteArray) (i : Nat) (hi : i ≤ q.size)
    (dp : GotohVec t.size) (dir : ByteArray)
    (hsz : dir.size = (i + 1) * (t.size + 1)) :
    (outerNWDirLoop sub32 openExt32 ext32 q t i dp dir).2.size =
      (q.size + 1) * (t.size + 1) := by
  unfold outerNWDirLoop
  split
  · rename_i hi_lt
    have hstep_sz : (stepNWDirRow sub32 openExt32 ext32 (q[i]'hi_lt) t dp dir).2.size =
        (i + 2) * (t.size + 1) :=
      buildNWInnerDir_size sub32 openExt32 ext32 (q[i]'hi_lt) t i 0 (Nat.zero_le _)
        _ _ _ _ _ (by rw [ByteArray.size_push]; omega)
    exact outerNWDirLoop_size sub32 openExt32 ext32 q t (i + 1) (by omega) _ _ hstep_sz
  · dsimp only
    have hieq : i = q.size := by omega
    subst hieq; exact hsz
termination_by q.size - i

private theorem buildSWRow0DirLoop_size (e m c : Nat) (hc : c ≤ m + 1)
    (dir : ByteArray) (hsz : dir.size = c) :
    (buildSWRow0DirLoop e m c dir).size = m + 1 := by
  unfold buildSWRow0DirLoop
  split
  · exact buildSWRow0DirLoop_size e m (c + 1) (by omega) _ (by rw [ByteArray.size_push]; omega)
  · omega
termination_by (m + 1) - c

private theorem buildSWInnerDir_size (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (qByte : UInt8) (qIdx : Nat) (t : ByteArray) (j : Nat) (hj : j ≤ t.size)
    (diagH leftH leftDel : Int32) (dp : GotohVec t.size) (best : SWBest) (dir : ByteArray)
    (hsz : dir.size = (qIdx + 1) * (t.size + 1) + (j + 1)) :
    (buildSWInnerDir sub32 openExt32 ext32 qByte qIdx t j diagH leftH leftDel dp best dir).2.2.size =
      (qIdx + 2) * (t.size + 1) := by
  unfold buildSWInnerDir
  split
  · exact buildSWInnerDir_size sub32 openExt32 ext32 qByte qIdx t (j + 1) (by omega)
      _ _ _ _ _ _ (by rw [ByteArray.size_push]; omega)
  · dsimp only
    have hjeq : j = t.size := by omega
    subst hjeq
    have hmul : (qIdx + 2) * (t.size + 1) = (qIdx + 1) * (t.size + 1) + (t.size + 1) := by
      have : qIdx + 2 = (qIdx + 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    omega
termination_by t.size - j

private theorem outerSWDirLoop_size (sub32 : UInt8 → UInt8 → Int32) (openExt32 ext32 : Int32)
    (q t : ByteArray) (i : Nat) (hi : i ≤ q.size)
    (dp : GotohVec t.size) (best : SWBest) (dir : ByteArray)
    (hsz : dir.size = (i + 1) * (t.size + 1)) :
    (outerSWDirLoop sub32 openExt32 ext32 q t i dp best dir).2.size =
      (q.size + 1) * (t.size + 1) := by
  unfold outerSWDirLoop
  split
  · rename_i hi_lt
    have hstep_sz : (stepSWDirRow sub32 openExt32 ext32 (q[i]'hi_lt) i t dp best dir).2.2.size =
        (i + 2) * (t.size + 1) :=
      buildSWInnerDir_size sub32 openExt32 ext32 (q[i]'hi_lt) i t 0 (Nat.zero_le _)
        _ _ _ _ _ _ (by rw [ByteArray.size_push]; omega)
    exact outerSWDirLoop_size sub32 openExt32 ext32 q t (i + 1) (by omega) _ _ _ hstep_sz
  · dsimp only
    have hieq : i = q.size := by omega
    subst hieq; exact hsz
termination_by q.size - i

/-! ## Public Top-Level Layer 3 Traceback & Alignment Functions -/

/-- Verified result of global Gotoh (`NW`) alignment. -/
structure GlobalAlignResult where
  score : Int32
  cigar : String
  deriving DecidableEq, Repr, Inhabited

/-- Verified atomic-trace result of local Smith-Waterman-Gotoh (`SW`) alignment. -/
structure LocalAlignTrace where
  score  : Int32
  qStart : Nat
  qEnd   : Nat
  tStart : Nat
  tEnd   : Nat
  coreTr : Trace
  fullTr : Trace
  deriving DecidableEq, Repr, Inhabited

/-- Verified CIGAR result of local Smith-Waterman-Gotoh (`SW`) alignment. -/
structure LocalAlignResult where
  score  : Int32
  qStart : Nat
  qEnd   : Nat
  tStart : Nat
  tEnd   : Nat
  cigar  : String
  deriving DecidableEq, Repr, Inhabited

/-- Compute optimal global Gotoh score and verified atomic `Trace`. -/
def execGotohGlobalTrace (sm : SubModel32) (o e : Nat)
    (q t : @& ByteArray) (_hSafe : SafeGotohBound sm o e q.size t.size) : Int32 × Trace :=
  let openExt32 := Int32.ofInt (Int.ofNat (o + e))
  let ext32     := Int32.ofInt (Int.ofNat e)
  let dir0      := initNWDirRow q.size t.size
  have hdir0 : dir0.size = (0 + 1) * (t.size + 1) := by
    simpa [dir0, initNWDirRow] using buildNWRow0DirLoop_size t.size 0 (by omega)
      (ByteArray.emptyWithCapacity ((q.size + 1) * (t.size + 1))) rfl
  let res       := outerNWDirLoop sm.sub32 openExt32 ext32 q t 0 (initNWVec o e t.size) dir0
  have hDirSz   : res.2.size = (q.size + 1) * (t.size + 1) :=
    outerNWDirLoop_size sm.sub32 openExt32 ext32 q t 0 (Nat.zero_le _) _ dir0 hdir0
  have hlast    : 2 * t.size < res.1.val.size := by have := res.1.property; omega
  let score     := res.1.val[2 * t.size]'hlast
  let tb        := tbLoop q t res.2 hDirSz q.size (Nat.le_refl _) t.size (Nat.le_refl _) .main []
  (score, tb.2.2)

/-- Compute optimal global Gotoh score and verified Extended (`false`) or Classic `'M'` (`true`) CIGAR. -/
def execGotohGlobalAlign (sm : SubModel32) (o e : Nat)
    (q t : @& ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (classicCigar : Bool := false) : GlobalAlignResult :=
  let (score, tr) := execGotohGlobalTrace sm o e q t hSafe
  { score := score, cigar := traceToCigar tr classicCigar }

/-- Compute optimal local Smith-Waterman-Gotoh score, coordinates `[qStart, qEnd)`, `[tStart, tEnd)`,
    core trace, and `'S'`-wrapped full local trace. -/
def execGotohLocalTrace (sm : SubModel32) (o e : Nat)
    (q t : @& ByteArray) (_hSafe : SafeGotohBound sm o e q.size t.size) : LocalAlignTrace :=
  let openExt32 := Int32.ofInt (Int.ofNat (o + e))
  let ext32     := Int32.ofInt (Int.ofNat e)
  let dir0      := initSWDirRow e q.size t.size
  have hdir0 : dir0.size = (0 + 1) * (t.size + 1) := by
    simpa [dir0, initSWDirRow] using buildSWRow0DirLoop_size e t.size 0 (by omega)
      (ByteArray.emptyWithCapacity ((q.size + 1) * (t.size + 1))) rfl
  let res       := outerSWDirLoop sm.sub32 openExt32 ext32 q t 0
                     (initSWVec t.size) { score := 0, qEnd := 0, tEnd := 0 } dir0
  have hDirSz   : res.2.size = (q.size + 1) * (t.size + 1) :=
    outerSWDirLoop_size sm.sub32 openExt32 ext32 q t 0 (Nat.zero_le _) _ _ dir0 hdir0
  let best      := res.1
  if hbound : best.qEnd ≤ q.size ∧ best.tEnd ≤ t.size then
    let tb := tbLoop q t res.2 hDirSz best.qEnd hbound.1 best.tEnd hbound.2 .main []
    { score  := best.score
      qStart := tb.1
      qEnd   := best.qEnd
      tStart := tb.2.1
      tEnd   := best.tEnd
      coreTr := tb.2.2
      fullTr := wrapSoftClips q.size tb.1 best.qEnd tb.2.2 }
  else
    { score  := 0
      qStart := 0
      qEnd   := 0
      tStart := 0
      tEnd   := 0
      coreTr := []
      fullTr := wrapSoftClips q.size 0 0 [] }

/-- Compute optimal local Smith-Waterman-Gotoh score, coordinates, and RLE CIGAR
    (`includeSoftClip := true` emits SAM `'S'` clips; `classicCigar := true` folds `'='/'X'` to `'M'`). -/
def execGotohLocalAlign (sm : SubModel32) (o e : Nat)
    (q t : @& ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (classicCigar : Bool := false) (includeSoftClip : Bool := true) : LocalAlignResult :=
  let lt := execGotohLocalTrace sm o e q t hSafe
  let tr := if includeSoftClip then lt.fullTr else lt.coreTr
  { score  := lt.score
    qStart := lt.qStart
    qEnd   := lt.qEnd
    tStart := lt.tStart
    tEnd   := lt.tEnd
    cigar  := traceToCigar tr classicCigar }

/-! ## Unified Direction-Matrix Invariant & Traceback Soundness Proof -/

/-- Extract the `ScoreVal` corresponding to `st : TBState` from `c : GotohCell`. -/
def cellStateScore (c : GotohCell) : TBState → ScoreVal
  | .main => c.h
  | .ins  => c.ins
  | .del  => c.del

/-- Unified cell-wise direction specification parametric over `isNW` (`true` = NW, `false` = SW)
    and mathematical row function `rowFn` (`refNWRowAt` or `refSWRowAt`). -/
structure DirCellSpec (sm : SubModel32) (o e : Nat) (q t : ByteArray)
    (isNW : Bool) (rowFn : Nat → List GotohCell)
    (hlen : ∀ r, (rowFn r).length = t.size + 1)
    (r : Nat) (hr : r ≤ q.size) (c : Nat) (hc : c ≤ t.size) (b : UInt8) : Prop where
  hMain :
    match unpackHDir b with
    | .stop0 => (if isNW then r = 0 ∧ c = 0 else True) ∧
                ((rowFn r)[c]'(by rw [hlen r]; omega)).h = .val 0
    | .diag  => ∃ (r' c' : Nat) (hr' : r' < q.size) (hc' : c' < t.size),
                r = r' + 1 ∧ c = c' + 1 ∧
                ((rowFn r)[c]'(by rw [hlen r]; omega)).h =
                  ((rowFn r')[c']'(by rw [hlen r']; omega)).h.addInt (sm.toSubFn (q[r']'hr') (t[c']'hc'))
    | .toIns => ((rowFn r)[c]'(by rw [hlen r]; omega)).h =
                ((rowFn r)[c]'(by rw [hlen r]; omega)).ins
    | .toDel => ((rowFn r)[c]'(by rw [hlen r]; omega)).h =
                ((rowFn r)[c]'(by rw [hlen r]; omega)).del
  hIns : ∀ r' (_heq : r = r' + 1),
    if unpackInsExt b then
      ((rowFn r)[c]'(by rw [hlen r]; omega)).ins =
        ((rowFn r')[c]'(by rw [hlen r']; omega)).ins.subNat e
    else
      ((rowFn r)[c]'(by rw [hlen r]; omega)).ins =
        ((rowFn r')[c]'(by rw [hlen r']; omega)).h.subNat (o + e) ∧
      ((rowFn r')[c]'(by rw [hlen r']; omega)).h ≠
        ((rowFn r')[c]'(by rw [hlen r']; omega)).ins
  hDel : ∀ c' (_heq : c = c' + 1),
    if unpackDelExt b then
      ((rowFn r)[c]'(by rw [hlen r]; omega)).del =
        ((rowFn r)[c']'(by rw [hlen r]; omega)).del.subNat e
    else
      ((rowFn r)[c]'(by rw [hlen r]; omega)).del =
        ((rowFn r)[c']'(by rw [hlen r]; omega)).h.subNat (o + e) ∧
      ((rowFn r)[c']'(by rw [hlen r]; omega)).h ≠
        ((rowFn r)[c']'(by rw [hlen r]; omega)).del

private theorem scoreVal_max_cases (a b : ScoreVal) :
    ScoreVal.max a b = a ∨ ScoreVal.max a b = b := by
  cases a with
  | negInf => exact Or.inr rfl
  | val va =>
    cases b with
    | negInf => exact Or.inl rfl
    | val vb =>
      simp only [ScoreVal.max]
      by_cases h : va ≥ vb <;> simp [h]

/-- Key algebraic lemma: if `max (hSV - (o + e)) (gapSV - e) ≠ gapSV - e`, then OPEN strictly beat
    EXTEND, so `max = hSV - (o + e)` AND `hSV ≠ gapSV` (even when `o = 0`). -/
private theorem max_ne_ext_implies_open (o e : Nat) (hSV gapSV : ScoreVal)
    (hne : ScoreVal.max (hSV.subNat (o + e)) (gapSV.subNat e) ≠ gapSV.subNat e) :
    ScoreVal.max (hSV.subNat (o + e)) (gapSV.subNat e) = hSV.subNat (o + e) ∧ hSV ≠ gapSV := by
  refine ⟨?_, ?_⟩
  · rcases scoreVal_max_cases (hSV.subNat (o + e)) (gapSV.subNat e) with h1 | h2
    · exact h1
    · exact False.elim (hne h2)
  · intro heq
    rw [heq] at hne
    cases gapSV with
    | negInf => exact hne rfl
    | val vg =>
      simp only [ScoreVal.subNat, ScoreVal.max] at hne
      by_cases hcmp : vg - Int.ofNat (o + e) ≥ vg - Int.ofNat e
      · have heq_val : vg - Int.ofNat (o + e) = vg - Int.ofNat e := by
          simp only [Int.ofNat_eq_natCast] at hcmp ⊢; omega
        simp only [hcmp, ↓reduceIte] at hne
        exact hne (congrArg ScoreVal.val heq_val)
      · simp only [hcmp, ↓reduceIte] at hne
        exact hne rfl

private theorem max3_fallthrough {mSV iSV dSV : ScoreVal}
    (hm : ScoreVal.max mSV (ScoreVal.max iSV dSV) ≠ mSV)
    (hi : ScoreVal.max mSV (ScoreVal.max iSV dSV) ≠ iSV) :
    ScoreVal.max mSV (ScoreVal.max iSV dSV) = dSV := by
  rcases scoreVal_max_cases mSV (ScoreVal.max iSV dSV) with h1 | h1
  · exact False.elim (hm h1)
  · rcases scoreVal_max_cases iSV dSV with h2 | h2
    · exact False.elim (hi (h1.trans h2))
    · exact h1.trans h2

private theorem max4_fallthrough {zSV mSV iSV dSV : ScoreVal}
    (hz : ScoreVal.max zSV (ScoreVal.max mSV (ScoreVal.max iSV dSV)) ≠ zSV)
    (hm : ScoreVal.max zSV (ScoreVal.max mSV (ScoreVal.max iSV dSV)) ≠ mSV)
    (hi : ScoreVal.max zSV (ScoreVal.max mSV (ScoreVal.max iSV dSV)) ≠ iSV) :
    ScoreVal.max zSV (ScoreVal.max mSV (ScoreVal.max iSV dSV)) = dSV := by
  rcases scoreVal_max_cases zSV (ScoreVal.max mSV (ScoreVal.max iSV dSV)) with h0 | h0
  · exact False.elim (hz h0)
  · rw [h0] at hm hi ⊢
    exact max3_fallthrough hm hi

private theorem subslice_snoc_byte (b : ByteArray) (s eIdx : Nat)
    (hs : s ≤ eIdx) (he : eIdx < b.size) :
    subslice (bytesToList b) s (eIdx + 1) = subslice (bytesToList b) s eIdx ++ [b[eIdx]'he] := by
  have heq : ∀ (xs : List UInt8) (st sp : Nat), subslice xs st sp = (xs.take sp).drop st := by
    intro xs st sp; unfold subslice; rw [List.drop_take]
  rw [heq, heq, take_succ_bytes b eIdx he]
  have htl : ((bytesToList b).take eIdx).length = eIdx :=
    List.length_take_of_le (by rw [bytesToList_length]; omega)
  rw [List.drop_append_of_le_length (by omega)]

/-- **Unified 3-State Traceback Soundness & Exact Score Theorem** (covers both `NW` and `SW`). -/
private theorem tbSpec_sound (sm : SubModel32) (o e : Nat) (q t : ByteArray)
    (dirMat : ByteArray) (hDirSize : dirMat.size = (q.size + 1) * (t.size + 1))
    (isNW : Bool) (rowFn : Nat → List GotohCell)
    (hlen : ∀ r, (rowFn r).length = t.size + 1)
    (hRow0Ins : ∀ c (hc : c ≤ t.size), ((rowFn 0)[c]'(by rw [hlen 0]; omega)).ins = .negInf)
    (hCol0Del : ∀ r (_hr : r ≤ q.size), ((rowFn r)[0]'(by rw [hlen r]; omega)).del = .negInf)
    (hDirSpec : ∀ r (hr : r ≤ q.size) c (hc : c ≤ t.size),
      DirCellSpec sm o e q t isNW rowFn hlen r hr c hc
        (dirMat[r * (t.size + 1) + c]'(by rw [hDirSize]; exact flat_idx_lt hr hc)))
    (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size)
    (st : TBState) (v : Int)
    (hScore : cellStateScore ((rowFn i)[j]'(by rw [hlen i]; omega)) st = .val v) :
    (tbSpec q t dirMat hDirSize i hi j hj st).1 ≤ i ∧
    (tbSpec q t dirMat hDirSize i hi j hj st).2.1 ≤ j ∧
    (if isNW then
      (tbSpec q t dirMat hDirSize i hi j hj st).1 = 0 ∧
      (tbSpec q t dirMat hDirSize i hi j hj st).2.1 = 0
     else True) ∧
    ValidGlobalTrace
      (subslice (bytesToList q) (tbSpec q t dirMat hDirSize i hi j hj st).1 i)
      (subslice (bytesToList t) (tbSpec q t dirMat hDirSize i hi j hj st).2.1 j)
      (tbSpec q t dirMat hDirSize i hi j hj st).2.2 ∧
    traceAffineScore sm.toSubFn o e
      (subslice (bytesToList q) (tbSpec q t dirMat hDirSize i hi j hj st).1 i)
      (subslice (bytesToList t) (tbSpec q t dirMat hDirSize i hi j hj st).2.1 j)
      (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = v ∧
    (match st with
     | .ins  => endsWithOp .ins (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = true
     | .del  => endsWithOp .del (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = true
     | .main =>
       (((rowFn i)[j]'(by rw [hlen i]; omega)).h ≠ ((rowFn i)[j]'(by rw [hlen i]; omega)).ins →
         endsWithOp .ins (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = false) ∧
       (((rowFn i)[j]'(by rw [hlen i]; omega)).h ≠ ((rowFn i)[j]'(by rw [hlen i]; omega)).del →
         endsWithOp .del (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = false)) := by
  have hfuel : ∀ (fuel : Nat) (i : Nat) (hi : i ≤ q.size) (j : Nat) (hj : j ≤ t.size)
      (st : TBState) (_hmeas : 2 * (i + j) + stateRank st < fuel)
      (v : Int) (hScore : cellStateScore ((rowFn i)[j]'(by rw [hlen i]; omega)) st = .val v),
      (tbSpec q t dirMat hDirSize i hi j hj st).1 ≤ i ∧
      (tbSpec q t dirMat hDirSize i hi j hj st).2.1 ≤ j ∧
      (if isNW then
        (tbSpec q t dirMat hDirSize i hi j hj st).1 = 0 ∧
        (tbSpec q t dirMat hDirSize i hi j hj st).2.1 = 0
       else True) ∧
      ValidGlobalTrace
        (subslice (bytesToList q) (tbSpec q t dirMat hDirSize i hi j hj st).1 i)
        (subslice (bytesToList t) (tbSpec q t dirMat hDirSize i hi j hj st).2.1 j)
        (tbSpec q t dirMat hDirSize i hi j hj st).2.2 ∧
      traceAffineScore sm.toSubFn o e
        (subslice (bytesToList q) (tbSpec q t dirMat hDirSize i hi j hj st).1 i)
        (subslice (bytesToList t) (tbSpec q t dirMat hDirSize i hi j hj st).2.1 j)
        (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = v ∧
      (match st with
       | .ins  => endsWithOp .ins (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = true
       | .del  => endsWithOp .del (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = true
       | .main =>
         (((rowFn i)[j]'(by rw [hlen i]; omega)).h ≠ ((rowFn i)[j]'(by rw [hlen i]; omega)).ins →
           endsWithOp .ins (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = false) ∧
         (((rowFn i)[j]'(by rw [hlen i]; omega)).h ≠ ((rowFn i)[j]'(by rw [hlen i]; omega)).del →
           endsWithOp .del (tbSpec q t dirMat hDirSize i hi j hj st).2.2 = false)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro i _ j _ st hmeas
      omega
    | succ fuel ih =>
      intro i hi j hj st hmeas v hScore
      have hcell_spec := hDirSpec i hi j hj
      let b := dirMat[i * (t.size + 1) + j]'(by rw [hDirSize]; exact flat_idx_lt hi hj)
      unfold tbSpec
      dsimp only
      cases st with
      | main =>
        simp only [stateRank] at hmeas
        simp only [cellStateScore] at hScore
        have hM := hcell_spec.hMain
        cases hhd : unpackHDir b with
        | stop0 =>
          rw [hhd] at hM
          have hv0 : v = 0 := by rw [hM.2] at hScore; injection hScore with hv; exact hv.symm
          subst hv0
          refine ⟨Nat.le_refl i, Nat.le_refl j, hM.1, ?_, ?_, ⟨fun _ => rfl, fun _ => rfl⟩⟩
          · simpa using ValidGlobalTrace.nil
          · simp [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux]
        | diag =>
          rw [hhd] at hM
          rcases hM with ⟨i', j', hi', hj', rfl, rfl, hdiag_eq⟩
          dsimp only
          rw [hdiag_eq] at hScore
          cases hd_prev : ((rowFn i')[j']'(by rw [hlen i']; omega)).h with
          | negInf => rw [hd_prev] at hScore; cases hScore
          | val vd =>
            rw [hd_prev] at hScore
            simp only [ScoreVal.addInt, ScoreVal.val.injEq] at hScore
            rcases ih i' (by omega) j' (by omega) .main (by simp [stateRank]; omega) vd hd_prev with
              ⟨hq0, ht0, hnw0, hv0, hs0, _⟩
            rw [subslice_snoc_byte q _ i' hq0 hi', subslice_snoc_byte t _ j' ht0 hj']
            let op := if q[i']'hi' == t[j']'hj' then EditOp.eq else EditOp.diff
            have hop_valid : ValidGlobalTrace [q[i']'hi'] [t[j']'hj'] [op] ∧ (op = .eq ∨ op = .diff) := by
              by_cases hxy : q[i']'hi' = t[j']'hj'
              · have hop_e : op = .eq := by simp [op, hxy]
                rw [hop_e]
                exact ⟨ValidGlobalTrace.eq hxy .nil, Or.inl rfl⟩
              · have hbf : (q[i']'hi' == t[j']'hj') = false := beq_false_of_ne hxy
                have hop_d : op = .diff := by simp [op, hbf]
                rw [hop_d]
                exact ⟨ValidGlobalTrace.diff hxy .nil, Or.inr rfl⟩
            refine ⟨by omega, by omega, hnw0, hv0.append hop_valid.1, ?_, ?_⟩
            · rw [traceAffineScore_snoc_diag sm.toSubFn o e hv0 _ _ op hop_valid.2, hs0, hScore]
            · exact ⟨fun _ => by rw [endsWithOp_snoc]; cases (q[i']'hi' == t[j']'hj') <;> rfl,
                     fun _ => by rw [endsWithOp_snoc]; cases (q[i']'hi' == t[j']'hj') <;> rfl⟩
        | toIns =>
          rw [hhd] at hM
          have hScoreIns : cellStateScore ((rowFn i)[j]'(by rw [hlen i]; omega)) .ins = .val v := by
            simp only [cellStateScore]; rw [← hM]; exact hScore
          rcases ih i hi j hj .ins (by simp [stateRank]; omega) v hScoreIns with
            ⟨hq0, ht0, hnw0, hv0, hs0, hendI⟩
          refine ⟨hq0, ht0, hnw0, hv0, hs0, ⟨fun hne => False.elim (hne hM), ?_⟩⟩
          intro _
          unfold endsWithOp at hendI ⊢
          cases hgl : (tbSpec q t dirMat hDirSize i hi j hj .ins).2.2.getLast? with
          | none => simp [hgl] at hendI
          | some last =>
            rw [hgl] at hendI
            have hl : last = .ins := beq_iff_eq.mp hendI
            subst hl; rfl
        | toDel =>
          rw [hhd] at hM
          have hScoreDel : cellStateScore ((rowFn i)[j]'(by rw [hlen i]; omega)) .del = .val v := by
            simp only [cellStateScore]; rw [← hM]; exact hScore
          rcases ih i hi j hj .del (by simp [stateRank]; omega) v hScoreDel with
            ⟨hq0, ht0, hnw0, hv0, hs0, hendD⟩
          refine ⟨hq0, ht0, hnw0, hv0, hs0, ⟨?_, fun hne => False.elim (hne hM)⟩⟩
          intro _
          unfold endsWithOp at hendD ⊢
          cases hgl : (tbSpec q t dirMat hDirSize i hi j hj .del).2.2.getLast? with
          | none => simp [hgl] at hendD
          | some last =>
            rw [hgl] at hendD
            have hl : last = .del := beq_iff_eq.mp hendD
            subst hl; rfl
      | ins =>
        simp only [stateRank] at hmeas
        simp only [cellStateScore] at hScore
        cases i with
        | zero =>
          rw [hRow0Ins j hj] at hScore; cases hScore
        | succ i' =>
          dsimp only
          have hI := hcell_spec.hIns i' rfl
          by_cases hext : unpackInsExt (dirMat[(i' + 1) * (t.size + 1) + j]'(by rw [hDirSize]; exact flat_idx_lt hi hj)) = true
          · simp only [hext, ↓reduceIte] at hI ⊢
            rw [hI] at hScore
            cases hi_prev : ((rowFn i')[j]'(by rw [hlen i']; omega)).ins with
            | negInf => rw [hi_prev] at hScore; cases hScore
            | val vi =>
              rw [hi_prev] at hScore
              simp only [ScoreVal.subNat, ScoreVal.val.injEq] at hScore
              rcases ih i' (by omega) j hj .ins (by simp [stateRank]; omega) vi hi_prev with
                ⟨hq0, ht0, hnw0, hv0, hs0, hendI⟩
              rw [subslice_snoc_byte q _ i' hq0 (by omega)]
              have hv_ins := hv0.append (.ins (x := q[i']'(by omega)) .nil)
              simp only [List.append_nil] at hv_ins
              refine ⟨by omega, ht0, hnw0, hv_ins, ?_, by simp [endsWithOp_snoc]⟩
              rw [traceAffineScore_snoc_ins sm.toSubFn o e hv0 (q[i']'(by omega)), hendI, hs0]
              simp only [↓reduceIte, hScore]
          · have hext_f : unpackInsExt (dirMat[(i' + 1) * (t.size + 1) + j]'(by rw [hDirSize]; exact flat_idx_lt hi hj)) = false := Bool.eq_false_iff.mpr hext
            simp only [hext_f, Bool.false_eq_true, ↓reduceIte] at hI ⊢
            rcases hI with ⟨hI_eq, hne_hi⟩
            rw [hI_eq] at hScore
            cases hh_prev : ((rowFn i')[j]'(by rw [hlen i']; omega)).h with
            | negInf => rw [hh_prev] at hScore; cases hScore
            | val vh =>
              rw [hh_prev] at hScore
              simp only [ScoreVal.subNat, ScoreVal.val.injEq] at hScore
              rcases ih i' (by omega) j hj .main (by simp [stateRank]; omega) vh hh_prev with
                ⟨hq0, ht0, hnw0, hv0, hs0, hnoIns, _⟩
              rw [subslice_snoc_byte q _ i' hq0 (by omega)]
              have hv_ins := hv0.append (.ins (x := q[i']'(by omega)) .nil)
              simp only [List.append_nil] at hv_ins
              refine ⟨by omega, ht0, hnw0, hv_ins, ?_, by simp [endsWithOp_snoc]⟩
              rw [traceAffineScore_snoc_ins sm.toSubFn o e hv0 (q[i']'(by omega)), hnoIns hne_hi, hs0]
              simp only [Bool.false_eq_true, ↓reduceIte, hScore]
      | del =>
        simp only [stateRank] at hmeas
        simp only [cellStateScore] at hScore
        cases j with
        | zero =>
          rw [hCol0Del i hi] at hScore; cases hScore
        | succ j' =>
          dsimp only
          have hD := hcell_spec.hDel j' rfl
          by_cases hext : unpackDelExt (dirMat[i * (t.size + 1) + (j' + 1)]'(by rw [hDirSize]; exact flat_idx_lt hi hj)) = true
          · simp only [hext, ↓reduceIte] at hD ⊢
            rw [hD] at hScore
            cases hd_prev : ((rowFn i)[j']'(by rw [hlen i]; omega)).del with
            | negInf => rw [hd_prev] at hScore; cases hScore
            | val vd =>
              rw [hd_prev] at hScore
              simp only [ScoreVal.subNat, ScoreVal.val.injEq] at hScore
              rcases ih i hi j' (by omega) .del (by simp [stateRank]; omega) vd hd_prev with
                ⟨hq0, ht0, hnw0, hv0, hs0, hendD⟩
              rw [subslice_snoc_byte t _ j' ht0 (by omega)]
              have hv_del := hv0.append (.del (y := t[j']'(by omega)) .nil)
              simp only [List.append_nil] at hv_del
              refine ⟨hq0, by omega, hnw0, hv_del, ?_, by simp [endsWithOp_snoc]⟩
              rw [traceAffineScore_snoc_del sm.toSubFn o e hv0 (t[j']'(by omega)), hendD, hs0]
              simp only [↓reduceIte, hScore]
          · have hext_f : unpackDelExt (dirMat[i * (t.size + 1) + (j' + 1)]'(by rw [hDirSize]; exact flat_idx_lt hi hj)) = false := Bool.eq_false_iff.mpr hext
            simp only [hext_f, Bool.false_eq_true, ↓reduceIte] at hD ⊢
            rcases hD with ⟨hD_eq, hne_hd⟩
            rw [hD_eq] at hScore
            cases hh_prev : ((rowFn i)[j']'(by rw [hlen i]; omega)).h with
            | negInf => rw [hh_prev] at hScore; cases hScore
            | val vh =>
              rw [hh_prev] at hScore
              simp only [ScoreVal.subNat, ScoreVal.val.injEq] at hScore
              rcases ih i hi j' (by omega) .main (by simp [stateRank]; omega) vh hh_prev with
                ⟨hq0, ht0, hnw0, hv0, hs0, _, hnoDel⟩
              rw [subslice_snoc_byte t _ j' ht0 (by omega)]
              have hv_del := hv0.append (.del (y := t[j']'(by omega)) .nil)
              simp only [List.append_nil] at hv_del
              refine ⟨hq0, by omega, hnw0, hv_del, ?_, by simp [endsWithOp_snoc]⟩
              rw [traceAffineScore_snoc_del sm.toSubFn o e hv0 (t[j']'(by omega)), hnoDel hne_hd, hs0]
              simp only [Bool.false_eq_true, ↓reduceIte, hScore]
  cases st <;> exact hfuel (2 * (i + j) + 2) i hi j hj _ (by simp [stateRank]) v hScore

/-! ## Forward Direction-Matrix Invariant Proofs (`NW` & `SW`) -/

private theorem nwRow0_dir_spec (sm : SubModel32) (o e : Nat) (q t : ByteArray) :
    (initNWDirRow q.size t.size).size = 1 * (t.size + 1) ∧
    ∀ c (hc : c ≤ t.size) (hidx : 0 * (t.size + 1) + c < (initNWDirRow q.size t.size).size),
      DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
        (refNWRowAt_len sm.toSubFn o e q t) 0 (Nat.zero_le _) c hc
        ((initNWDirRow q.size t.size)[0 * (t.size + 1) + c]'hidx) := by
  have hloop : ∀ (c : Nat) (hc : c ≤ t.size + 1) (dir : ByteArray) (hsz : dir.size = c)
      (hprev : ∀ k (hk : k < c),
        DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
          (refNWRowAt_len sm.toSubFn o e q t) 0 (Nat.zero_le _) k (by omega)
          (dir[k]'(by omega))),
      (buildNWRow0DirLoop t.size c dir).size = t.size + 1 ∧
      ∀ k (hk : k ≤ t.size) (hidx : k < (buildNWRow0DirLoop t.size c dir).size),
        DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
          (refNWRowAt_len sm.toSubFn o e q t) 0 (Nat.zero_le _) k hk
          ((buildNWRow0DirLoop t.size c dir)[k]'hidx) := by
    intro c hc dir hsz hprev
    induction hrem : (t.size + 1) - c generalizing c dir with
    | zero =>
      have hce : c = t.size + 1 := by omega
      subst hce
      unfold buildNWRow0DirLoop
      have hnle : ¬(t.size + 1 ≤ t.size) := by omega
      simp only [hnle, ↓reduceDIte]
      exact ⟨hsz, fun k hk _ => hprev k (by omega)⟩
    | succ rem ih =>
      have hcle : c ≤ t.size := by omega
      unfold buildNWRow0DirLoop
      simp only [hcle, ↓reduceDIte]
      let b := if c == 0 then packDir .stop0 false false
               else if c == 1 then packDir .toDel false false
               else packDir .toDel false true
      have hcur_spec : DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
          (refNWRowAt_len sm.toSubFn o e q t) 0 (Nat.zero_le _) c hcle b := by
        cases c with
        | zero =>
          have hb0 : b = packDir .stop0 false false := rfl
          rw [hb0]
          refine ⟨?_, fun _ h => by omega, fun _ h => by omega⟩
          simp only [unpackHDir_pack, ↓reduceIte, refNWRowAt_zero]
          rw [nwInitRow_getElem o e t.size 0 (by omega)]
          simp
        | succ c' =>
          cases c' with
          | zero =>
            have hb1 : b = packDir .toDel false false := rfl
            rw [hb1]
            refine ⟨?_, fun _ h => by omega, ?_⟩
            · simp only [unpackHDir_pack, refNWRowAt_zero]
              rw [nwInitRow_getElem o e t.size 1 (by omega)]; rfl
            · intro c0 hc0
              have hc0z : c0 = 0 := by omega
              subst hc0z
              simp only [unpackDelExt_pack, Bool.false_eq_true, ↓reduceIte, refNWRowAt_zero]
              rw [nwInitRow_getElem o e t.size 1 (by omega), nwInitRow_getElem o e t.size 0 (by omega)]
              simp [ScoreVal.subNat]
          | succ c'' =>
            have hne0 : (c'' + 2 == 0) = false := beq_false_of_ne (by omega)
            have hne1 : (c'' + 2 == 1) = false := beq_false_of_ne (by omega)
            have hb2 : b = packDir .toDel false true := by simp [b, hne0, hne1]
            rw [hb2]
            refine ⟨?_, fun _ h => by omega, ?_⟩
            · simp only [unpackHDir_pack, refNWRowAt_zero]
              rw [nwInitRow_getElem o e t.size (c'' + 2) (by omega)]
              simp [hne0]
            · intro c0 hc0
              have hc0e : c0 = c'' + 1 := by omega
              subst hc0e
              simp only [unpackDelExt_pack, ↓reduceIte, refNWRowAt_zero]
              rw [nwInitRow_getElem o e t.size (c'' + 2) (by omega),
                  nwInitRow_getElem o e t.size (c'' + 1) (by omega)]
              have hne_c1 : (c'' + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [hne0, hne_c1, Bool.false_eq_true, ↓reduceIte, ScoreVal.subNat,
                         Int.ofNat_eq_natCast]
              congr 1
              have : e * (c'' + 2) = e * (c'' + 1) + e := by rw [Nat.mul_succ]
              omega
      apply ih (c + 1) (by omega) (dir.push b) (by rw [ByteArray.size_push]; omega)
      · intro k hk
        by_cases hkc : k = c
        · subst hkc
          have hpeq : (dir.push b)[k]'(by rw [ByteArray.size_push]; omega) = b := by
            simpa [hsz] using ba_push_eq dir b
          rw [hpeq]; exact hcur_spec
        · have hplt : (dir.push b)[k]'(by rw [ByteArray.size_push]; omega) = dir[k]'(by omega) :=
            ba_push_lt dir b k (by omega)
          rw [hplt]; exact hprev k (by omega)
      · omega
  rcases hloop 0 (by omega) (ByteArray.emptyWithCapacity ((q.size + 1) * (t.size + 1))) rfl
      (fun _ hk => by omega) with ⟨hszF, hspecF⟩
  refine ⟨by simpa [initNWDirRow] using hszF, ?_⟩
  intro c hc hidx
  simpa [initNWDirRow] using hspecF c hc (by simpa [initNWDirRow] using hidx)

private theorem swRow0_dir_spec (sm : SubModel32) (o e : Nat) (q t : ByteArray) :
    (initSWDirRow e q.size t.size).size = 1 * (t.size + 1) ∧
    ∀ c (hc : c ≤ t.size) (hidx : 0 * (t.size + 1) + c < (initSWDirRow e q.size t.size).size),
      DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
        (refSWRowAt_len sm.toSubFn o e q t) 0 (Nat.zero_le _) c hc
        ((initSWDirRow e q.size t.size)[0 * (t.size + 1) + c]'hidx) := by
  have hloop : ∀ (c : Nat) (hc : c ≤ t.size + 1) (dir : ByteArray) (hsz : dir.size = c)
      (hprev : ∀ k (hk : k < c),
        DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
          (refSWRowAt_len sm.toSubFn o e q t) 0 (Nat.zero_le _) k (by omega)
          (dir[k]'(by omega))),
      (buildSWRow0DirLoop e t.size c dir).size = t.size + 1 ∧
      ∀ k (hk : k ≤ t.size) (hidx : k < (buildSWRow0DirLoop e t.size c dir).size),
        DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
          (refSWRowAt_len sm.toSubFn o e q t) 0 (Nat.zero_le _) k hk
          ((buildSWRow0DirLoop e t.size c dir)[k]'hidx) := by
    intro c hc dir hsz hprev
    induction hrem : (t.size + 1) - c generalizing c dir with
    | zero =>
      have hce : c = t.size + 1 := by omega
      subst hce
      unfold buildSWRow0DirLoop
      have hnle : ¬(t.size + 1 ≤ t.size) := by omega
      simp only [hnle, ↓reduceDIte]
      exact ⟨hsz, fun k hk _ => hprev k (by omega)⟩
    | succ rem ih =>
      have hcle : c ≤ t.size := by omega
      unfold buildSWRow0DirLoop
      simp only [hcle, ↓reduceDIte]
      let delExt := if c ≥ 2 then e == 0 else false
      let b := packDir .stop0 false delExt
      have hcur_spec : DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
          (refSWRowAt_len sm.toSubFn o e q t) 0 (Nat.zero_le _) c hcle b := by
        refine ⟨?_, fun _ h => by omega, ?_⟩
        · simp only [b, unpackHDir_pack, Bool.false_eq_true, ↓reduceIte, refSWRowAt_zero, true_and]
          rw [swInitRow_getElem o e t.size c (by omega)]
          by_cases hc0 : c == 0 <;> simp [hc0]
        · intro c' hc_eq
          cases c with
          | zero => omega
          | succ c0 =>
            have hc'_eq : c' = c0 := by omega
            subst c'
            cases c0 with
            | zero =>
              have hb1 : b = packDir .stop0 false false := rfl
              rw [hb1]
              simp only [unpackDelExt_pack, Bool.false_eq_true, ↓reduceIte, refSWRowAt_zero]
              rw [swInitRow_getElem o e t.size 1 (by omega), swInitRow_getElem o e t.size 0 (by omega)]
              simp [ScoreVal.subNat]
            | succ c'' =>
              have hb2 : b = packDir .stop0 false (e == 0) := by
                have hge2 : c'' + 2 ≥ 2 := by omega
                simp [b, delExt, hge2]
              rw [hb2]
              simp only [unpackDelExt_pack, refSWRowAt_zero]
              rw [swInitRow_getElem o e t.size (c'' + 2) (by omega),
                  swInitRow_getElem o e t.size (c'' + 1) (by omega)]
              have hne2 : (c'' + 2 == 0) = false := beq_false_of_ne (by omega)
              have hne1 : (c'' + 1 == 0) = false := beq_false_of_ne (by omega)
              simp only [hne2, hne1, Bool.false_eq_true, ↓reduceIte]
              by_cases he0 : e == 0
              · have he_z : e = 0 := beq_iff_eq.mp he0
                subst he_z
                simp [ScoreVal.subNat]
              · simp only [he0, Bool.false_eq_true, ↓reduceIte, ScoreVal.subNat, Int.zero_sub,
                           ne_eq, ScoreVal.val.injEq, Int.ofNat_eq_natCast]
                have he_nz : e ≠ 0 := fun hz => he0 (beq_iff_eq.mpr hz)
                exact ⟨trivial, by omega⟩
      apply ih (c + 1) (by omega) (dir.push b) (by rw [ByteArray.size_push]; omega)
      · intro k hk
        by_cases hkc : k = c
        · subst hkc
          have hpeq : (dir.push b)[k]'(by rw [ByteArray.size_push]; omega) = b := by
            simpa [hsz] using ba_push_eq dir b
          rw [hpeq]; exact hcur_spec
        · have hplt : (dir.push b)[k]'(by rw [ByteArray.size_push]; omega) = dir[k]'(by omega) :=
            ba_push_lt dir b k (by omega)
          rw [hplt]; exact hprev k (by omega)
      · omega
  rcases hloop 0 (by omega) (ByteArray.emptyWithCapacity ((q.size + 1) * (t.size + 1))) rfl
      (fun _ hk => by omega) with ⟨hszF, hspecF⟩
  refine ⟨by simpa [initSWDirRow] using hszF, ?_⟩
  intro c hc hidx
  simpa [initSWDirRow] using hspecF c hc (by simpa [initSWDirRow] using hidx)

private theorem buildNWInnerDir_spec (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i < q.size)
    (j : Nat) (hj : j ≤ t.size)
    (diagH leftH leftDel : Int32) (dp : GotohVec t.size) (dir : ByteArray)
    (hsz : dir.size = (i + 1) * (t.size + 1) + (j + 1))
    (hdiag : diagH = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h)
    (hleftH : leftH = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).h)
    (hleftD : leftDel = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).del)
    (hpref : ∀ k (hk : k ≤ j),
      dp.val[2 * k]'(by have := dp.property; omega) =
        encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refNWRowAt_len]; omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) =
        encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refNWRowAt_len]; omega)).ins)
    (hsuff : ∀ k (_hk1 : j < k) (hk2 : k ≤ t.size),
      dp.val[2 * k]'(by have := dp.property; omega) =
        encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[k]'(by rw [refNWRowAt_len]; omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) =
        encodeScoreVal ((refNWRowAt sm.toSubFn o e q t i)[k]'(by rw [refNWRowAt_len]; omega)).ins)
    (hdirPrev : ∀ r (hr : r ≤ i + 1) c (hc : c ≤ t.size)
      (hidx : r * (t.size + 1) + c < dir.size),
        DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
          (refNWRowAt_len sm.toSubFn o e q t) r (by omega) c hc
          (dir[r * (t.size + 1) + c]'hidx)) :
    GotohVecMatches t.size
      (buildNWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) t j diagH leftH leftDel dp dir).1
      (refNWRowAt sm.toSubFn o e q t (i + 1)) ∧
    (buildNWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) t j diagH leftH leftDel dp dir).2.size =
      (i + 2) * (t.size + 1) ∧
    ∀ r (hr : r ≤ i + 1) c (hc : c ≤ t.size)
      (hidx : r * (t.size + 1) + c <
        (buildNWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) t j diagH leftH leftDel dp dir).2.size),
      DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
        (refNWRowAt_len sm.toSubFn o e q t) r (by omega) c hc
        ((buildNWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) t j diagH leftH leftDel dp dir).2[r * (t.size + 1) + c]'hidx) := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, hmLim⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  induction hrem : t.size - j generalizing j diagH leftH leftDel dp dir with
  | zero =>
    have hjeq : j = t.size := by omega
    subst j
    unfold buildNWInnerDir
    have hnlt : ¬(t.size < t.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    have hmul : (i + 2) * (t.size + 1) = (i + 1) * (t.size + 1) + (t.size + 1) := by
      have : i + 2 = (i + 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    exact ⟨⟨refNWRowAt_len sm.toSubFn o e q t (i + 1), hpref⟩, by omega,
           fun r hr c hc hidx => hdirPrev r hr c hc hidx⟩
  | succ rem ih =>
    have hj_lt : j < t.size := by omega
    unfold buildNWInnerDir
    simp only [hj_lt, ↓reduceDIte]
    have hup := hsuff (j + 1) (by omega) (by omega)
    have hdB_raw := refNWRowAt_bounded sm o e q t i (by omega) j hj
    have huB_raw := refNWRowAt_bounded sm o e q t i (by omega) (j + 1) (by omega)
    have hlB_raw := refNWRowAt_bounded sm o e q t (i + 1) (by omega) j hj
    have hSafe_next : (i + 1 + (j + 1) + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
      unfold SafeGotohBound at hSafe
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have hSafe_u : (i + (j + 1) + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_next
    have hSafe_d : (i + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_u
    have hSafe_l : (i + 1 + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_next
    have hdB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_d hdB_raw.1, svBounded_mono hSafe_d hdB_raw.2.1, svBounded_mono hSafe_d hdB_raw.2.2⟩
    have huB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_u huB_raw.1, svBounded_mono hSafe_u huB_raw.2.1, svBounded_mono hSafe_u huB_raw.2.2⟩
    have hlB : CellBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_l hlB_raw.1, svBounded_mono hSafe_l hlB_raw.2.1, svBounded_mono hSafe_l hlB_raw.2.2⟩
    have hmResB : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))) :=
      svBounded_mono (by omega) (svBounded_addInt hdB.1 (Nat.le_trans (sm.hBound _ _) hmLim))
    have hi1B : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)).h.subNat (o + e)) :=
      svBounded_mono (by omega) (svBounded_subNat (p := o + e) huB.1)
    have hi2B : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)).ins.subNat e) :=
      svBounded_mono (by omega) (svBounded_subNat (p := e) huB.2.1)
    have hd1B : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).h.subNat (o + e)) :=
      svBounded_mono (by omega) (svBounded_subNat (p := o + e) hlB.1)
    have hd2B : ScoreValBounded 1073741822
        (((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).del.subNat e) :=
      svBounded_mono (by omega) (svBounded_subNat (p := e) hlB.2.2)
    rcases nw_cell32_step_exact sm o e openExt32 ext32 hOE hE hoLim heLim hmLim
        (q[i]'hi) (t[j]'hj_lt) _ _ _ hdB huB hlB hmResB hi1B hi2B hd1B hd2B with
      ⟨hm_eq, hi_eq, hd_eq, hh_eq⟩
    have hrec_cell : (refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega) =
        let dCell  := (refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)
        let uCell  := (refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)
        let lCell  := (refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)
        let mVal   := dCell.h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))
        let insVal := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
        let delVal := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
        let hVal   := ScoreVal.max mVal (ScoreVal.max insVal delVal)
        { h := hVal, ins := insVal, del := delVal } := by
      have hprevL' : (refNWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 :=
        (refNWRowAt_optimal sm.toSubFn o e q t i).hlen
      have hstep := nwStepRow_getElem_succ sm.toSubFn o e (q[i]'hi) (bytesToList t)
        (refNWRowAt sm.toSubFn o e q t i) hprevL' j (by rw [bytesToList_length]; exact hj_lt)
      have ht_get : (bytesToList t)[j]'(by rw [bytesToList_length]; exact hj_lt) = t[j]'hj_lt :=
        getElem_bytesToList t j hj_lt
      simpa [refNWRowAt_succ sm.toSubFn o e q t i hi, ht_get] using hstep
    let upH := dp.val[2 * (j + 1)]'(by have := dp.property; omega)
    let upIns := dp.val[2 * (j + 1) + 1]'(by have := dp.property; omega)
    let mVal := addInt32 diagH (sm.sub32 (q[i]'hi) (t[j]'hj_lt))
    let iExt := subNat32 upIns ext32
    let insVal := maxI32 (subNat32 upH openExt32) iExt
    let dExt := subNat32 leftDel ext32
    let delVal := maxI32 (subNat32 leftH openExt32) dExt
    let hVal := maxI32 mVal (maxI32 insVal delVal)
    let insExt := insVal == iExt
    let delExt := delVal == dExt
    let hDir := if hVal == mVal then HDir.diag else if hVal == insVal then HDir.toIns else HDir.toDel
    let b := packDir hDir insExt delExt
    have hm_sv : mVal = encodeScoreVal (((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))) := by
      dsimp only [mVal]; rw [hdiag, hm_eq]
    have hiExt_sv : iExt = encodeScoreVal (((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)).ins.subNat e) := by
      dsimp only [iExt, upIns]; rw [hup.2, subNat32_encode _ e ext32 hE huB.2.1 heLim]
    have hdExt_sv : dExt = encodeScoreVal (((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).del.subNat e) := by
      dsimp only [dExt]; rw [hleftD, subNat32_encode _ e ext32 hE hlB.2.2 heLim]
    have hi_final : insVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).ins := by
      dsimp only [insVal, iExt, upH, upIns]; rw [hup.1, hup.2, hi_eq, hrec_cell]
    have hd_final : delVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).del := by
      dsimp only [delVal, dExt]; rw [hleftH, hleftD, hd_eq, hrec_cell]
    have hh_final : hVal = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).h := by
      dsimp only [hVal, mVal, insVal, delVal, iExt, dExt, upH, upIns]
      rw [hdiag, hleftH, hleftD, hup.1, hup.2, hh_eq, hrec_cell]
    have hinsB := svBounded_max hi1B hi2B
    have hdelB := svBounded_max hd1B hd2B
    have hhB := svBounded_max hmResB (svBounded_max hinsB hdelB)
    have hcell_hB : ScoreValBounded 1073741822 ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).h := by
      rw [hrec_cell]; exact hhB
    have hcell_iB : ScoreValBounded 1073741822 ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).ins := by
      rw [hrec_cell]; exact hinsB
    have hcell_dB : ScoreValBounded 1073741822 ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).del := by
      rw [hrec_cell]; exact hdelB
    have hcur_dir : DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
        (refNWRowAt_len sm.toSubFn o e q t) (i + 1) (by omega) (j + 1) (by omega) b := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [b, unpackHDir_pack]
        dsimp only [hDir]
        by_cases h1 : hVal == mVal
        · simp only [h1, ↓reduceIte]
          have heq32 := beq_iff_eq.mp h1
          rw [hh_final, hm_sv] at heq32
          exact ⟨i, j, hi, hj_lt, rfl, rfl, encodeScoreVal_inj hcell_hB hmResB heq32⟩
        · simp only [h1, Bool.false_eq_true, ↓reduceIte]
          by_cases h2 : hVal == insVal
          · simp only [h2, ↓reduceIte]
            have heq32 := beq_iff_eq.mp h2
            rw [hh_final, hi_final] at heq32
            exact encodeScoreVal_inj hcell_hB hcell_iB heq32
          · simp only [h2, Bool.false_eq_true, ↓reduceIte]
            have hne1 : ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).h ≠
                ((refNWRowAt sm.toSubFn o e q t i)[j]'(by rw [refNWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt)) := by
              intro heqSV
              exact absurd (beq_iff_eq.mpr (by rw [hh_final, hm_sv, heqSV] : hVal = mVal)) (by simp [h1])
            have hne2 : ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).h ≠
                ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).ins := by
              intro heqSV
              exact absurd (beq_iff_eq.mpr (by rw [hh_final, hi_final, heqSV] : hVal = insVal)) (by simp [h2])
            rw [hrec_cell] at hne1 hne2 ⊢
            exact max3_fallthrough hne1 hne2
      · intro r' hr'
        have hri : r' = i := by omega
        subst r'
        simp only [b, unpackInsExt_pack]
        by_cases hi_b : insExt = true
        · simp only [hi_b, ↓reduceIte]
          have heq32 : insVal = iExt := beq_iff_eq.mp hi_b
          rw [hi_final, hiExt_sv] at heq32
          exact encodeScoreVal_inj hcell_iB hi2B heq32
        · have hi_f : insExt = false := Bool.eq_false_iff.mpr hi_b
          simp only [hi_f, Bool.false_eq_true, ↓reduceIte]
          have hneSV : ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).ins ≠
              ((refNWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refNWRowAt_len]; omega)).ins.subNat e := by
            intro heqSV
            exact hi_b (beq_iff_eq.mpr (by rw [hi_final, hiExt_sv, heqSV]))
          rw [hrec_cell] at hneSV ⊢
          exact max_ne_ext_implies_open o e _ _ hneSV
      · intro c' hc'
        have hcj : c' = j := by omega
        subst c'
        simp only [b, unpackDelExt_pack]
        by_cases hd_b : delExt = true
        · simp only [hd_b, ↓reduceIte]
          have heq32 : delVal = dExt := beq_iff_eq.mp hd_b
          rw [hd_final, hdExt_sv] at heq32
          exact encodeScoreVal_inj hcell_dB hd2B heq32
        · have hd_f : delExt = false := Bool.eq_false_iff.mpr hd_b
          simp only [hd_f, Bool.false_eq_true, ↓reduceIte]
          have hneSV : ((refNWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refNWRowAt_len]; omega)).del ≠
              ((refNWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refNWRowAt_len]; omega)).del.subNat e := by
            intro heqSV
            exact hd_b (beq_iff_eq.mpr (by rw [hd_final, hdExt_sv, heqSV]))
          rw [hrec_cell] at hneSV ⊢
          exact max_ne_ext_implies_open o e _ _ hneSV
    apply ih (j + 1) (by omega)
      upH hVal delVal (setPair dp (j + 1) (by omega) hVal insVal) (dir.push b)
      (by rw [ByteArray.size_push]; omega) hup.1 hh_final hd_final
    · intro k hk
      by_cases hkj : k = j + 1
      · subst hkj
        rcases setPair_get_eq dp (j + 1) (by omega) hVal insVal with ⟨heq1, heq2⟩
        exact ⟨heq1.trans hh_final, heq2.trans hi_final⟩
      · rcases setPair_get_ne dp (j + 1) k (by omega) (by omega) hkj hVal insVal with ⟨hne1, hne2⟩
        rcases hpref k (by omega) with ⟨hp1, hp2⟩
        exact ⟨hne1.trans hp1, hne2.trans hp2⟩
    · intro k hk1 hk2
      rcases setPair_get_ne dp (j + 1) k (by omega) hk2 (by omega) hVal insVal with ⟨hne1, hne2⟩
      rcases hsuff k (by omega) hk2 with ⟨hs1, hs2⟩
      exact ⟨hne1.trans hs1, hne2.trans hs2⟩
    · intro r hr c hc hidx_lt
      have hidx_lt' : r * (t.size + 1) + c < dir.size + 1 := by
        simpa [ByteArray.size_push] using hidx_lt
      by_cases hcur_idx : r * (t.size + 1) + c = dir.size
      · have hrc : r = i + 1 ∧ c = j + 1 := by
          by_cases hri : r ≤ i
          · have hm : r * (t.size + 1) ≤ i * (t.size + 1) := Nat.mul_le_mul_right _ hri
            have htot : (i + 1) * (t.size + 1) = i * (t.size + 1) + (t.size + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          · have hre : r = i + 1 := by omega
            subst r; exact ⟨rfl, by omega⟩
        rcases hrc with ⟨rfl, rfl⟩
        have hpeq : (dir.push b)[(i + 1) * (t.size + 1) + (j + 1)]'hidx_lt = b := by
          simpa [hsz] using ba_push_eq dir b
        rw [hpeq]; exact hcur_dir
      · have hlt_old : r * (t.size + 1) + c < dir.size := by omega
        rw [ba_push_lt dir b _ hlt_old]
        exact hdirPrev r hr c hc hlt_old
    · omega

private theorem outerNWDirLoop_spec (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i ≤ q.size)
    (dp : GotohVec t.size) (dir : ByteArray)
    (hdp : GotohVecMatches t.size dp (refNWRowAt sm.toSubFn o e q t i))
    (hsz : dir.size = (i + 1) * (t.size + 1))
    (hdir : ∀ r (hr : r ≤ i) c (hc : c ≤ t.size)
      (hidx : r * (t.size + 1) + c < dir.size),
        DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
          (refNWRowAt_len sm.toSubFn o e q t) r (by omega) c hc
          (dir[r * (t.size + 1) + c]'hidx)) :
    GotohVecMatches t.size
      (outerNWDirLoop sm.sub32 openExt32 ext32 q t i dp dir).1
      (refNWRowAt sm.toSubFn o e q t q.size) ∧
    (outerNWDirLoop sm.sub32 openExt32 ext32 q t i dp dir).2.size =
      (q.size + 1) * (t.size + 1) ∧
    ∀ r (hr : r ≤ q.size) c (hc : c ≤ t.size)
      (hidx : r * (t.size + 1) + c <
        (outerNWDirLoop sm.sub32 openExt32 ext32 q t i dp dir).2.size),
      DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
        (refNWRowAt_len sm.toSubFn o e q t) r hr c hc
        ((outerNWDirLoop sm.sub32 openExt32 ext32 q t i dp dir).2[r * (t.size + 1) + c]'hidx) := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  induction hrem : q.size - i generalizing i dp dir with
  | zero =>
    have hieq : i = q.size := by omega
    subst i
    unfold outerNWDirLoop
    have hnlt : ¬(q.size < q.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    exact ⟨hdp, hsz, hdir⟩
  | succ rem ih =>
    have hi_lt : i < q.size := by omega
    unfold outerNWDirLoop
    simp only [hi_lt, ↓reduceDIte]
    rcases hdp with ⟨hprevLen, hget⟩
    have h0 := hget 0 (Nat.zero_le _)
    have h0B_raw := refNWRowAt_bounded sm o e q t i (by omega) 0 (Nat.zero_le _)
    have hSafe_0 : (i + 0 + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
      unfold SafeGotohBound at hSafe
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have h0H_B : ScoreValBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[0]'(by omega)).h :=
      svBounded_mono hSafe_0 h0B_raw.1
    have h0I_B : ScoreValBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t i)[0]'(by omega)).ins :=
      svBounded_mono hSafe_0 h0B_raw.2.1
    let prevH0 := dp.val[0]'(by have := dp.property; omega)
    let prevIns0 := dp.val[1]'(by have := dp.property; omega)
    let iExt0 := subNat32 prevIns0 ext32
    let ins0 := maxI32 (subNat32 prevH0 openExt32) iExt0
    let insExt0 := ins0 == iExt0
    let b0 := packDir .toIns insExt0 false
    have hcell0 : (refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega) =
        let prev0 := (refNWRowAt sm.toSubFn o e q t i)[0]'(by omega)
        let insSV := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
        { h := insSV, ins := insSV, del := .negInf } := by
      have hprevL' : (refNWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 := by
        rw [bytesToList_length]; exact hprevLen
      simpa [refNWRowAt_succ sm.toSubFn o e q t i hi_lt] using
        nwStepRow_getElem_zero sm.toSubFn o e (q[i]'hi_lt) (bytesToList t) _ hprevL'
    have hiExt0_sv : iExt0 = encodeScoreVal (((refNWRowAt sm.toSubFn o e q t i)[0]'(by omega)).ins.subNat e) := by
      dsimp only [iExt0, prevIns0]; simp only [Nat.mul_zero] at h0
      rw [h0.2, subNat32_encode _ e ext32 hE h0I_B heLim]
    have hins0_h : ins0 = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega)).h := by
      dsimp only [ins0, iExt0, prevH0, prevIns0]
      simp only [Nat.mul_zero] at h0
      rw [h0.1, h0.2,
          subNat32_encode _ (o + e) openExt32 hOE h0H_B hoLim,
          subNat32_encode _ e ext32 hE h0I_B heLim,
          maxI32_encode _ _
            (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B))
            (svBounded_mono (by omega) (svBounded_subNat (p := e) h0I_B)),
          hcell0]
    have hins0_i : ins0 = encodeScoreVal ((refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega)).ins := by
      rw [hcell0] at hins0_h ⊢; exact hins0_h
    have hb0_spec : DirCellSpec sm o e q t true (refNWRowAt sm.toSubFn o e q t)
        (refNWRowAt_len sm.toSubFn o e q t) (i + 1) (by omega) 0 (Nat.zero_le _) b0 := by
      refine ⟨?_, ?_, fun _ h => by omega⟩
      · simp only [b0, unpackHDir_pack]; rw [hcell0]
      · intro r' hr'
        have hri : r' = i := by omega
        subst r'
        simp only [b0, unpackInsExt_pack]
        have hi2B := svBounded_mono (b₂ := 1073741822) (by omega) (svBounded_subNat (p := e) h0I_B)
        have hcell0_iB : ScoreValBounded 1073741822 ((refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega)).ins := by
          rw [hcell0]
          exact svBounded_max (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B)) hi2B
        by_cases hext : insExt0 = true
        · simp only [hext, ↓reduceIte]
          have heq32 : ins0 = iExt0 := beq_iff_eq.mp hext
          rw [hins0_i, hiExt0_sv] at heq32
          exact encodeScoreVal_inj hcell0_iB hi2B heq32
        · have hext_f : insExt0 = false := Bool.eq_false_iff.mpr hext
          simp only [hext_f, Bool.false_eq_true, ↓reduceIte]
          have hneSV : ((refNWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refNWRowAt_len]; omega)).ins ≠
              ((refNWRowAt sm.toSubFn o e q t i)[0]'(by rw [refNWRowAt_len]; omega)).ins.subNat e := by
            intro heqSV
            exact hext (beq_iff_eq.mpr (by rw [hins0_i, hiExt0_sv, heqSV]))
          rw [hcell0] at hneSV ⊢
          exact max_ne_ext_implies_open o e _ _ hneSV
    rcases buildNWInnerDir_spec sm o e openExt32 ext32 hOE hE q t hSafe i hi_lt 0 (Nat.zero_le _)
        prevH0 ins0 negInf32 (setPair dp 0 (Nat.zero_le _) ins0 ins0) (dir.push b0)
        (by rw [ByteArray.size_push]; omega) (by simpa using h0.1) hins0_h (by rw [hcell0]; rfl)
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst k
          rcases setPair_get_eq dp 0 (Nat.zero_le _) ins0 ins0 with ⟨heq1, heq2⟩
          exact ⟨heq1.trans hins0_h, heq2.trans hins0_i⟩)
        (fun k hk1 hk2 => by
          rcases setPair_get_ne dp 0 k (Nat.zero_le _) hk2 (by omega) ins0 ins0 with ⟨hne1, hne2⟩
          rcases hget k hk2 with ⟨hg1, hg2⟩
          exact ⟨hne1.trans hg1, hne2.trans hg2⟩)
        (fun r hr c hc hidx_lt => by
          have hidx_lt' : r * (t.size + 1) + c < dir.size + 1 := by
            simpa [ByteArray.size_push] using hidx_lt
          by_cases hcur_idx : r * (t.size + 1) + c = dir.size
          · have hrc : r = i + 1 ∧ c = 0 := by
              by_cases hri : r ≤ i
              · have hm : r * (t.size + 1) ≤ i * (t.size + 1) := Nat.mul_le_mul_right _ hri
                have htot : (i + 1) * (t.size + 1) = i * (t.size + 1) + (t.size + 1) := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              · have hre : r = i + 1 := by omega
                subst r; exact ⟨rfl, by omega⟩
            rcases hrc with ⟨rfl, rfl⟩
            have hpeq : (dir.push b0)[(i + 1) * (t.size + 1) + 0]'hidx_lt = b0 := by
              simpa [hsz] using ba_push_eq dir b0
            rw [hpeq]; exact hb0_spec
          · have hlt_old : r * (t.size + 1) + c < dir.size := by omega
            have hri : r ≤ i := by
              by_cases hr_le : r ≤ i
              · exact hr_le
              · have hre : r = i + 1 := by omega
                subst r; omega
            rw [ba_push_lt dir b0 _ hlt_old]
            exact hdir r hri c hc hlt_old) with ⟨hdpNext, hszNext, hdirNext⟩
    exact ih (i + 1) (by omega) _ _ hdpNext hszNext hdirNext (by omega)

private theorem buildSWInnerDir_spec (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i < q.size)
    (j : Nat) (hj : j ≤ t.size)
    (diagH leftH leftDel : Int32) (dp : GotohVec t.size) (best : SWBest) (dir : ByteArray)
    (hsz : dir.size = (i + 1) * (t.size + 1) + (j + 1))
    (hdiag : diagH = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)).h)
    (hleftH : leftH = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).h)
    (hleftD : leftDel = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del)
    (hpref : ∀ k (hk : k ≤ j),
      dp.val[2 * k]'(by have := dp.property; omega) =
        encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refSWRowAt_len]; omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) =
        encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[k]'(by rw [refSWRowAt_len]; omega)).ins)
    (hsuff : ∀ k (_hk1 : j < k) (hk2 : k ≤ t.size),
      dp.val[2 * k]'(by have := dp.property; omega) =
        encodeScoreVal ((refSWRowAt sm.toSubFn o e q t i)[k]'(by rw [refSWRowAt_len]; omega)).h ∧
      dp.val[2 * k + 1]'(by have := dp.property; omega) =
        encodeScoreVal ((refSWRowAt sm.toSubFn o e q t i)[k]'(by rw [refSWRowAt_len]; omega)).ins)
    (hbest : SWBestSpec sm o e q t (i + 1) best
      (max (refSWBestScoreAt sm.toSubFn o e q t i)
           (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 1)).foldl
             (fun b c => max b (c.h.getValD 0)) 0)))
    (hdirPrev : ∀ r (hr : r ≤ i + 1) c (hc : c ≤ t.size)
      (hidx : r * (t.size + 1) + c < dir.size),
        DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
          (refSWRowAt_len sm.toSubFn o e q t) r (by omega) c hc
          (dir[r * (t.size + 1) + c]'hidx)) :
    GotohVecMatches t.size
      (buildSWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) i t j diagH leftH leftDel dp best dir).1
      (refSWRowAt sm.toSubFn o e q t (i + 1)) ∧
    SWBestSpec sm o e q t (i + 1)
      (buildSWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) i t j diagH leftH leftDel dp best dir).2.1
      (refSWBestScoreAt sm.toSubFn o e q t (i + 1)) ∧
    (buildSWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) i t j diagH leftH leftDel dp best dir).2.2.size =
      (i + 2) * (t.size + 1) ∧
    ∀ r (hr : r ≤ i + 1) c (hc : c ≤ t.size)
      (hidx : r * (t.size + 1) + c <
        (buildSWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) i t j diagH leftH leftDel dp best dir).2.2.size),
      DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
        (refSWRowAt_len sm.toSubFn o e q t) r (by omega) c hc
        ((buildSWInnerDir sm.sub32 openExt32 ext32 (q[i]'hi) i t j diagH leftH leftDel dp best dir).2.2[r * (t.size + 1) + c]'hidx) := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, hmLim⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  induction hrem : t.size - j generalizing j diagH leftH leftDel dp best dir with
  | zero =>
    have hjeq : j = t.size := by omega
    subst j
    unfold buildSWInnerDir
    have hnlt : ¬(t.size < t.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    have htake_all : (refSWRowAt sm.toSubFn o e q t (i + 1)).take (t.size + 1) =
        refSWRowAt sm.toSubFn o e q t (i + 1) :=
      List.take_of_length_le (by rw [refSWRowAt_len]; omega)
    rw [htake_all] at hbest
    have hmul : (i + 2) * (t.size + 1) = (i + 1) * (t.size + 1) + (t.size + 1) := by
      have : i + 2 = (i + 1) + 1 := by omega
      rw [this, Nat.add_mul, Nat.one_mul]
    exact ⟨⟨refSWRowAt_len sm.toSubFn o e q t (i + 1), hpref⟩, hbest, by omega,
           fun r hr c hc hidx => hdirPrev r hr c hc hidx⟩
  | succ rem ih =>
    have hj_lt : j < t.size := by omega
    unfold buildSWInnerDir
    simp only [hj_lt, ↓reduceDIte]
    have hup := hsuff (j + 1) (by omega) (by omega)
    have hdB_raw := refSWRowAt_bounded sm o e q t i (by omega) j hj
    have huB_raw := refSWRowAt_bounded sm o e q t i (by omega) (j + 1) (by omega)
    have hlB_raw := refSWRowAt_bounded sm o e q t (i + 1) (by omega) j hj
    have hnextB_raw := refSWRowAt_bounded sm o e q t (i + 1) (by omega) (j + 1) (by omega)
    have hSafe_next : (i + 1 + (j + 1) + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
      unfold SafeGotohBound at hSafe
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have hSafe_u : (i + (j + 1) + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_next
    have hSafe_d : (i + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_u
    have hSafe_l : (i + 1 + j + 1) * (sm.maxAbs + o + e) ≤ scoreLimit :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe_next
    have hdB : CellBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_d hdB_raw.1, svBounded_mono hSafe_d hdB_raw.2.1, svBounded_mono hSafe_d hdB_raw.2.2⟩
    have huB : CellBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_u huB_raw.1, svBounded_mono hSafe_u huB_raw.2.1, svBounded_mono hSafe_u huB_raw.2.2⟩
    have hlB : CellBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)) :=
      ⟨svBounded_mono hSafe_l hlB_raw.1, svBounded_mono hSafe_l hlB_raw.2.1, svBounded_mono hSafe_l hlB_raw.2.2⟩
    have hmResB : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))) :=
      svBounded_mono (by omega) (svBounded_addInt hdB.1 (Nat.le_trans (sm.hBound _ _) hmLim))
    have hi1B : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).h.subNat (o + e)) :=
      svBounded_mono (by omega) (svBounded_subNat (p := o + e) huB.1)
    have hi2B : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).ins.subNat e) :=
      svBounded_mono (by omega) (svBounded_subNat (p := e) huB.2.1)
    have hd1B : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).h.subNat (o + e)) :=
      svBounded_mono (by omega) (svBounded_subNat (p := o + e) hlB.1)
    have hd2B : ScoreValBounded 1073741822
        (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del.subNat e) :=
      svBounded_mono (by omega) (svBounded_subNat (p := e) hlB.2.2)
    rcases nw_cell32_step_exact sm o e openExt32 ext32 hOE hE hoLim heLim hmLim
        (q[i]'hi) (t[j]'hj_lt) _ _ _ hdB huB hlB hmResB hi1B hi2B hd1B hd2B with
      ⟨hm_eq, hi_eq, hd_eq, hh_raw_eq⟩
    have hrec_cell : (refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega) =
        let dCell  := (refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)
        let uCell  := (refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)
        let lCell  := (refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)
        let mVal   := dCell.h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))
        let insVal := ScoreVal.max (uCell.h.subNat (o + e)) (uCell.ins.subNat e)
        let delVal := ScoreVal.max (lCell.h.subNat (o + e)) (lCell.del.subNat e)
        let hVal   := ScoreVal.max (.val 0) (ScoreVal.max mVal (ScoreVal.max insVal delVal))
        { h := hVal, ins := insVal, del := delVal } := by
      have hprevL' : (refSWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 :=
        (refSWRowAt_optimal sm.toSubFn o e q t i).hlen
      have hstep := swStepRow_getElem_succ sm.toSubFn o e (q[i]'hi) (bytesToList t)
        (refSWRowAt sm.toSubFn o e q t i) hprevL' j (by rw [bytesToList_length]; exact hj_lt)
      have ht_get : (bytesToList t)[j]'(by rw [bytesToList_length]; exact hj_lt) = t[j]'hj_lt :=
        getElem_bytesToList t j hj_lt
      simpa [refSWRowAt_succ sm.toSubFn o e q t i hi, ht_get] using hstep
    let upH := dp.val[2 * (j + 1)]'(by have := dp.property; omega)
    let upIns := dp.val[2 * (j + 1) + 1]'(by have := dp.property; omega)
    let mVal := addInt32 diagH (sm.sub32 (q[i]'hi) (t[j]'hj_lt))
    let iExt := subNat32 upIns ext32
    let insVal := maxI32 (subNat32 upH openExt32) iExt
    let dExt := subNat32 leftDel ext32
    let delVal := maxI32 (subNat32 leftH openExt32) dExt
    let hVal := maxI32 0 (maxI32 mVal (maxI32 insVal delVal))
    let insExt := insVal == iExt
    let delExt := delVal == dExt
    let hDir := if hVal == 0 then HDir.stop0 else if hVal == mVal then HDir.diag else if hVal == insVal then HDir.toIns else HDir.toDel
    let b := packDir hDir insExt delExt
    have hrawB := svBounded_max hmResB (svBounded_max (svBounded_max hi1B hi2B) (svBounded_max hd1B hd2B))
    have hm_sv : mVal = encodeScoreVal (((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt))) := by
      dsimp only [mVal]; rw [hdiag, hm_eq]
    have hiExt_sv : iExt = encodeScoreVal (((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).ins.subNat e) := by
      dsimp only [iExt, upIns]; rw [hup.2, subNat32_encode _ e ext32 hE huB.2.1 heLim]
    have hdExt_sv : dExt = encodeScoreVal (((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del.subNat e) := by
      dsimp only [dExt]; rw [hleftD, subNat32_encode _ e ext32 hE hlB.2.2 heLim]
    have hi_final : insVal = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).ins := by
      dsimp only [insVal, iExt, upH, upIns]; rw [hup.1, hup.2, hi_eq, hrec_cell]
    have hd_final : delVal = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).del := by
      dsimp only [delVal, dExt]; rw [hleftH, hleftD, hd_eq, hrec_cell]
    have hh_final : hVal = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).h := by
      dsimp only [hVal, mVal, insVal, delVal, iExt, dExt, upH, upIns]
      have h0_enc : (0 : Int32) = encodeScoreVal (.val 0) := rfl
      rw [hdiag, hleftH, hleftD, hup.1, hup.2, hh_raw_eq, h0_enc,
          maxI32_encode (.val 0) _ (by simp [ScoreValBounded]) hrawB, hrec_cell]
    have hinsB := svBounded_max hi1B hi2B
    have hdelB := svBounded_max hd1B hd2B
    have hcell_hB : ScoreValBounded 1073741822 ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).h := by
      rw [hrec_cell]; exact svBounded_max (by simp [ScoreValBounded]) hrawB
    have hcell_iB : ScoreValBounded 1073741822 ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).ins := by
      rw [hrec_cell]; exact hinsB
    have hcell_dB : ScoreValBounded 1073741822 ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).del := by
      rw [hrec_cell]; exact hdelB
    have hcur_dir : DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
        (refSWRowAt_len sm.toSubFn o e q t) (i + 1) (by omega) (j + 1) (by omega) b := by
      refine ⟨?_, ?_, ?_⟩
      · simp only [b, unpackHDir_pack]
        dsimp only [hDir]
        by_cases h0_chk : hVal == 0
        · simp only [h0_chk, ↓reduceIte, Bool.false_eq_true, true_and]
          have heq32 := beq_iff_eq.mp h0_chk
          have h0_enc : (0 : Int32) = encodeScoreVal (.val 0) := rfl
          rw [hh_final, h0_enc] at heq32
          exact encodeScoreVal_inj hcell_hB (by simp [ScoreValBounded]) heq32
        · simp only [h0_chk, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : hVal == mVal
          · simp only [h1, ↓reduceIte]
            have heq32 := beq_iff_eq.mp h1
            rw [hh_final, hm_sv] at heq32
            exact ⟨i, j, hi, hj_lt, rfl, rfl, encodeScoreVal_inj hcell_hB hmResB heq32⟩
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
            by_cases h2 : hVal == insVal
            · simp only [h2, ↓reduceIte]
              have heq32 := beq_iff_eq.mp h2
              rw [hh_final, hi_final] at heq32
              exact encodeScoreVal_inj hcell_hB hcell_iB heq32
            · simp only [h2, Bool.false_eq_true, ↓reduceIte]
              have hne0 : ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).h ≠ .val 0 := by
                intro heqSV
                have h0_enc : encodeScoreVal (.val 0) = (0 : Int32) := rfl
                exact absurd (beq_iff_eq.mpr (by rw [hh_final, heqSV, h0_enc] : hVal = 0)) (by simp [h0_chk])
              have hne1 : ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).h ≠
                  ((refSWRowAt sm.toSubFn o e q t i)[j]'(by rw [refSWRowAt_len]; omega)).h.addInt (sm.toSubFn (q[i]'hi) (t[j]'hj_lt)) := by
                intro heqSV
                exact absurd (beq_iff_eq.mpr (by rw [hh_final, hm_sv, heqSV] : hVal = mVal)) (by simp [h1])
              have hne2 : ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).h ≠
                  ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).ins := by
                intro heqSV
                exact absurd (beq_iff_eq.mpr (by rw [hh_final, hi_final, heqSV] : hVal = insVal)) (by simp [h2])
              rw [hrec_cell] at hne0 hne1 hne2 ⊢
              exact max4_fallthrough hne0 hne1 hne2
      · intro r' hr'
        have hri : r' = i := by omega
        subst r'
        simp only [b, unpackInsExt_pack]
        by_cases hi_b : insExt = true
        · simp only [hi_b, ↓reduceIte]
          have heq32 : insVal = iExt := beq_iff_eq.mp hi_b
          rw [hi_final, hiExt_sv] at heq32
          exact encodeScoreVal_inj hcell_iB hi2B heq32
        · have hi_f : insExt = false := Bool.eq_false_iff.mpr hi_b
          simp only [hi_f, Bool.false_eq_true, ↓reduceIte]
          have hneSV : ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).ins ≠
              ((refSWRowAt sm.toSubFn o e q t i)[j + 1]'(by rw [refSWRowAt_len]; omega)).ins.subNat e := by
            intro heqSV
            exact hi_b (beq_iff_eq.mpr (by rw [hi_final, hiExt_sv, heqSV]))
          rw [hrec_cell] at hneSV ⊢
          exact max_ne_ext_implies_open o e _ _ hneSV
      · intro c' hc'
        have hcj : c' = j := by omega
        subst c'
        simp only [b, unpackDelExt_pack]
        by_cases hd_b : delExt = true
        · simp only [hd_b, ↓reduceIte]
          have heq32 : delVal = dExt := beq_iff_eq.mp hd_b
          rw [hd_final, hdExt_sv] at heq32
          exact encodeScoreVal_inj hcell_dB hd2B heq32
        · have hd_f : delExt = false := Bool.eq_false_iff.mpr hd_b
          simp only [hd_f, Bool.false_eq_true, ↓reduceIte]
          have hneSV : ((refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)).del ≠
              ((refSWRowAt sm.toSubFn o e q t (i + 1))[j]'(by rw [refSWRowAt_len]; omega)).del.subNat e := by
            intro heqSV
            exact hd_b (beq_iff_eq.mpr (by rw [hd_final, hdExt_sv, heqSV]))
          rw [hrec_cell] at hneSV ⊢
          exact max_ne_ext_implies_open o e _ _ hneSV
    let qsCur := (bytesToList q).take (i + 1)
    let tsCur := (bytesToList t).take (j + 1)
    have hex_sfx : ValidSuffix qsCur tsCur ⟨qsCur.length, tsCur.length, []⟩ := by
      refine ⟨Nat.le_refl _, Nat.le_refl _, ?_⟩
      rw [List.drop_length, List.drop_length]; exact .nil
    have hcell_opt := ((refSWRowAt_optimal sm.toSubFn o e q t (i + 1)).hopt (j + 1)
      (by rw [bytesToList_length]; omega)).hOpt
    rcases hcell_opt.nonempty_val hex_sfx with ⟨vCur, hvCur⟩
    have hvCur_nonneg : 0 ≤ vCur := by
      rw [hvCur] at hcell_opt
      have h0le := hcell_opt.2 _ hex_sfx
      unfold suffixScore at h0le; dsimp only at h0le
      rw [List.drop_length, List.drop_length] at h0le
      simpa [traceAffineScore, traceSubScore, fsmGapPenalty, fsmGapPenaltyAux] using h0le
    have hvCur_bound : vCur.natAbs ≤ scoreLimit := by
      have h1 := svBounded_mono hSafe_next hnextB_raw.1
      rw [hvCur] at h1; exact h1
    let oldTarget := max (refSWBestScoreAt sm.toSubFn o e q t i)
      (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 1)).foldl
        (fun b c => max b (c.h.getValD 0)) 0)
    have hnewTarget_eq : max (refSWBestScoreAt sm.toSubFn o e q t i)
        (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 2)).foldl
          (fun b c => max b (c.h.getValD 0)) 0) = max oldTarget vCur := by
      have hvCur_d : (ScoreVal.val vCur).getValD 0 = vCur := rfl
      have hsnoc : (refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 2) =
          (refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 1) ++
            [(refSWRowAt sm.toSubFn o e q t (i + 1))[j + 1]'(by rw [refSWRowAt_len]; omega)] := by
        have hlenR := refSWRowAt_len sm.toSubFn o e q t (i + 1)
        have hsn : ∀ (xs : List GotohCell) (k : Nat) (hk : k < xs.length),
            xs.take (k + 1) = xs.take k ++ [xs[k]'hk] := by
          intro xs k hk
          induction xs generalizing k with
          | nil => simp at hk
          | cons c rest ih =>
            cases k with
            | zero => rfl
            | succ k' =>
              have hk' : k' < rest.length := by simp at hk; omega
              change c :: rest.take (k' + 1) = (c :: rest.take k') ++ [rest[k']'hk']
              rw [ih k' hk']; rfl
        exact hsn _ (j + 1) (by omega)
      rw [hsnoc, List.foldl_append, List.foldl_cons, List.foldl_nil, hvCur, hvCur_d]
      dsimp only [oldTarget]; omega
    let best' : SWBest := if hVal > best.score then { score := hVal, qEnd := i + 1, tEnd := j + 1 } else best
    have hbest_next : SWBestSpec sm o e q t (i + 1) best'
        (max (refSWBestScoreAt sm.toSubFn o e q t i)
          (((refSWRowAt sm.toSubFn o e q t (i + 1)).take (j + 2)).foldl
            (fun b c => max b (c.h.getValD 0)) 0)) := by
      rw [hnewTarget_eq]
      rcases hbest with ⟨hqE, htE, hNN, hBd, hSc, hCl⟩
      have h1_i32 := i32_ofInt_toInt vCur (by omega) (by omega)
      have h2_i32 := i32_ofInt_toInt oldTarget (by omega) (by omega)
      have hh_i32 : hVal = Int32.ofInt vCur := by rw [hh_final, hvCur]; rfl
      by_cases hgt : hVal > best.score
      · have hbest_pos : best' = { score := hVal, qEnd := i + 1, tEnd := j + 1 } := by
          simp only [best', hgt, ↓reduceIte]
        have hgt_int : vCur > oldTarget := by
          rw [hh_i32, hSc, gt_iff_lt, Int32.lt_iff_toInt_lt, h1_i32, h2_i32] at hgt
          exact hgt
        have hmax_eq : max oldTarget vCur = vCur := by omega
        rw [hbest_pos, hmax_eq]
        exact ⟨Nat.le_refl _, by dsimp only; omega, hvCur_nonneg, hvCur_bound, hh_i32, hvCur⟩
      · have hbest_neg : best' = best := by
          simp only [best', hgt, ↓reduceIte]
        have hle_int : vCur ≤ oldTarget := by
          have : ¬(oldTarget < vCur) := fun hlt =>
            hgt (by rw [hh_i32, hSc, gt_iff_lt, Int32.lt_iff_toInt_lt, h1_i32, h2_i32]; exact hlt)
          omega
        have hmax_eq : max oldTarget vCur = oldTarget := by omega
        rw [hbest_neg, hmax_eq]
        exact ⟨hqE, htE, hNN, hBd, hSc, hCl⟩
    apply ih (j + 1) (by omega)
      upH hVal delVal (setPair dp (j + 1) (by omega) hVal insVal) best' (dir.push b)
      (by rw [ByteArray.size_push]; omega) hup.1 hh_final hd_final
    · intro k hk
      by_cases hkj : k = j + 1
      · subst hkj
        rcases setPair_get_eq dp (j + 1) (by omega) hVal insVal with ⟨heq1, heq2⟩
        exact ⟨heq1.trans hh_final, heq2.trans hi_final⟩
      · rcases setPair_get_ne dp (j + 1) k (by omega) (by omega) hkj hVal insVal with ⟨hne1, hne2⟩
        rcases hpref k (by omega) with ⟨hp1, hp2⟩
        exact ⟨hne1.trans hp1, hne2.trans hp2⟩
    · intro k hk1 hk2
      rcases setPair_get_ne dp (j + 1) k (by omega) hk2 (by omega) hVal insVal with ⟨hne1, hne2⟩
      rcases hsuff k (by omega) hk2 with ⟨hs1, hs2⟩
      exact ⟨hne1.trans hs1, hne2.trans hs2⟩
    · exact hbest_next
    · intro r hr c hc hidx_lt
      have hidx_lt' : r * (t.size + 1) + c < dir.size + 1 := by
        simpa [ByteArray.size_push] using hidx_lt
      by_cases hcur_idx : r * (t.size + 1) + c = dir.size
      · have hrc : r = i + 1 ∧ c = j + 1 := by
          by_cases hri : r ≤ i
          · have hm : r * (t.size + 1) ≤ i * (t.size + 1) := Nat.mul_le_mul_right _ hri
            have htot : (i + 1) * (t.size + 1) = i * (t.size + 1) + (t.size + 1) := by
              rw [Nat.add_mul, Nat.one_mul]
            omega
          · have hre : r = i + 1 := by omega
            subst r; exact ⟨rfl, by omega⟩
        rcases hrc with ⟨rfl, rfl⟩
        have hpeq : (dir.push b)[(i + 1) * (t.size + 1) + (j + 1)]'hidx_lt = b := by
          simpa [hsz] using ba_push_eq dir b
        rw [hpeq]; exact hcur_dir
      · have hlt_old : r * (t.size + 1) + c < dir.size := by omega
        rw [ba_push_lt dir b _ hlt_old]
        exact hdirPrev r hr c hc hlt_old
    · omega

private theorem outerSWDirLoop_spec (sm : SubModel32) (o e : Nat)
    (openExt32 ext32 : Int32)
    (hOE : openExt32.toInt = Int.ofNat (o + e))
    (hE  : ext32.toInt = Int.ofNat e)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size)
    (i : Nat) (hi : i ≤ q.size)
    (dp : GotohVec t.size) (best : SWBest) (dir : ByteArray)
    (hdp : GotohVecMatches t.size dp (refSWRowAt sm.toSubFn o e q t i))
    (hbest : SWBestSpec sm o e q t i best (refSWBestScoreAt sm.toSubFn o e q t i))
    (hsz : dir.size = (i + 1) * (t.size + 1))
    (hdir : ∀ r (hr : r ≤ i) c (hc : c ≤ t.size)
      (hidx : r * (t.size + 1) + c < dir.size),
        DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
          (refSWRowAt_len sm.toSubFn o e q t) r (by omega) c hc
          (dir[r * (t.size + 1) + c]'hidx)) :
    SWBestSpec sm o e q t q.size
      (outerSWDirLoop sm.sub32 openExt32 ext32 q t i dp best dir).1
      (refSWBestScoreAt sm.toSubFn o e q t q.size) ∧
    (outerSWDirLoop sm.sub32 openExt32 ext32 q t i dp best dir).2.size =
      (q.size + 1) * (t.size + 1) ∧
    ∀ r (hr : r ≤ q.size) c (hc : c ≤ t.size)
      (hidx : r * (t.size + 1) + c <
        (outerSWDirLoop sm.sub32 openExt32 ext32 q t i dp best dir).2.size),
      DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
        (refSWRowAt_len sm.toSubFn o e q t) r hr c hc
        ((outerSWDirLoop sm.sub32 openExt32 ext32 q t i dp best dir).2[r * (t.size + 1) + c]'hidx) := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  induction hrem : q.size - i generalizing i dp best dir with
  | zero =>
    have hieq : i = q.size := by omega
    subst i
    unfold outerSWDirLoop
    have hnlt : ¬(q.size < q.size) := by omega
    simp only [hnlt, ↓reduceDIte]
    exact ⟨hbest, hsz, hdir⟩
  | succ rem ih =>
    have hi_lt : i < q.size := by omega
    unfold outerSWDirLoop
    simp only [hi_lt, ↓reduceDIte]
    rcases hdp with ⟨hprevLen, hget⟩
    have h0 := hget 0 (Nat.zero_le _)
    have h0B_raw := refSWRowAt_bounded sm o e q t i (by omega) 0 (Nat.zero_le _)
    have hSafe_0 : (i + 0 + 1) * (sm.maxAbs + o + e) ≤ scoreLimit := by
      unfold SafeGotohBound at hSafe
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hSafe
    have h0H_B : ScoreValBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t i)[0]'(by omega)).h :=
      svBounded_mono hSafe_0 h0B_raw.1
    have h0I_B : ScoreValBounded scoreLimit ((refSWRowAt sm.toSubFn o e q t i)[0]'(by omega)).ins :=
      svBounded_mono hSafe_0 h0B_raw.2.1
    let prevH0 := dp.val[0]'(by have := dp.property; omega)
    let prevIns0 := dp.val[1]'(by have := dp.property; omega)
    let iExt0 := subNat32 prevIns0 ext32
    let ins0 := maxI32 (subNat32 prevH0 openExt32) iExt0
    let h0Val := maxI32 0 ins0
    let insExt0 := ins0 == iExt0
    let b0 := packDir .stop0 insExt0 false
    have hcell0 : (refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega) =
        let prev0 := (refSWRowAt sm.toSubFn o e q t i)[0]'(by omega)
        let insSV := ScoreVal.max (prev0.h.subNat (o + e)) (prev0.ins.subNat e)
        { h := ScoreVal.max (.val 0) insSV, ins := insSV, del := .negInf } := by
      have hprevL' : (refSWRowAt sm.toSubFn o e q t i).length = (bytesToList t).length + 1 := by
        rw [bytesToList_length]; exact hprevLen
      simpa [refSWRowAt_succ sm.toSubFn o e q t i hi_lt] using
        swStepRow_getElem_zero sm.toSubFn o e (q[i]'hi_lt) (bytesToList t) _ hprevL'
    have hiExt0_sv : iExt0 = encodeScoreVal (((refSWRowAt sm.toSubFn o e q t i)[0]'(by omega)).ins.subNat e) := by
      dsimp only [iExt0, prevIns0]; simp only [Nat.mul_zero] at h0
      rw [h0.2, subNat32_encode _ e ext32 hE h0I_B heLim]
    have hins0_eq : ins0 = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).ins := by
      dsimp only [ins0, iExt0, prevH0, prevIns0]
      simp only [Nat.mul_zero] at h0
      rw [h0.1, h0.2,
          subNat32_encode _ (o + e) openExt32 hOE h0H_B hoLim,
          subNat32_encode _ e ext32 hE h0I_B heLim,
          maxI32_encode _ _
            (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B))
            (svBounded_mono (by omega) (svBounded_subNat (p := e) h0I_B)),
          hcell0]
    have hh0_eq : h0Val = encodeScoreVal ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).h := by
      dsimp only [h0Val]
      have h0_enc : (0 : Int32) = encodeScoreVal (.val 0) := rfl
      have hinsB : ScoreValBounded 1073741822 ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).ins := by
        rw [hcell0]
        exact svBounded_max (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B))
                            (svBounded_mono (by omega) (svBounded_subNat (p := e) h0I_B))
      rw [hins0_eq, h0_enc, maxI32_encode (.val 0) _ (by simp [ScoreValBounded]) hinsB, hcell0]
    have hb0_spec : DirCellSpec sm o e q t false (refSWRowAt sm.toSubFn o e q t)
        (refSWRowAt_len sm.toSubFn o e q t) (i + 1) (by omega) 0 (Nat.zero_le _) b0 := by
      refine ⟨?_, ?_, fun _ h => by omega⟩
      · simp only [b0, unpackHDir_pack, Bool.false_eq_true, ↓reduceIte, true_and]
        exact sw_col0_h_zero sm.toSubFn o e q t (i + 1)
      · intro r' hr'
        have hri : r' = i := by omega
        subst r'
        simp only [b0, unpackInsExt_pack]
        have hi2B := svBounded_mono (b₂ := 1073741822) (by omega) (svBounded_subNat (p := e) h0I_B)
        have hcell0_iB : ScoreValBounded 1073741822 ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).ins := by
          rw [hcell0]
          exact svBounded_max (svBounded_mono (by omega) (svBounded_subNat (p := o + e) h0H_B)) hi2B
        by_cases hext : insExt0 = true
        · simp only [hext, ↓reduceIte]
          have heq32 : ins0 = iExt0 := beq_iff_eq.mp hext
          rw [hins0_eq, hiExt0_sv] at heq32
          exact encodeScoreVal_inj hcell0_iB hi2B heq32
        · have hext_f : insExt0 = false := Bool.eq_false_iff.mpr hext
          simp only [hext_f, Bool.false_eq_true, ↓reduceIte]
          have hneSV : ((refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)).ins ≠
              ((refSWRowAt sm.toSubFn o e q t i)[0]'(by rw [refSWRowAt_len]; omega)).ins.subNat e := by
            intro heqSV
            exact hext (beq_iff_eq.mpr (by rw [hins0_eq, hiExt0_sv, heqSV]))
          rw [hcell0] at hneSV ⊢
          exact max_ne_ext_implies_open o e _ _ hneSV
    have hbest0_row : SWBestSpec sm o e q t (i + 1) best
        (max (refSWBestScoreAt sm.toSubFn o e q t i)
          (((refSWRowAt sm.toSubFn o e q t (i + 1)).take 1).foldl
            (fun b c => max b (c.h.getValD 0)) 0)) := by
      have htake1 : ((refSWRowAt sm.toSubFn o e q t (i + 1)).take 1).foldl
          (fun b c => max b (c.h.getValD 0)) 0 = 0 := by
        have hz := sw_col0_h_zero sm.toSubFn o e q t (i + 1)
        have hzd : (ScoreVal.val 0).getValD 0 = 0 := rfl
        have htake1_eq : (refSWRowAt sm.toSubFn o e q t (i + 1)).take 1 =
            [(refSWRowAt sm.toSubFn o e q t (i + 1))[0]'(by rw [refSWRowAt_len]; omega)] := by
          have htk : ∀ (xs : List GotohCell) (hne : 0 < xs.length), xs.take 1 = [xs[0]'hne] := by
            intro xs hne
            cases xs with
            | nil => simp at hne
            | cons x rest => rfl
          exact htk _ (by rw [refSWRowAt_len]; omega)
        rw [htake1_eq, List.foldl_cons, List.foldl_nil, hz, hzd]; omega
      rw [htake1]
      have hmax0 : max (refSWBestScoreAt sm.toSubFn o e q t i) 0 =
          refSWBestScoreAt sm.toSubFn o e q t i := by
        have := hbest.hNonneg; omega
      rw [hmax0]
      exact ⟨by have := hbest.hqEnd; omega, hbest.htEnd, hbest.hNonneg, hbest.hBounded,
             hbest.hScore, hbest.hCell⟩
    rcases buildSWInnerDir_spec sm o e openExt32 ext32 hOE hE q t hSafe i hi_lt 0 (Nat.zero_le _)
        prevH0 h0Val negInf32 (setPair dp 0 (Nat.zero_le _) h0Val ins0) best (dir.push b0)
        (by rw [ByteArray.size_push]; omega) (by simpa using h0.1) hh0_eq (by rw [hcell0]; rfl)
        (fun k hk => by
          have hk0 : k = 0 := by omega
          subst k
          rcases setPair_get_eq dp 0 (Nat.zero_le _) h0Val ins0 with ⟨heq1, heq2⟩
          exact ⟨heq1.trans hh0_eq, heq2.trans hins0_eq⟩)
        (fun k hk1 hk2 => by
          rcases setPair_get_ne dp 0 k (Nat.zero_le _) hk2 (by omega) h0Val ins0 with ⟨hne1, hne2⟩
          rcases hget k hk2 with ⟨hg1, hg2⟩
          exact ⟨hne1.trans hg1, hne2.trans hg2⟩)
        hbest0_row
        (fun r hr c hc hidx_lt => by
          have hidx_lt' : r * (t.size + 1) + c < dir.size + 1 := by
            simpa [ByteArray.size_push] using hidx_lt
          by_cases hcur_idx : r * (t.size + 1) + c = dir.size
          · have hrc : r = i + 1 ∧ c = 0 := by
              by_cases hri : r ≤ i
              · have hm : r * (t.size + 1) ≤ i * (t.size + 1) := Nat.mul_le_mul_right _ hri
                have htot : (i + 1) * (t.size + 1) = i * (t.size + 1) + (t.size + 1) := by
                  rw [Nat.add_mul, Nat.one_mul]
                omega
              · have hre : r = i + 1 := by omega
                subst r; exact ⟨rfl, by omega⟩
            rcases hrc with ⟨rfl, rfl⟩
            have hpeq : (dir.push b0)[(i + 1) * (t.size + 1) + 0]'hidx_lt = b0 := by
              simpa [hsz] using ba_push_eq dir b0
            rw [hpeq]; exact hb0_spec
          · have hlt_old : r * (t.size + 1) + c < dir.size := by omega
            have hri : r ≤ i := by
              by_cases hr_le : r ≤ i
              · exact hr_le
              · have hre : r = i + 1 := by omega
                subst r; omega
            rw [ba_push_lt dir b0 _ hlt_old]
            exact hdir r hri c hc hlt_old) with ⟨hdpNext, hbestNext, hszNext, hdirNext⟩
    exact ih (i + 1) (by omega) _ _ _ hdpNext hbestNext hszNext hdirNext (by omega)

/-! ## Top-Level End-to-End Traceback Certification Theorems -/

private theorem nw_boundary_negInf (sm : SubModel32) (o e : Nat) (q t : ByteArray) :
    (∀ c (hc : c ≤ t.size),
      ((refNWRowAt sm.toSubFn o e q t 0)[c]'(by rw [refNWRowAt_len]; omega)).ins = .negInf) ∧
    (∀ r (_hr : r ≤ q.size),
      ((refNWRowAt sm.toSubFn o e q t r)[0]'(by rw [refNWRowAt_len]; omega)).del = .negInf) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [refNWRowAt_zero]
    rw [nwInitRow_getElem o e t.size c (by omega)]
    by_cases hc0 : c == 0 <;> simp [hc0]
  · intro r hr
    cases r with
    | zero =>
      simp only [refNWRowAt_zero]
      rw [nwInitRow_getElem o e t.size 0 (by omega)]; rfl
    | succ r' =>
      have hprevL : (refNWRowAt sm.toSubFn o e q t r').length = (bytesToList t).length + 1 :=
        (refNWRowAt_optimal sm.toSubFn o e q t r').hlen
      simp only [refNWRowAt_succ sm.toSubFn o e q t r' (by omega)]
      rw [nwStepRow_getElem_zero sm.toSubFn o e _ (bytesToList t) _ hprevL]

private theorem sw_boundary_negInf (sm : SubModel32) (o e : Nat) (q t : ByteArray) :
    (∀ c (hc : c ≤ t.size),
      ((refSWRowAt sm.toSubFn o e q t 0)[c]'(by rw [refSWRowAt_len]; omega)).ins = .negInf) ∧
    (∀ r (_hr : r ≤ q.size),
      ((refSWRowAt sm.toSubFn o e q t r)[0]'(by rw [refSWRowAt_len]; omega)).del = .negInf) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp only [refSWRowAt_zero]
    rw [swInitRow_getElem o e t.size c (by omega)]
    by_cases hc0 : c == 0 <;> simp [hc0]
  · intro r hr
    cases r with
    | zero =>
      simp only [refSWRowAt_zero]
      rw [swInitRow_getElem o e t.size 0 (by omega)]; rfl
    | succ r' =>
      have hprevL : (refSWRowAt sm.toSubFn o e q t r').length = (bytesToList t).length + 1 :=
        (refSWRowAt_optimal sm.toSubFn o e q t r').hlen
      simp only [refSWRowAt_succ sm.toSubFn o e q t r' (by omega)]
      rw [swStepRow_getElem_zero sm.toSubFn o e _ (bytesToList t) _ hprevL]

/-- **End-to-End Global Gotoh (`NW`) Traceback Soundness, Exact Score & Optimality Theorem**. -/
theorem execGotohGlobalTrace_valid_and_optimal (sm : SubModel32) (o e : Nat)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size) :
    ValidGlobalTrace (bytesToList q) (bytesToList t) (execGotohGlobalTrace sm o e q t hSafe).2 ∧
    traceAffineScore sm.toSubFn o e (bytesToList q) (bytesToList t)
      (execGotohGlobalTrace sm o e q t hSafe).2 =
        (execGotohGlobalTrace sm o e q t hSafe).1.toInt ∧
    IsOptimalAffineGlobal sm.toSubFn o e (bytesToList q) (bytesToList t)
      (execGotohGlobalTrace sm o e q t hSafe).1.toInt := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  let openExt32 := Int32.ofInt (Int.ofNat (o + e))
  let ext32     := Int32.ofInt (Int.ofNat e)
  have hOE : openExt32.toInt = Int.ofNat (o + e) := by
    simp only [openExt32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
  have hE : ext32.toInt = Int.ofNat e := by
    simp only [ext32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
  rcases nwRow0_dir_spec sm o e q t with ⟨hsz0, hdir0⟩
  have hinitDP : GotohVecMatches t.size (initNWVec o e t.size) (refNWRowAt sm.toSubFn o e q t 0) :=
    initNWVec_matches o e t.size
  rcases outerNWDirLoop_spec sm o e openExt32 ext32 hOE hE q t hSafe 0 (Nat.zero_le _)
      (initNWVec o e t.size) (initNWDirRow q.size t.size) hinitDP hsz0
      (fun r hr c hc hidx => by
        have hr0 : r = 0 := by omega
        subst r
        exact hdir0 c hc hidx) with
    ⟨⟨hlenF, hgetF⟩, hDirSz, hdirAll⟩
  have hlast32 := (hgetF t.size (Nat.le_refl _)).1
  have hB := refNWRowAt_bounded sm o e q t q.size (Nat.le_refl _) t.size (Nat.le_refl _)
  have hH_B : ScoreValBounded scoreLimit ((refNWRowAt sm.toSubFn o e q t q.size)[t.size]'(by omega)).h :=
    svBounded_mono hSafe hB.1
  have hopt := (refNWRowAt_optimal sm.toSubFn o e q t q.size).hopt t.size
    (by rw [bytesToList_length]; omega)
  have hex : ∃ tr, ValidGlobalTrace ((bytesToList q).take q.size) ((bytesToList t).take t.size) tr := by
    have hv := (ValidGlobalTrace.empty_right_replicate ((bytesToList q).take q.size)).append
                 (ValidGlobalTrace.empty_left_replicate ((bytesToList t).take t.size))
    simp only [List.append_nil, List.nil_append] at hv
    exact ⟨_, hv⟩
  rcases hopt.hOpt.nonempty_val hex.choose_spec with ⟨vOpt, hvOpt⟩
  have hvOpt_bd : vOpt.natAbs ≤ scoreLimit := by rw [hvOpt] at hH_B; exact hH_B
  have hscore_toInt : (execGotohGlobalTrace sm o e q t hSafe).1.toInt = vOpt := by
    unfold execGotohGlobalTrace; dsimp only
    rw [hlast32, hvOpt]
    simp only [encodeScoreVal]
    exact i32_ofInt_toInt vOpt (by omega) (by omega)
  rcases nw_boundary_negInf sm o e q t with ⟨hbIns, hbDel⟩
  let dirFinal := (outerNWDirLoop sm.sub32 openExt32 ext32 q t 0 (initNWVec o e t.size)
                    (initNWDirRow q.size t.size)).2
  rcases tbSpec_sound sm o e q t dirFinal hDirSz true (refNWRowAt sm.toSubFn o e q t)
      (refNWRowAt_len sm.toSubFn o e q t) hbIns hbDel
      (fun r hr c hc => hdirAll r hr c hc (by rw [hDirSz]; exact flat_idx_lt hr hc))
      q.size (Nat.le_refl _) t.size (Nat.le_refl _) .main vOpt hvOpt with
    ⟨_, _, hnw0, hvTr, hsTr, _⟩
  simp only [↓reduceIte] at hnw0
  rcases hnw0 with ⟨hqz, htz⟩
  have htr_eq : (execGotohGlobalTrace sm o e q t hSafe).2 =
      (tbSpec q t dirFinal hDirSz q.size (Nat.le_refl _) t.size (Nat.le_refl _) .main).2.2 := by
    unfold execGotohGlobalTrace; dsimp only
    rw [tbLoop_eq_tbSpec, List.append_nil]
  rw [hqz, htz] at hvTr hsTr
  have hsubQ : subslice (bytesToList q) 0 q.size = bytesToList q := by
    simpa [bytesToList_length] using subslice_full (bytesToList q)
  have hsubT : subslice (bytesToList t) 0 t.size = bytesToList t := by
    simpa [bytesToList_length] using subslice_full (bytesToList t)
  rw [hsubQ, hsubT] at hvTr hsTr
  rw [htr_eq, hscore_toInt]
  refine ⟨hvTr, hsTr, ⟨⟨_, hvTr, hsTr⟩, ?_⟩⟩
  have hH := hopt.hOpt
  rw [hvOpt] at hH
  have htakeQ : (bytesToList q).take q.size = bytesToList q :=
    List.take_of_length_le (by rw [bytesToList_length]; omega)
  have htakeT : (bytesToList t).take t.size = bytesToList t :=
    List.take_of_length_le (by rw [bytesToList_length]; omega)
  rw [htakeQ, htakeT] at hH
  exact hH.2

/-- **End-to-End Local Smith-Waterman-Gotoh (`SW`) Traceback Soundness, Exact Score & Optimality Theorem**. -/
theorem execGotohLocalTrace_valid_and_optimal (sm : SubModel32) (o e : Nat)
    (q t : ByteArray) (hSafe : SafeGotohBound sm o e q.size t.size) :
    ValidLocalTrace (bytesToList q) (bytesToList t)
      (execGotohLocalTrace sm o e q t hSafe).qStart
      (execGotohLocalTrace sm o e q t hSafe).qEnd
      (execGotohLocalTrace sm o e q t hSafe).tStart
      (execGotohLocalTrace sm o e q t hSafe).tEnd
      (execGotohLocalTrace sm o e q t hSafe).fullTr ∧
    localTraceScore sm.toSubFn o e (bytesToList q) (bytesToList t)
      (execGotohLocalTrace sm o e q t hSafe).tStart
      (execGotohLocalTrace sm o e q t hSafe).tEnd
      (execGotohLocalTrace sm o e q t hSafe).fullTr =
        (execGotohLocalTrace sm o e q t hSafe).score.toInt ∧
    IsOptimalAffineLocal sm.toSubFn o e (bytesToList q) (bytesToList t)
      (execGotohLocalTrace sm o e q t hSafe).score.toInt := by
  rcases safeBound_parts hSafe with ⟨hoLim, heLim, _⟩
  have hlim_val : scoreLimit = 536870911 := rfl
  let openExt32 := Int32.ofInt (Int.ofNat (o + e))
  let ext32     := Int32.ofInt (Int.ofNat e)
  have hOE : openExt32.toInt = Int.ofNat (o + e) := by
    simp only [openExt32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
  have hE : ext32.toInt = Int.ofNat e := by
    simp only [ext32, Int.ofNat_eq_natCast]; exact i32_ofInt_toInt _ (by omega) (by omega)
  rcases swRow0_dir_spec sm o e q t with ⟨hsz0, hdir0⟩
  have hinitDP : GotohVecMatches t.size (initSWVec t.size) (refSWRowAt sm.toSubFn o e q t 0) :=
    initSWVec_matches o e t.size
  have hinitBest : SWBestSpec sm o e q t 0 { score := 0, qEnd := 0, tEnd := 0 }
      (refSWBestScoreAt sm.toSubFn o e q t 0) := by
    unfold refSWBestScoreAt
    have hr0 : rowMaxH (swInitRow o e t.size) = 0 := by
      unfold rowMaxH
      have hfold : ∀ (cs : List GotohCell), (∀ k (hk : k < cs.length), (cs[k]'hk).h.getValD 0 = 0) →
          cs.foldl (fun b c => max b (c.h.getValD 0)) 0 = 0 := by
        intro cs hcs
        induction cs with
        | nil => rfl
        | cons c rest ih =>
          have hc0 : c.h.getValD 0 = 0 := hcs 0 (by simp)
          simp only [List.foldl_cons, hc0]
          have hm0 : max (0 : Int) 0 = 0 := by omega
          rw [hm0]; exact ih (fun k hk => hcs (k + 1) (by simp; omega))
      apply hfold
      intro j hj
      rw [swInitRow_getElem o e t.size j (by simpa using hj)]
      by_cases hj0 : j == 0 <;> simp [hj0, ScoreVal.getValD]
    rw [hr0]
    refine ⟨Nat.le_refl 0, Nat.zero_le _, Int.le_refl 0, by simp [scoreLimit], rfl, ?_⟩
    simp only [refSWRowAt_zero]
    rw [swInitRow_getElem o e t.size 0 (by omega)]
    rfl
  rcases outerSWDirLoop_spec sm o e openExt32 ext32 hOE hE q t hSafe 0 (Nat.zero_le _)
      (initSWVec t.size) { score := 0, qEnd := 0, tEnd := 0 } (initSWDirRow e q.size t.size)
      hinitDP hinitBest hsz0
      (fun r hr c hc hidx => by
        have hr0 : r = 0 := by omega
        subst r
        exact hdir0 c hc hidx) with
    ⟨hBestSpec, hDirSz, hdirAll⟩
  rw [refSWBestScoreAt_eq_ref] at hBestSpec
  rcases hBestSpec with ⟨hqEnd, htEnd, _, hBd, hScoreEq, hCellOpt⟩
  rcases sw_boundary_negInf sm o e q t with ⟨hbIns, hbDel⟩
  let loopRes := outerSWDirLoop sm.sub32 openExt32 ext32 q t 0
    (initSWVec t.size) { score := 0, qEnd := 0, tEnd := 0 } (initSWDirRow e q.size t.size)
  rcases tbSpec_sound sm o e q t loopRes.2 hDirSz false (refSWRowAt sm.toSubFn o e q t)
      (refSWRowAt_len sm.toSubFn o e q t) hbIns hbDel
      (fun r hr c hc => hdirAll r hr c hc (by rw [hDirSz]; exact flat_idx_lt hr hc))
      loopRes.1.qEnd hqEnd loopRes.1.tEnd htEnd .main
      (refGotohLocalScore sm.toSubFn o e (bytesToList q) (bytesToList t)) hCellOpt with
    ⟨hqOrder, htOrder, _, hvCore, hsCore, _⟩
  have hcond : loopRes.1.qEnd ≤ q.size ∧ loopRes.1.tEnd ≤ t.size := ⟨hqEnd, htEnd⟩
  have hres_eq : execGotohLocalTrace sm o e q t hSafe =
      let tb := tbSpec q t loopRes.2 hDirSz loopRes.1.qEnd hqEnd loopRes.1.tEnd htEnd .main
      { score  := loopRes.1.score
        qStart := tb.1
        qEnd   := loopRes.1.qEnd
        tStart := tb.2.1
        tEnd   := loopRes.1.tEnd
        coreTr := tb.2.2
        fullTr := wrapSoftClips q.size tb.1 loopRes.1.qEnd tb.2.2 } := by
    unfold execGotohLocalTrace; dsimp only
    split
    · rw [tbLoop_eq_tbSpec, List.append_nil]
    · rename_i hncond
      exact False.elim (hncond hcond)
  rw [hres_eq]; dsimp only
  have hscore_toInt : loopRes.1.score.toInt =
      refGotohLocalScore sm.toSubFn o e (bytesToList q) (bytesToList t) := by
    rw [hScoreEq]
    exact i32_ofInt_toInt _ (by omega) (by omega)
  have hqLen : (bytesToList q).length = q.size := bytesToList_length q
  have htLen : (bytesToList t).length = t.size := bytesToList_length t
  have hvLocal : ValidLocalTrace (bytesToList q) (bytesToList t)
      (tbSpec q t loopRes.2 hDirSz loopRes.1.qEnd hqEnd loopRes.1.tEnd htEnd .main).1
      loopRes.1.qEnd
      (tbSpec q t loopRes.2 hDirSz loopRes.1.qEnd hqEnd loopRes.1.tEnd htEnd .main).2.1
      loopRes.1.tEnd
      (wrapSoftClips q.size
        (tbSpec q t loopRes.2 hDirSz loopRes.1.qEnd hqEnd loopRes.1.tEnd htEnd .main).1
        loopRes.1.qEnd
        (tbSpec q t loopRes.2 hDirSz loopRes.1.qEnd hqEnd loopRes.1.tEnd htEnd .main).2.2) :=
    ⟨hqOrder, by rw [hqLen]; exact hqEnd, htOrder, by rw [htLen]; exact htEnd,
     ⟨_, hvCore, by rw [hqLen]⟩⟩
  refine ⟨hvLocal, ?_, ?_⟩
  · unfold localTraceScore
    rw [← hqLen,
        traceAffineScore_wrapSoftClips sm.toSubFn o e (bytesToList q) (bytesToList t)
          _ loopRes.1.qEnd _ loopRes.1.tEnd hqOrder (by rw [hqLen]; exact hqEnd) _ hvCore,
        hsCore, hscore_toInt]
  · rw [hscore_toInt]
    exact refGotohLocalScore_isOptimal sm.toSubFn o e (bytesToList q) (bytesToList t)

end LeanAlign.ExecDP
