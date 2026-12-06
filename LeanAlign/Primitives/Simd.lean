import LeanAlign.Primitives.BitVecSimd

namespace LeanAlign.Primitives.Simd

open LeanAlign.Primitives

/-!
# Level B: Whitelisted `@[extern]` Slice Micro-Kernels & Pure Mathematical Specifications

Strictly enforces the Dual-Track SIMD Architecture:
- Zero `BitVec 256` heap boxing across FFI: every `@[extern]` entrypoint operates on whole
  borrowed `@& ByteArray` slices and unboxed 64/32/8-bit scalars, returning unboxed `UInt64`
  or flat `ByteArray` buffers.
- Every `@[extern]` function has a **100% transparent pure Lean definition** (used directly by
  Layer 3 formal proofs to reduce to `RefDP` and `Spec`) AND an identical `@[noinline]`
  `*_pureSpec` shadow function without `@[extern]` (used by the 100,000+ case Primitive
  Equivalence Fuzzing suite to verify bit-for-bit identity against `AVX-512BW` / `AVX2` /
  `NEON` / `Scalar` C implementations).

Total `@[extern]` primitives in the entire repository: **12** (`≤ 14` hard limit enforced by
`LeanAlignTest/AxiomAudit.lean`).
-/

/-! ## Little-Endian Packing Helpers for Flat `ByteArray` Buffers -/

@[inline]
def pushU32LE (bs : ByteArray) (v : UInt32) : ByteArray :=
  let b0 : UInt8 := (v &&& 0xFF).toUInt8
  let b1 : UInt8 := ((v >>> 8) &&& 0xFF).toUInt8
  let b2 : UInt8 := ((v >>> 16) &&& 0xFF).toUInt8
  let b3 : UInt8 := ((v >>> 24) &&& 0xFF).toUInt8
  (((bs.push b0).push b1).push b2).push b3

@[inline]
def readU32LE (bs : @& ByteArray) (idx : Nat) : UInt32 :=
  if h : 4 * idx + 3 < bs.size then
    let b0 := (bs[4 * idx]'(by omega)).toUInt32
    let b1 := (bs[4 * idx + 1]'(by omega)).toUInt32 <<< 8
    let b2 := (bs[4 * idx + 2]'(by omega)).toUInt32 <<< 16
    let b3 := (bs[4 * idx + 3]'h).toUInt32 <<< 24
    b0 ||| b1 ||| b2 ||| b3
  else
    0

@[inline]
def pushU64LE (bs : ByteArray) (v : UInt64) : ByteArray :=
  let lo : UInt32 := (v &&& 0xFFFFFFFF).toUInt32
  let hi : UInt32 := (v >>> 32).toUInt32
  pushU32LE (pushU32LE bs lo) hi

@[inline]
def readU64LE (bs : @& ByteArray) (idx : Nat) : UInt64 :=
  if h : 8 * idx + 7 < bs.size then
    let b0 := (bs[8 * idx]'(by omega)).toUInt64
    let b1 := (bs[8 * idx + 1]'(by omega)).toUInt64 <<< 8
    let b2 := (bs[8 * idx + 2]'(by omega)).toUInt64 <<< 16
    let b3 := (bs[8 * idx + 3]'(by omega)).toUInt64 <<< 24
    let b4 := (bs[8 * idx + 4]'(by omega)).toUInt64 <<< 32
    let b5 := (bs[8 * idx + 5]'(by omega)).toUInt64 <<< 40
    let b6 := (bs[8 * idx + 6]'(by omega)).toUInt64 <<< 48
    let b7 := (bs[8 * idx + 7]'h).toUInt64 <<< 56
    b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7
  else
    0

@[inline]
def readI32LE (bs : @& ByteArray) (idx : Nat) : Int32 :=
  Int32.ofBitVec (readU32LE bs idx).toBitVec

/-! ## Primitive 1: Longest Common Prefix Skip (`lcpSkip`) -/

def lcpSkipLoop (q : @& ByteArray) (qPos : Nat) (t : @& ByteArray) (tPos : Nat) (acc : UInt64) : UInt64 :=
  if hq : qPos < q.size then
    if ht : tPos < t.size then
      if q[qPos]'hq == t[tPos]'ht then
        lcpSkipLoop q (qPos + 1) t (tPos + 1) (acc + 1)
      else
        acc
    else
      acc
  else
    acc
termination_by q.size - qPos

@[noinline]
def lcpSkip_pureSpec (q : @& ByteArray) (qOff : UInt64) (t : @& ByteArray) (tOff : UInt64) : UInt64 :=
  lcpSkipLoop q qOff.toNat t tOff.toNat 0

@[extern "leanalign_simd_lcp_skip"]
def lcpSkip (q : @& ByteArray) (qOff : UInt64) (t : @& ByteArray) (tOff : UInt64) : UInt64 :=
  lcpSkipLoop q qOff.toNat t tOff.toNat 0

theorem lcpSkip_eq_pureSpec (q : ByteArray) (qOff : UInt64) (t : ByteArray) (tOff : UInt64) :
    lcpSkip q qOff t tOff = lcpSkip_pureSpec q qOff t tOff := rfl

/-! ## Primitive 2: Equal-Slice SIMD Hamming Mismatch Count (`hammingSlice`) -/

def hammingSliceLoop (q t : @& ByteArray) (limit i : Nat) (acc : UInt64) : UInt64 :=
  if _hi : i < limit then
    if hq : i < q.size then
      if ht : i < t.size then
        let step : UInt64 := if q[i]'hq == t[i]'ht then 0 else 1
        hammingSliceLoop q t limit (i + 1) (acc + step)
      else
        acc
    else
      acc
  else
    acc
termination_by limit - i

@[noinline]
def hammingSlice_pureSpec (q : @& ByteArray) (t : @& ByteArray) : UInt64 :=
  hammingSliceLoop q t (min q.size t.size) 0 0

@[extern "leanalign_simd_hamming"]
def hammingSlice (q : @& ByteArray) (t : @& ByteArray) : UInt64 :=
  hammingSliceLoop q t (min q.size t.size) 0 0

theorem hammingSlice_eq_pureSpec (q t : ByteArray) :
    hammingSlice q t = hammingSlice_pureSpec q t := rfl

/-! ## Multi-Block 64-Bit Myers Pure Core (Shared by Primitives 3, 4, 5) -/

/-- Number of 64-bit vertical blocks covering `n` query bytes. -/
@[inline]
def myersNumBlocks (n : Nat) : Nat :=
  (n + 63) / 64

/-- Construct the 64-bit equality mask `Peq[b, ch]` for block `b` of query `q`. -/
def buildPeqWordLoop (q : @& ByteArray) (base k : Nat) (ch : UInt8) (acc : BitVec 64) : BitVec 64 :=
  if hk : k < 64 then
    let acc' :=
      if hidx : base + k < q.size then
        if q[base + k]'hidx == ch then acc ||| (1#64 <<< k) else acc
      else
        acc
    buildPeqWordLoop q base (k + 1) ch acc'
  else
    acc
termination_by 64 - k

@[inline]
def buildPeqWord (q : @& ByteArray) (b : Nat) (ch : UInt8) : BitVec 64 :=
  buildPeqWordLoop q (64 * b) 0 ch 0#64

/-- Multi-block Myers column state for `nBlk = (q.size + 63) / 64` blocks. -/
structure MyersColState where
  vp    : Array (BitVec 64)
  vn    : Array (BitVec 64)
  score : Nat

def initMyersColState (qLen : Nat) : MyersColState :=
  let nBlk := myersNumBlocks qLen
  { vp    := Array.replicate nBlk (BitVec.allOnes 64)
    vn    := Array.replicate nBlk 0#64
    score := qLen }

/-- Advance all `nBlk` blocks of a Myers column by one target byte `tByte`,
    with top-row horizontal carry `hin0Pos` (`true` -> `+1` for `NW`/`SHW`, `false` -> `0` for `HW`). -/
def stepMyersBlocksLoop (q : @& ByteArray) (tByte : UInt8)
    (nBlk remBit b : Nat) (hinP hinN : BitVec 64)
    (vp vn : Array (BitVec 64)) (score : Nat) :
    Array (BitVec 64) × Array (BitVec 64) × Nat :=
  if _hb : b < nBlk then
    let P  := if h1 : b < vp.size then vp[b]'h1 else BitVec.allOnes 64
    let M  := if h2 : b < vn.size then vn[b]'h2 else 0#64
    let Eq := buildPeqWord q b tByte
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    let vp' := vp.setIfInBounds b Pout
    let vn' := vn.setIfInBounds b Mout
    if b + 1 < nBlk then
      let nextHinP := (Ph >>> 63) &&& 1#64
      let nextHinN := (Mh >>> 63) &&& 1#64
      stepMyersBlocksLoop q tByte nBlk remBit (b + 1) nextHinP nextHinN vp' vn' score
    else
      let score' :=
        if Ph.getLsbD remBit then score + 1
        else if Mh.getLsbD remBit then score - 1
        else score
      (vp', vn', score')
  else
    (vp, vn, score)
termination_by nBlk - b

@[inline]
def stepMyersCol (q : @& ByteArray) (tByte : UInt8) (hin0Pos : Bool)
    (st : MyersColState) : MyersColState :=
  let nBlk := myersNumBlocks q.size
  let remBit := (q.size - 1) % 64
  let hinP : BitVec 64 := if hin0Pos then 1#64 else 0#64
  let (vp', vn', sc') := stepMyersBlocksLoop q tByte nBlk remBit 0 hinP 0#64 st.vp st.vn st.score
  { vp := vp', vn := vn', score := sc' }

/-! ## Primitive 3: Multi-Block Myers Score & First Best End (`myersScore`) -/

def myersScoreLoop (q t : @& ByteArray) (hin0Pos trackMin : Bool)
    (j : Nat) (st : MyersColState) (bestD bestEnd : Nat) : Nat × Nat :=
  if hj : j < t.size then
    let st' := stepMyersCol q (t[j]'hj) hin0Pos st
    if trackMin then
      if st'.score < bestD then
        myersScoreLoop q t hin0Pos trackMin (j + 1) st' st'.score (j + 1)
      else
        myersScoreLoop q t hin0Pos trackMin (j + 1) st' bestD bestEnd
    else
      myersScoreLoop q t hin0Pos trackMin (j + 1) st' st'.score (j + 1)
  else
    (bestD, bestEnd)
termination_by t.size - j

def myersScoreCore (q : @& ByteArray) (t : @& ByteArray) (mode : UInt8) : UInt64 :=
  if q.size == 0 then
    if mode == 0 then
      ((UInt64.ofNat t.size) <<< 32) ||| (UInt64.ofNat t.size)
    else
      0
  else
    let hin0Pos := mode != 2
    let trackMin := mode != 0
    let st0 := initMyersColState q.size
    let (bestD, bestEnd) := myersScoreLoop q t hin0Pos trackMin 0 st0 q.size 0
    let finalEnd := if mode == 0 then t.size else bestEnd
    ((UInt64.ofNat bestD) <<< 32) ||| ((UInt64.ofNat finalEnd) &&& 0xFFFFFFFF)

@[noinline]
def myersScore_pureSpec (q : @& ByteArray) (t : @& ByteArray) (mode : UInt8) : UInt64 :=
  myersScoreCore q t mode

@[extern "leanalign_simd_myers_score"]
def myersScore (q : @& ByteArray) (t : @& ByteArray) (mode : UInt8) : UInt64 :=
  myersScoreCore q t mode

theorem myersScore_eq_pureSpec (q t : ByteArray) (mode : UInt8) :
    myersScore q t mode = myersScore_pureSpec q t mode := rfl

/-! ## Primitive 4: Multi-Block Myers All-Columns End Scores (`myersEndScores`) -/

def myersEndScoresLoop (q t : @& ByteArray) (hin0Pos : Bool)
    (j : Nat) (st : MyersColState) (out : ByteArray) : ByteArray :=
  if hj : j < t.size then
    let st' := stepMyersCol q (t[j]'hj) hin0Pos st
    myersEndScoresLoop q t hin0Pos (j + 1) st' (pushU32LE out (UInt32.ofNat st'.score))
  else
    out
termination_by t.size - j

def myersEndScoresEmptyLoop (m j : Nat) (hin0Pos : Bool) (out : ByteArray) : ByteArray :=
  if j ≤ m then
    let v : UInt32 := if hin0Pos then UInt32.ofNat j else 0
    myersEndScoresEmptyLoop m (j + 1) hin0Pos (pushU32LE out v)
  else
    out
termination_by (m + 1) - j

def myersEndScoresCore (q : @& ByteArray) (t : @& ByteArray) (mode : UInt8) : ByteArray :=
  let hin0Pos := mode != 2
  let cap := 4 * (t.size + 1)
  if q.size == 0 then
    myersEndScoresEmptyLoop t.size 0 hin0Pos (ByteArray.emptyWithCapacity cap)
  else
    let st0 := initMyersColState q.size
    let out0 := pushU32LE (ByteArray.emptyWithCapacity cap) (UInt32.ofNat q.size)
    myersEndScoresLoop q t hin0Pos 0 st0 out0

@[noinline]
def myersEndScores_pureSpec (q : @& ByteArray) (t : @& ByteArray) (mode : UInt8) : ByteArray :=
  myersEndScoresCore q t mode

@[extern "leanalign_simd_myers_end_scores"]
def myersEndScores (q : @& ByteArray) (t : @& ByteArray) (mode : UInt8) : ByteArray :=
  myersEndScoresCore q t mode

theorem myersEndScores_eq_pureSpec (q t : ByteArray) (mode : UInt8) :
    myersEndScores q t mode = myersEndScores_pureSpec q t mode := rfl

/-! ## Primitive 5: Multi-Block Myers Bit-Vector Trace Matrix (`myersTraceWords`) -/

def stepMyersTraceBlocksLoop (q : @& ByteArray) (tByte : UInt8)
    (nBlk b : Nat) (hinP hinN : BitVec 64)
    (vp vn : Array (BitVec 64)) (out : ByteArray) :
    Array (BitVec 64) × Array (BitVec 64) × ByteArray :=
  if _hb : b < nBlk then
    let P  := if h1 : b < vp.size then vp[b]'h1 else BitVec.allOnes 64
    let M  := if h2 : b < vn.size then vn[b]'h2 else 0#64
    let Eq := buildPeqWord q b tByte
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    let vp' := vp.setIfInBounds b Pout
    let vn' := vn.setIfInBounds b Mout
    let out1 := pushU64LE out (UInt64.ofBitVec Pout)
    let out2 := pushU64LE out1 (UInt64.ofBitVec Mout)
    let out3 := pushU64LE out2 (UInt64.ofBitVec Ph)
    let out4 := pushU64LE out3 (UInt64.ofBitVec Mh)
    let nextHinP := (Ph >>> 63) &&& 1#64
    let nextHinN := (Mh >>> 63) &&& 1#64
    stepMyersTraceBlocksLoop q tByte nBlk (b + 1) nextHinP nextHinN vp' vn' out4
  else
    (vp, vn, out)
termination_by nBlk - b

def myersTraceColsLoop (q t : @& ByteArray) (effLen : Nat) (hin0Pos : Bool)
    (nBlk j : Nat) (vp vn : Array (BitVec 64)) (out : ByteArray) : ByteArray :=
  if _hj : j < effLen then
    if htj : j < t.size then
      let hinP : BitVec 64 := if hin0Pos then 1#64 else 0#64
      let (vp', vn', out') := stepMyersTraceBlocksLoop q (t[j]'htj) nBlk 0 hinP 0#64 vp vn out
      myersTraceColsLoop q t effLen hin0Pos nBlk (j + 1) vp' vn' out'
    else
      out
  else
    out
termination_by effLen - j

def myersTraceWordsCore (q : @& ByteArray) (t : @& ByteArray) (tLen : UInt64) (mode : UInt8) : ByteArray :=
  let effLen := min t.size tLen.toNat
  let nBlk := myersNumBlocks q.size
  if nBlk == 0 || effLen == 0 then
    ByteArray.empty
  else
    let hin0Pos := mode != 2
    let vp0 := Array.replicate nBlk (BitVec.allOnes 64)
    let vn0 := Array.replicate nBlk 0#64
    let out0 := ByteArray.emptyWithCapacity (32 * nBlk * effLen)
    myersTraceColsLoop q t effLen hin0Pos nBlk 0 vp0 vn0 out0

@[noinline]
def myersTraceWords_pureSpec (q : @& ByteArray) (t : @& ByteArray) (tLen : UInt64) (mode : UInt8) : ByteArray :=
  myersTraceWordsCore q t tLen mode

@[extern "leanalign_simd_myers_trace_words"]
def myersTraceWords (q : @& ByteArray) (t : @& ByteArray) (tLen : UInt64) (mode : UInt8) : ByteArray :=
  myersTraceWordsCore q t tLen mode

theorem myersTraceWords_eq_pureSpec (q t : ByteArray) (tLen : UInt64) (mode : UInt8) :
    myersTraceWords q t tLen mode = myersTraceWords_pureSpec q t tLen mode := rfl

/-! ## Primitive 6: Narrow-Lane (`8-bit -> 16-bit`) Biased Saturating Gotoh `SW` (`gotohSWNarrowScore`) -/

/-- Scan 65536 entries of `subMat256` to determine `(maxPos, bias)` where
    `maxPos = max(0, sub[a,b])`, `bias = max(0, -sub[a,b])`. -/
def scanSubMatBoundsLoop (subMat256 : @& ByteArray) (i maxPos bias : Nat) : Nat × Nat :=
  if i < 65536 then
    let v := (readI32LE subMat256 i).toInt
    let mp := if v > 0 then max maxPos v.toNat else maxPos
    let mb := if v < 0 then max bias (-v).toNat else bias
    scanSubMatBoundsLoop subMat256 (i + 1) mp mb
  else
    (maxPos, bias)
termination_by 65536 - i

/-- Evaluate substitution score `sub(a, b) : Int32` from `subSpec`:
    - 8-byte compact mode (`subSpec.size == 8`): `[matchScore32, negMismatchScore32]`
    - 262,144-byte matrix mode (`subSpec.size == 262144`): `subSpec[a * 256 + b]` -/
@[inline]
def evalSubSpec32 (subSpec : @& ByteArray) (a b : UInt8) : Int32 :=
  if subSpec.size == 8 then
    if a == b then readI32LE subSpec 0 else readI32LE subSpec 1
  else
    readI32LE subSpec (a.toNat * 256 + b.toNat)

/-- Compute `(maxPos, bias)` for either 8-byte compact `subSpec` or 262,144-byte `subSpec`. -/
def subSpecBounds? (subSpec : @& ByteArray) : Option (Nat × Nat) :=
  if subSpec.size == 8 then
    let vm := (readI32LE subSpec 0).toInt
    let vx := (readI32LE subSpec 1).toInt
    let mp1 := if vm > 0 then vm.toNat else 0
    let mp2 := if vx > 0 then max mp1 vx.toNat else mp1
    let mb1 := if vm < 0 then (-vm).toNat else 0
    let mb2 := if vx < 0 then max mb1 (-vx).toNat else mb1
    some (mp2, mb2)
  else if subSpec.size == 262144 then
    some (scanSubMatBoundsLoop subSpec 0 0 0)
  else
    none

/-- Unsigned 16-bit saturating inner SW row scan (models `vpaddusw` / `vpsubusw` / `vpmaxuw`). -/
def swNarrowInner16 (qByte : UInt8) (t : @& ByteArray) (subSpec : @& ByteArray)
    (bias16 openExt16 ext16 : BitVec 16)
    (j : Nat) (diagH leftH leftF : BitVec 16)
    (dpH dpE : Array (BitVec 16)) (rowMax : BitVec 16) :
    Array (BitVec 16) × Array (BitVec 16) × BitVec 16 :=
  if hj : j < t.size then
    let tByte := t[j]'hj
    let upH := if h1 : j + 1 < dpH.size then dpH[j + 1]'h1 else 0#16
    let upE := if h2 : j + 1 < dpE.size then dpE[j + 1]'h2 else 0#16
    let subInt := (evalSubSpec32 subSpec qByte tByte).toInt
    let subBiasedNat := (subInt + Int.ofNat bias16.toNat).toNat
    let subBiased16 : BitVec 16 := BitVec.ofNat 16 subBiasedNat
    let mVal := subsU16 (addsU16 diagH subBiased16) bias16
    let eVal := maxU16 (subsU16 upH openExt16) (subsU16 upE ext16)
    let fVal := maxU16 (subsU16 leftH openExt16) (subsU16 leftF ext16)
    let hVal := maxU16 mVal (maxU16 eVal fVal)
    let dpH' := dpH.setIfInBounds (j + 1) hVal
    let dpE' := dpE.setIfInBounds (j + 1) eVal
    let rowMax' := maxU16 rowMax hVal
    swNarrowInner16 qByte t subSpec bias16 openExt16 ext16 (j + 1) upH hVal fVal dpH' dpE' rowMax'
  else
    (dpH, dpE, rowMax)
termination_by t.size - j

def swNarrowOuter16 (q t : @& ByteArray) (subSpec : @& ByteArray)
    (bias16 openExt16 ext16 : BitVec 16)
    (i : Nat) (dpH dpE : Array (BitVec 16)) (best : BitVec 16) : BitVec 16 :=
  if hi : i < q.size then
    let prevH0 := if h0 : 0 < dpH.size then dpH[0]'h0 else 0#16
    let prevE0 := if h1 : 0 < dpE.size then dpE[0]'h1 else 0#16
    let e0 := maxU16 (subsU16 prevH0 openExt16) (subsU16 prevE0 ext16)
    let dpH0 := dpH.setIfInBounds 0 0#16
    let dpE0 := dpE.setIfInBounds 0 e0
    let (dpH', dpE', best') :=
      swNarrowInner16 (q[i]'hi) t subSpec bias16 openExt16 ext16 0 prevH0 0#16 0#16 dpH0 dpE0 best
    swNarrowOuter16 q t subSpec bias16 openExt16 ext16 (i + 1) dpH' dpE' best'
  else
    best
termination_by q.size - i

/-- Flag `1ULL <<< 63` signaling narrow-lane saturation (caller falls back to exact `Int32`). -/
@[inline]
def simdOverflowFlag : UInt64 := (1 : UInt64) <<< 63

def gotohSWNarrowScoreCore (q : @& ByteArray) (t : @& ByteArray) (subSpec : @& ByteArray)
    (gapOpen gapExtend : UInt32) : UInt64 :=
  match subSpecBounds? subSpec with
  | none => simdOverflowFlag
  | some (maxPos, bias) =>
    let openExt := gapOpen.toNat + gapExtend.toNat
    if bias + maxPos ≥ 65535 || openExt ≥ 65535 then
      simdOverflowFlag
    else
      let ceil16 := 65535 - bias - maxPos
      let bias16 := BitVec.ofNat 16 bias
      let openExt16 := BitVec.ofNat 16 openExt
      let ext16 := BitVec.ofNat 16 gapExtend.toNat
      let dpH0 := Array.replicate (t.size + 1) 0#16
      let dpE0 := Array.replicate (t.size + 1) 0#16
      let maxH16 := swNarrowOuter16 q t subSpec bias16 openExt16 ext16 0 dpH0 dpE0 0#16
      if maxH16.toNat ≥ ceil16 then
        simdOverflowFlag
      else
        maxH16.toNat.toUInt64

@[noinline]
def gotohSWNarrowScore_pureSpec (q : @& ByteArray) (t : @& ByteArray) (subSpec : @& ByteArray)
    (gapOpen gapExtend : UInt32) : UInt64 :=
  gotohSWNarrowScoreCore q t subSpec gapOpen gapExtend

@[extern "leanalign_simd_gotoh_sw_narrow"]
def gotohSWNarrowScore (q : @& ByteArray) (t : @& ByteArray) (subSpec : @& ByteArray)
    (gapOpen gapExtend : UInt32) : UInt64 :=
  gotohSWNarrowScoreCore q t subSpec gapOpen gapExtend

theorem gotohSWNarrowScore_eq_pureSpec (q t subSpec : ByteArray) (gapOpen gapExtend : UInt32) :
    gotohSWNarrowScore q t subSpec gapOpen gapExtend =
      gotohSWNarrowScore_pureSpec q t subSpec gapOpen gapExtend := rfl

/-! ## Primitive 7: Workspace-Accelerated Gotoh Global (`NW`) Score (`gotohNWScoreFast`) -/

@[inline]
def nwNegInf32 : Int32 := -1073741824

@[inline]
def nwMaxI32 (a b : Int32) : Int32 :=
  if a ≥ b then a else b

@[inline]
def nwAddI32 (x d : Int32) : Int32 :=
  if x == nwNegInf32 then nwNegInf32 else x + d

@[inline]
def nwSubI32 (x p : Int32) : Int32 :=
  if x == nwNegInf32 then nwNegInf32 else x - p

def nwFastInner (qByte : UInt8) (t : @& ByteArray) (subSpec : @& ByteArray)
    (openExt32 ext32 : Int32) (j : Nat) (diagH leftH leftF : Int32)
    (dpH dpE : Array Int32) : Array Int32 × Array Int32 :=
  if hj : j < t.size then
    let tByte := t[j]'hj
    let upH := if h1 : j + 1 < dpH.size then dpH[j + 1]'h1 else nwNegInf32
    let upE := if h2 : j + 1 < dpE.size then dpE[j + 1]'h2 else nwNegInf32
    let sub32 := evalSubSpec32 subSpec qByte tByte
    let mVal := nwAddI32 diagH sub32
    let eVal := nwMaxI32 (nwSubI32 upH openExt32) (nwSubI32 upE ext32)
    let fVal := nwMaxI32 (nwSubI32 leftH openExt32) (nwSubI32 leftF ext32)
    let hVal := nwMaxI32 mVal (nwMaxI32 eVal fVal)
    nwFastInner qByte t subSpec openExt32 ext32 (j + 1) upH hVal fVal
      (dpH.setIfInBounds (j + 1) hVal) (dpE.setIfInBounds (j + 1) eVal)
  else
    (dpH, dpE)
termination_by t.size - j

def nwFastOuter (q t : @& ByteArray) (subSpec : @& ByteArray)
    (openExt32 ext32 : Int32) (i : Nat) (dpH dpE : Array Int32) : Array Int32 :=
  if hi : i < q.size then
    let prevH0 := if h0 : 0 < dpH.size then dpH[0]'h0 else 0
    let prevE0 := if h1 : 0 < dpE.size then dpE[0]'h1 else nwNegInf32
    let e0 := nwMaxI32 (nwSubI32 prevH0 openExt32) (nwSubI32 prevE0 ext32)
    let dpH0 := dpH.setIfInBounds 0 e0
    let dpE0 := dpE.setIfInBounds 0 e0
    let (dpH', dpE') := nwFastInner (q[i]'hi) t subSpec openExt32 ext32 0 prevH0 e0 nwNegInf32 dpH0 dpE0
    nwFastOuter q t subSpec openExt32 ext32 (i + 1) dpH' dpE'
  else
    dpH
termination_by q.size - i

def gotohNWScoreFastCore (q : @& ByteArray) (t : @& ByteArray) (subSpec : @& ByteArray)
    (gapOpen gapExtend : UInt32) : UInt64 :=
  match subSpecBounds? subSpec with
  | none => simdOverflowFlag
  | some (maxPos, bias) =>
    let maxAbs := max maxPos bias
    let o := gapOpen.toNat
    let e := gapExtend.toNat
    if (q.size + t.size + 1) * (maxAbs + o + e) > 536870911 then
      simdOverflowFlag
    else
      let openExt32 := Int32.ofInt (Int.ofNat (o + e))
      let ext32 := Int32.ofInt (Int.ofNat e)
      let dpH0 := Array.ofFn (fun (k : Fin (t.size + 1)) =>
        if k.val == 0 then (0 : Int32) else Int32.ofInt (-(Int.ofNat (o + e * k.val))))
      let dpE0 := Array.replicate (t.size + 1) nwNegInf32
      let finalH := nwFastOuter q t subSpec openExt32 ext32 0 dpH0 dpE0
      let res32 := if hlast : t.size < finalH.size then finalH[t.size]'hlast else 0
      (UInt64.ofBitVec (res32.toBitVec.zeroExtend 64))

@[noinline]
def gotohNWScoreFast_pureSpec (q : @& ByteArray) (t : @& ByteArray) (subSpec : @& ByteArray)
    (gapOpen gapExtend : UInt32) : UInt64 :=
  gotohNWScoreFastCore q t subSpec gapOpen gapExtend

@[extern "leanalign_simd_gotoh_nw_score"]
def gotohNWScoreFast (q : @& ByteArray) (t : @& ByteArray) (subSpec : @& ByteArray)
    (gapOpen gapExtend : UInt32) : UInt64 :=
  gotohNWScoreFastCore q t subSpec gapOpen gapExtend

theorem gotohNWScoreFast_eq_pureSpec (q t subSpec : ByteArray) (gapOpen gapExtend : UInt32) :
    gotohNWScoreFast q t subSpec gapOpen gapExtend =
      gotohNWScoreFast_pureSpec q t subSpec gapOpen gapExtend := rfl

/-! ## Primitive 8: Longest Common Suffix Skip on Slices (`lcsSkip`) -/

def lcsSkipLoop (q : @& ByteArray) (qEnd : Nat) (t : @& ByteArray) (tEnd : Nat)
    (lim k : Nat) : UInt64 :=
  if _hk : k < lim then
    let qi := qEnd - 1 - k
    let ti := tEnd - 1 - k
    if hq : qi < q.size then
      if ht : ti < t.size then
        if q[qi]'hq == t[ti]'ht then
          lcsSkipLoop q qEnd t tEnd lim (k + 1)
        else
          k.toUInt64
      else
        k.toUInt64
    else
      k.toUInt64
  else
    k.toUInt64
termination_by lim - k

def lcsSkipCore (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) : UInt64 :=
  let qStart := min qOff.toNat q.size
  let qEff := min qLen.toNat (q.size - qStart)
  let tStart := min tOff.toNat t.size
  let tEff := min tLen.toNat (t.size - tStart)
  let lim := min qEff tEff
  lcsSkipLoop q (qStart + qEff) t (tStart + tEff) lim 0

@[noinline]
def lcsSkip_pureSpec (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) : UInt64 :=
  lcsSkipCore q qOff qLen t tOff tLen

@[extern "leanalign_simd_lcs_skip"]
def lcsSkip (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) : UInt64 :=
  lcsSkipCore q qOff qLen t tOff tLen

theorem lcsSkip_eq_pureSpec (q : ByteArray) (qOff qLen : UInt64)
    (t : ByteArray) (tOff tLen : UInt64) :
    lcsSkip q qOff qLen t tOff tLen = lcsSkip_pureSpec q qOff qLen t tOff tLen := rfl

/-! ## Primitive 9: Active-Block Banded Multi-Block Myers (`myersBandedScore`) -/

@[inline]
def simdAbsDiff (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

def simdUkkonenDiagBounds (n m T : Nat) : Int × Int :=
  let p : Int := Int.ofNat ((T - simdAbsDiff n m) / 2)
  if n ≤ m then
    (-(Int.ofNat (m - n)) - p, p)
  else
    (-p, Int.ofNat (n - m) + p)

def simdUkkonenRowMin (n m T j : Nat) : Nat :=
  let (dMin, _) := simdUkkonenDiagBounds n m T
  let raw : Int := Int.ofNat j + dMin
  if raw ≤ 0 then 0 else raw.toNat

def simdUkkonenRowMax (n m T j : Nat) : Nat :=
  let (_, dMax) := simdUkkonenDiagBounds n m T
  let raw : Int := Int.ofNat j + dMax
  if raw ≤ 0 then 0 else min n raw.toNat

def buildSlicePeqWordLoop (q : @& ByteArray) (qStart n base k : Nat)
    (ch : UInt8) (acc : BitVec 64) : BitVec 64 :=
  if _hk : k < 64 then
    let acc' :=
      if base + k < n then
        if hidx : qStart + base + k < q.size then
          if q[qStart + base + k]'hidx == ch then acc ||| (1#64 <<< k) else acc
        else
          acc
      else
        acc
    buildSlicePeqWordLoop q qStart n base (k + 1) ch acc'
  else
    acc
termination_by 64 - k

@[inline]
def buildSlicePeqWord (q : @& ByteArray) (qStart n b : Nat) (ch : UInt8) : BitVec 64 :=
  buildSlicePeqWordLoop q qStart n (64 * b) 0 ch 0#64

def popcount64Loop (w : BitVec 64) (k acc : Nat) : Nat :=
  if k < 64 then
    let s := if w.getLsbD k then 1 else 0
    popcount64Loop w (k + 1) (acc + s)
  else
    acc
termination_by 64 - k

@[inline]
def popcount64 (w : BitVec 64) : Nat :=
  popcount64Loop w 0 0

def popcountPrefix64 (w : BitVec 64) (rem : Nat) : Nat :=
  let mask : BitVec 64 :=
    if rem ≥ 64 then BitVec.allOnes 64 else (1#64 <<< rem) - 1#64
  popcount64 (w &&& mask)

def advanceTopBlocksLoop (vp vn : Array (BitVec 64)) (b bTarget score : Nat) : Nat :=
  if b < bTarget then
    let P := if h1 : b < vp.size then vp[b]'h1 else BitVec.allOnes 64
    let M := if h2 : b < vn.size then vn[b]'h2 else 0#64
    let score' := (score + popcount64 P) - popcount64 M
    advanceTopBlocksLoop vp vn (b + 1) bTarget score'
  else
    score
termination_by bTarget - b

def stepBandedBlocksLoop (q : @& ByteArray) (qStart n : Nat) (tByte : UInt8)
    (b bHi : Nat) (hinP hinN : BitVec 64)
    (vp vn : Array (BitVec 64)) : Array (BitVec 64) × Array (BitVec 64) :=
  if b ≤ bHi then
    let P := if h1 : b < vp.size then vp[b]'h1 else BitVec.allOnes 64
    let M := if h2 : b < vn.size then vn[b]'h2 else 0#64
    let Eq := buildSlicePeqWord q qStart n b tByte
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    let vp' := vp.setIfInBounds b Pout
    let vn' := vn.setIfInBounds b Mout
    let nextHinP := (Ph >>> 63) &&& 1#64
    let nextHinN := (Mh >>> 63) &&& 1#64
    stepBandedBlocksLoop q qStart n tByte (b + 1) bHi nextHinP nextHinN vp' vn'
  else
    (vp, vn)
termination_by (bHi + 1) - b

def myersBandedColsLoop (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m T nBlk j bLo topScore : Nat)
    (vp vn : Array (BitVec 64)) : Nat × Nat × Array (BitVec 64) × Array (BitVec 64) :=
  if _hj : j < m then
    let j1 := j + 1
    let rMin := simdUkkonenRowMin n m T j1
    let rMax := simdUkkonenRowMax n m T j1
    let reqLo := if rMin == 0 then 0 else min (nBlk - 1) ((rMin - 1) / 64)
    let bLo' := max bLo reqLo
    let bHi' := max bLo' (min (nBlk - 1) (rMax / 64))
    let topAtNewLo := advanceTopBlocksLoop vp vn bLo bLo' topScore
    let topNext := topAtNewLo + 1
    let tByte := if ht : tStart + j < t.size then t[tStart + j]'ht else 0
    let (vp', vn') := stepBandedBlocksLoop q qStart n tByte bLo' bHi' 1#64 0#64 vp vn
    myersBandedColsLoop q qStart n t tStart m T nBlk j1 bLo' topNext vp' vn'
  else
    (bLo, topScore, vp, vn)
termination_by m - j

def myersBandedScoreCore (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) (maxDist : UInt64) : UInt64 :=
  let qStart := min qOff.toNat q.size
  let n := min qLen.toNat (q.size - qStart)
  let tStart := min tOff.toNat t.size
  let m := min tLen.toNat (t.size - tStart)
  let T := maxDist.toNat
  let exceeded := if maxDist == UInt64.ofNat (UInt64.size - 1) then maxDist else maxDist + 1
  if simdAbsDiff n m > T then
    exceeded
  else if n == 0 then
    if m ≤ T then m.toUInt64 else exceeded
  else if m == 0 then
    if n ≤ T then n.toUInt64 else exceeded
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
    if finalDist ≤ T then finalDist.toUInt64 else exceeded

@[noinline]
def myersBandedScore_pureSpec (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) (maxDist : UInt64) : UInt64 :=
  myersBandedScoreCore q qOff qLen t tOff tLen maxDist

@[extern "leanalign_simd_myers_banded"]
def myersBandedScore (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) (maxDist : UInt64) : UInt64 :=
  myersBandedScoreCore q qOff qLen t tOff tLen maxDist

theorem myersBandedScore_eq_pureSpec (q : ByteArray) (qOff qLen : UInt64)
    (t : ByteArray) (tOff tLen maxDist : UInt64) :
    myersBandedScore q qOff qLen t tOff tLen maxDist =
      myersBandedScore_pureSpec q qOff qLen t tOff tLen maxDist := rfl

/-! ## Primitive 10: Bidirectional Myers Hirschberg Midpoint Split (`myersHirschbergSplit`) -/

def buildRevSlicePeqWordLoop (q : @& ByteArray) (qStart n base k : Nat)
    (ch : UInt8) (acc : BitVec 64) : BitVec 64 :=
  if _hk : k < 64 then
    let acc' :=
      if base + k < n then
        let qi := qStart + (n - 1 - (base + k))
        if hidx : qi < q.size then
          if q[qi]'hidx == ch then acc ||| (1#64 <<< k) else acc
        else
          acc
      else
        acc
    buildRevSlicePeqWordLoop q qStart n base (k + 1) ch acc'
  else
    acc
termination_by 64 - k

@[inline]
def buildRevSlicePeqWord (q : @& ByteArray) (qStart n b : Nat) (ch : UInt8) : BitVec 64 :=
  buildRevSlicePeqWordLoop q qStart n (64 * b) 0 ch 0#64

def stepSliceMyersBlocksLoop (q : @& ByteArray) (qStart n : Nat) (revQ : Bool) (tByte : UInt8)
    (nBlk remBit b : Nat) (hinP hinN : BitVec 64)
    (vp vn : Array (BitVec 64)) (score : Nat) :
    Array (BitVec 64) × Array (BitVec 64) × Nat :=
  if _hb : b < nBlk then
    let P := if h1 : b < vp.size then vp[b]'h1 else BitVec.allOnes 64
    let M := if h2 : b < vn.size then vn[b]'h2 else 0#64
    let Eq := if revQ then buildRevSlicePeqWord q qStart n b tByte else buildSlicePeqWord q qStart n b tByte
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    let vp' := vp.setIfInBounds b Pout
    let vn' := vn.setIfInBounds b Mout
    if b + 1 < nBlk then
      let nextHinP := (Ph >>> 63) &&& 1#64
      let nextHinN := (Mh >>> 63) &&& 1#64
      stepSliceMyersBlocksLoop q qStart n revQ tByte nBlk remBit (b + 1) nextHinP nextHinN vp' vn' score
    else
      let score' :=
        if Ph.getLsbD remBit then score + 1
        else if Mh.getLsbD remBit then score - 1
        else score
      (vp', vn', score')
  else
    (vp, vn, score)
termination_by nBlk - b

def myersSliceRowScoresLoop (q : @& ByteArray) (qStart n : Nat) (revQ : Bool)
    (t : @& ByteArray) (tStart m : Nat) (revT : Bool)
    (nBlk remBit j : Nat) (st : MyersColState) (out : Array Nat) : Array Nat :=
  if _hj : j < m then
    let ti := if revT then tStart + (m - 1 - j) else tStart + j
    let tByte := if ht : ti < t.size then t[ti]'ht else 0
    let (vp', vn', sc') :=
      stepSliceMyersBlocksLoop q qStart n revQ tByte nBlk remBit 0 1#64 0#64 st.vp st.vn st.score
    let st' : MyersColState := { vp := vp', vn := vn', score := sc' }
    myersSliceRowScoresLoop q qStart n revQ t tStart m revT nBlk remBit (j + 1) st' (out.push sc')
  else
    out
termination_by m - j

def myersSliceRowScores (q : @& ByteArray) (qStart n : Nat) (revQ : Bool)
    (t : @& ByteArray) (tStart m : Nat) (revT : Bool) : Array Nat :=
  if n == 0 then
    Array.ofFn (fun (k : Fin (m + 1)) => k.val)
  else
    let nBlk := myersNumBlocks n
    let remBit := (n - 1) % 64
    let st0 := initMyersColState n
    let out0 := (Array.mkEmpty (m + 1)).push n
    myersSliceRowScoresLoop q qStart n revQ t tStart m revT nBlk remBit 0 st0 out0

def findBestHirschbergMidLoop (fwd rev : @& Array Nat) (m j bestD bestJ : Nat) : Nat × Nat :=
  if j ≤ m then
    let dL := if h1 : j < fwd.size then fwd[j]'h1 else 0
    let dR := if h2 : m - j < rev.size then rev[m - j]'h2 else 0
    let tot := dL + dR
    if tot < bestD then
      findBestHirschbergMidLoop fwd rev m (j + 1) tot j
    else
      findBestHirschbergMidLoop fwd rev m (j + 1) bestD bestJ
  else
    (bestD, bestJ)
termination_by (m + 1) - j

def myersHirschbergSplitCore (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) : UInt64 :=
  let qStart := min qOff.toNat q.size
  let n := min qLen.toNat (q.size - qStart)
  let tStart := min tOff.toNat t.size
  let m := min tLen.toNat (t.size - tStart)
  let mid := n / 2
  let fwd := myersSliceRowScores q qStart mid false t tStart m false
  let rev := myersSliceRowScores q (qStart + mid) (n - mid) true t tStart m true
  let d0 := (if h1 : 0 < fwd.size then fwd[0]'h1 else 0) +
            (if h2 : m < rev.size then rev[m]'h2 else 0)
  let (bestD, bestJ) := findBestHirschbergMidLoop fwd rev m 1 d0 0
  ((UInt64.ofNat bestD) <<< 32) ||| ((UInt64.ofNat bestJ) &&& 0xFFFFFFFF)

@[noinline]
def myersHirschbergSplit_pureSpec (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) : UInt64 :=
  myersHirschbergSplitCore q qOff qLen t tOff tLen

@[extern "leanalign_simd_myers_hirschberg_split"]
def myersHirschbergSplit (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64) : UInt64 :=
  myersHirschbergSplitCore q qOff qLen t tOff tLen

theorem myersHirschbergSplit_eq_pureSpec (q : ByteArray) (qOff qLen : UInt64)
    (t : ByteArray) (tOff tLen : UInt64) :
    myersHirschbergSplit q qOff qLen t tOff tLen =
      myersHirschbergSplit_pureSpec q qOff qLen t tOff tLen := rfl

/-! ## Primitive 11: Exact Gap-Affine Wavefront Score (`wfaScoreSlice`) -/

@[inline]
def wfNull32 : Int32 := -1073741824

def wfSliceExtendFwd (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m : Nat) (k : Int) (j : Nat) : Nat :=
  if 0 ≤ Int.ofNat j - k then
    let i := (Int.ofNat j - k).toNat
    if i < n then
      if j < m then
        if hq : qStart + i < q.size then
          if ht : tStart + j < t.size then
            if q[qStart + i]'hq == t[tStart + j]'ht then
              wfSliceExtendFwd q qStart n t tStart m k (j + 1)
            else
              j
          else
            j
        else
          j
      else
        j
    else
      j
  else
    j
termination_by m - j

def wfSliceExtendRev (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m : Nat) (kr : Int) (jr : Nat) : Nat :=
  if 0 ≤ Int.ofNat jr - kr then
    let ir := (Int.ofNat jr - kr).toNat
    if ir < n then
      if jr < m then
        let qi := qStart + (n - 1 - ir)
        let ti := tStart + (m - 1 - jr)
        if hq : qi < q.size then
          if ht : ti < t.size then
            if q[qi]'hq == t[ti]'ht then
              wfSliceExtendRev q qStart n t tStart m kr (jr + 1)
            else
              jr
          else
            jr
        else
          jr
      else
        jr
    else
      jr
  else
    jr
termination_by m - jr

structure WfBand where
  lo   : Int
  hi   : Int
  mArr : Array Int32
  iArr : Array Int32
  dArr : Array Int32

@[inline]
def wfBandEmpty : WfBand :=
  { lo := 1, hi := 0, mArr := #[], iArr := #[], dArr := #[] }

@[inline]
def wfBandGetM (b : @& WfBand) (k : Int) : Int32 :=
  if b.lo ≤ k && k ≤ b.hi then
    let idx := (k - b.lo).toNat
    if h : idx < b.mArr.size then b.mArr[idx]'h else wfNull32
  else
    wfNull32

@[inline]
def wfBandGetI (b : @& WfBand) (k : Int) : Int32 :=
  if b.lo ≤ k && k ≤ b.hi then
    let idx := (k - b.lo).toNat
    if h : idx < b.iArr.size then b.iArr[idx]'h else wfNull32
  else
    wfNull32

@[inline]
def wfBandGetD (b : @& WfBand) (k : Int) : Int32 :=
  if b.lo ≤ k && k ≤ b.hi then
    let idx := (k - b.lo).toNat
    if h : idx < b.dArr.size then b.dArr[idx]'h else wfNull32
  else
    wfNull32

@[inline]
def wfInc32 (v : Int32) : Int32 :=
  if v < 0 then wfNull32 else v + 1

def wfTrimLoLoop (mA iA dA : @& Array Int32) (idx len : Nat) : Nat :=
  if idx < len then
    let mv := if h1 : idx < mA.size then mA[idx]'h1 else wfNull32
    let iv := if h2 : idx < iA.size then iA[idx]'h2 else wfNull32
    let dv := if h3 : idx < dA.size then dA[idx]'h3 else wfNull32
    if mv < 0 && iv < 0 && dv < 0 then
      wfTrimLoLoop mA iA dA (idx + 1) len
    else
      idx
  else
    len
termination_by len - idx

def wfTrimHiLoop (mA iA dA : @& Array Int32) (rem : Nat) : Nat :=
  match rem with
  | 0 => 0
  | r + 1 =>
    let mv := if h1 : r < mA.size then mA[r]'h1 else wfNull32
    let iv := if h2 : r < iA.size then iA[r]'h2 else wfNull32
    let dv := if h3 : r < dA.size then dA[r]'h3 else wfNull32
    if mv < 0 && iv < 0 && dv < 0 then
      wfTrimHiLoop mA iA dA r
    else
      r + 1

def wfBuildBandLoop (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m : Nat) (isRev : Bool)
    (bSub bOE bE : @& WfBand) (lo : Int) (span idx : Nat)
    (mA iA dA : Array Int32) : WfBand :=
  if idx < span then
    let k : Int := lo + Int.ofNat idx
    let iOpen := wfBandGetM bOE (k + 1)
    let iExt  := wfBandGetI bE (k + 1)
    let iv    := nwMaxI32 iOpen iExt
    let dOpen := wfInc32 (wfBandGetM bOE (k - 1))
    let dExt  := wfInc32 (wfBandGetD bE (k - 1))
    let dv    := nwMaxI32 dOpen dExt
    let mSub  := wfInc32 (wfBandGetM bSub k)
    let m0    := nwMaxI32 mSub (nwMaxI32 iv dv)
    let mv : Int32 :=
      if m0 ≥ 0 && 0 ≤ m0.toInt - k then
        let j0 := m0.toInt.toNat
        let jEnd :=
          if isRev then wfSliceExtendRev q qStart n t tStart m k j0
          else wfSliceExtendFwd q qStart n t tStart m k j0
        Int32.ofInt (Int.ofNat jEnd)
      else
        wfNull32
    wfBuildBandLoop q qStart n t tStart m isRev bSub bOE bE lo span (idx + 1)
      (mA.push mv) (iA.push iv) (dA.push dv)
  else
    let tLo := wfTrimLoLoop mA iA dA 0 span
    if tLo ≥ span then
      wfBandEmpty
    else
      let tHi := wfTrimHiLoop mA iA dA span
      if tLo == 0 && tHi == span then
        { lo := lo, hi := lo + Int.ofNat span - 1, mArr := mA, iArr := iA, dArr := dA }
      else
        { lo := lo + Int.ofNat tLo
          hi := lo + Int.ofNat tHi - 1
          mArr := mA.extract tLo tHi
          iArr := iA.extract tLo tHi
          dArr := dA.extract tLo tHi }
termination_by span - idx

def wfBandBoundsUnion (b1 b2 b3 : @& WfBand) : Option (Int × Int) :=
  let u1 : Option (Int × Int) := if b1.lo ≤ b1.hi then some (b1.lo, b1.hi) else none
  let u2 : Option (Int × Int) :=
    if b2.lo ≤ b2.hi then
      match u1 with
      | none => some (b2.lo - 1, b2.hi + 1)
      | some (l, h) => some (min l (b2.lo - 1), max h (b2.hi + 1))
    else u1
  if b3.lo ≤ b3.hi then
    match u2 with
    | none => some (b3.lo - 1, b3.hi + 1)
    | some (l, h) => some (min l (b3.lo - 1), max h (b3.hi + 1))
  else u2

def wfStepBand (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m : Nat) (isRev : Bool) (clampDiag : Bool)
    (tx to te s : Nat) (hist : @& Array WfBand) : WfBand :=
  let bSub := if s ≥ tx then (if h : s - tx < hist.size then hist[s - tx]'h else wfBandEmpty) else wfBandEmpty
  let bOE  := if s ≥ to + te then (if h : s - (to + te) < hist.size then hist[s - (to + te)]'h else wfBandEmpty) else wfBandEmpty
  let bE   := if s ≥ te then (if h : s - te < hist.size then hist[s - te]'h else wfBandEmpty) else wfBandEmpty
  match wfBandBoundsUnion bSub bOE bE with
  | none => wfBandEmpty
  | some (rawLo, rawHi) =>
    let lo := if clampDiag then max (-(Int.ofNat n)) rawLo else rawLo
    let hi := if clampDiag then min (Int.ofNat m) rawHi else rawHi
    if lo > hi then
      wfBandEmpty
    else
      let span := (hi - lo + 1).toNat
      wfBuildBandLoop q qStart n t tStart m isRev bSub bOE bE lo span 0
        (Array.mkEmpty span) (Array.mkEmpty span) (Array.mkEmpty span)

def wfaScoreLoop (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m tx to te maxS s : Nat)
    (kEnd : Int) (hist : Array WfBand) : UInt64 :=
  let cur :=
    if s == 0 then
      let j0 := wfSliceExtendFwd q qStart n t tStart m 0 0
      { lo := 0, hi := 0
        mArr := #[Int32.ofInt (Int.ofNat j0)]
        iArr := #[wfNull32]
        dArr := #[wfNull32] : WfBand }
    else
      wfStepBand q qStart n t tStart m false false tx to te s hist
  let mEnd := wfBandGetM cur kEnd
  if mEnd ≥ 0 && Int.ofNat m ≤ mEnd.toInt then
    s.toUInt64
  else if s < maxS then
    wfaScoreLoop q qStart n t tStart m tx to te maxS (s + 1) kEnd (hist.push cur)
  else
    simdOverflowFlag
termination_by maxS - s

def wfaScoreSliceCore (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64)
    (tx to te maxSteps : UInt32) : UInt64 :=
  let qStart := min qOff.toNat q.size
  let n := min qLen.toNat (q.size - qStart)
  let tStart := min tOff.toNat t.size
  let m := min tLen.toNat (t.size - tStart)
  if tx == 0 || te == 0 || maxSteps.toNat ≥ 536870912 ||
     n ≥ 536870912 || m ≥ 536870912 then
    simdOverflowFlag
  else
    let kEnd : Int := Int.ofNat m - Int.ofNat n
    wfaScoreLoop q qStart n t tStart m tx.toNat to.toNat te.toNat maxSteps.toNat 0 kEnd #[]

@[noinline]
def wfaScoreSlice_pureSpec (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64)
    (tx to te maxSteps : UInt32) : UInt64 :=
  wfaScoreSliceCore q qOff qLen t tOff tLen tx to te maxSteps

@[extern "leanalign_simd_wfa_score"]
def wfaScoreSlice (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64)
    (tx to te maxSteps : UInt32) : UInt64 :=
  wfaScoreSliceCore q qOff qLen t tOff tLen tx to te maxSteps

theorem wfaScoreSlice_eq_pureSpec (q : ByteArray) (qOff qLen : UInt64)
    (t : ByteArray) (tOff tLen : UInt64) (tx to te maxSteps : UInt32) :
    wfaScoreSlice q qOff qLen t tOff tLen tx to te maxSteps =
      wfaScoreSlice_pureSpec q qOff qLen t tOff tLen tx to te maxSteps := rfl

/-! ## Primitive 12: Linear-Space Bidirectional WFA Midpoint Split (`wfaBiSplitSlice`) -/

structure BiMidAcc where
  found : Bool
  bestS : Nat
  stMid : Nat
  iMid  : Nat
  jMid  : Nat

@[inline]
def pickInteriorMid (n m : Nat) (kf jLo jHi : Int) : Option (Nat × Nat) :=
  if jLo ≤ jHi then
    let jMid0 := (jLo + jHi).toNat / 2
    let iMid0 := (Int.ofNat jMid0 - kf).toNat
    let (iM, jM) :=
      if iMid0 + jMid0 == 0 && jLo < jHi then
        let j1 := jHi.toNat
        ((Int.ofNat j1 - kf).toNat, j1)
      else if iMid0 + jMid0 == n + m && jLo < jHi then
        let j1 := jLo.toNat
        ((Int.ofNat j1 - kf).toNat, j1)
      else
        (iMid0, jMid0)
    if iM ≤ n && jM ≤ m && 0 < iM + jM && iM + jM < n + m then
      some (iM, jM)
    else
      none
  else
    none

def biScanDiagLoop (n m to sf sr : Nat) (kEnd : Int)
    (fBand rBand : @& WfBand) (kf kfHi : Int) (acc : BiMidAcc) : BiMidAcc :=
  if kf ≤ kfHi then
    let kr : Int := kEnd - kf
    -- 1. M + M overlap (`stMid = 0`, penalty `sf + sr`)
    let acc1 :=
      let totM := sf + sr
      if !acc.found || totM < acc.bestS then
        let jf32 := wfBandGetM fBand kf
        let jr32 := wfBandGetM rBand kr
        if jf32 ≥ 0 && jr32 ≥ 0 && jf32.toInt + jr32.toInt ≥ Int.ofNat m then
          let jLo := max (0 : Int) (max kf (Int.ofNat m - jr32.toInt))
          let jHi := min (Int.ofNat m) (min (Int.ofNat n + kf) jf32.toInt)
          match pickInteriorMid n m kf jLo jHi with
          | some (iM, jM) => { found := true, bestS := totM, stMid := 0, iMid := iM, jMid := jM }
          | none => acc
        else acc
      else acc
    -- 2. I + I overlap (`stMid = 1`, penalty `sf + sr - to`, requires `1 <= iMid <= n - 1`)
    let acc2 :=
      if n ≥ 2 && sf + sr ≥ to then
        let totI := sf + sr - to
        if !acc1.found || totI < acc1.bestS then
          let jf32 := wfBandGetI fBand kf
          let jr32 := wfBandGetI rBand kr
          if jf32 ≥ 0 && jr32 ≥ 0 && jf32.toInt + jr32.toInt ≥ Int.ofNat m then
            let jLo := max (0 : Int) (max (kf + 1) (Int.ofNat m - jr32.toInt))
            let jHi := min (Int.ofNat m) (min (Int.ofNat (n - 1) + kf) jf32.toInt)
            match pickInteriorMid n m kf jLo jHi with
            | some (iM, jM) => { found := true, bestS := totI, stMid := 1, iMid := iM, jMid := jM }
            | none => acc1
          else acc1
        else acc1
      else acc1
    -- 3. D + D overlap (`stMid = 2`, penalty `sf + sr - to`, requires `1 <= jMid <= m - 1`)
    let acc3 :=
      if m ≥ 2 && sf + sr ≥ to then
        let totD := sf + sr - to
        if !acc2.found || totD < acc2.bestS then
          let jf32 := wfBandGetD fBand kf
          let jr32 := wfBandGetD rBand kr
          if jf32 ≥ 0 && jr32 ≥ 0 && jf32.toInt + jr32.toInt ≥ Int.ofNat m then
            let jLo := max (1 : Int) (max kf (Int.ofNat m - jr32.toInt))
            let jHi := min (Int.ofNat (m - 1)) (min (Int.ofNat n + kf) jf32.toInt)
            match pickInteriorMid n m kf jLo jHi with
            | some (iM, jM) => { found := true, bestS := totD, stMid := 2, iMid := iM, jMid := jM }
            | none => acc2
          else acc2
        else acc2
      else acc2
    biScanDiagLoop n m to sf sr kEnd fBand rBand (kf + 1) kfHi acc3
  else
    acc
termination_by (kfHi + 1 - kf).toNat

@[inline]
def biCheckPair (n m to sf sr : Nat) (kEnd : Int)
    (fHist rHist : @& Array WfBand) (acc : BiMidAcc) : BiMidAcc :=
  let fB := if h1 : sf < fHist.size then fHist[sf]'h1 else wfBandEmpty
  let rB := if h2 : sr < rHist.size then rHist[sr]'h2 else wfBandEmpty
  if fB.lo > fB.hi || rB.lo > rB.hi then
    acc
  else
    let kfLo := max (-(Int.ofNat n)) (max fB.lo (kEnd - rB.hi))
    let kfHi := min (Int.ofNat m) (min fB.hi (kEnd - rB.lo))
    if kfLo > kfHi then acc
    else biScanDiagLoop n m to sf sr kEnd fB rB kfLo kfHi acc

def biCheckFwdVsPrevLoop (n m to s rem : Nat) (kEnd : Int)
    (fHist rHist : @& Array WfBand) (acc : BiMidAcc) : BiMidAcc :=
  match rem with
  | 0 => biCheckPair n m to s s kEnd fHist rHist acc
  | d + 1 =>
    let acc' := biCheckPair n m to s (s - (d + 1)) kEnd fHist rHist acc
    biCheckFwdVsPrevLoop n m to s d kEnd fHist rHist acc'

def biCheckRevVsPrevLoop (n m to s rem : Nat) (kEnd : Int)
    (fHist rHist : @& Array WfBand) (acc : BiMidAcc) : BiMidAcc :=
  match rem with
  | 0 => acc
  | d + 1 =>
    let acc' := biCheckPair n m to (s - (d + 1)) s kEnd fHist rHist acc
    biCheckRevVsPrevLoop n m to s d kEnd fHist rHist acc'

def wfInitBiFwd (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m : Nat) (stIn : UInt8) : WfBand :=
  let j0 := Int32.ofInt (Int.ofNat (wfSliceExtendFwd q qStart n t tStart m 0 0))
  let iv0 : Int32 := if stIn == 1 then 0 else wfNull32
  let dv0 : Int32 := if stIn == 2 then 0 else wfNull32
  { lo := 0, hi := 0, mArr := #[j0], iArr := #[iv0], dArr := #[dv0] }

def wfInitBiRev (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m : Nat) (tc : UInt8) : WfBand :=
  if tc == 1 then
    { lo := 0, hi := 0, mArr := #[wfNull32], iArr := #[0], dArr := #[wfNull32] }
  else if tc == 2 then
    { lo := 0, hi := 0, mArr := #[wfNull32], iArr := #[wfNull32], dArr := #[0] }
  else
    let jr0 := Int32.ofInt (Int.ofNat (wfSliceExtendRev q qStart n t tStart m 0 0))
    { lo := 0, hi := 0, mArr := #[jr0], iArr := #[wfNull32], dArr := #[wfNull32] }

def wfaBiSplitLoop (q : @& ByteArray) (qStart n : Nat)
    (t : @& ByteArray) (tStart m tx to te maxStep maxHalfS s : Nat)
    (stIn tc : UInt8) (kEnd : Int)
    (fHist rHist : Array WfBand) (acc : BiMidAcc) : BiMidAcc :=
  let fCur :=
    if s == 0 then wfInitBiFwd q qStart n t tStart m stIn
    else wfStepBand q qStart n t tStart m false true tx to te s fHist
  let rCur :=
    if s == 0 then wfInitBiRev q qStart n t tStart m tc
    else wfStepBand q qStart n t tStart m true true tx to te s rHist
  let fHist' := fHist.push fCur
  let rHist' := rHist.push rCur
  let win := min s maxStep
  let acc1 := biCheckFwdVsPrevLoop n m to s win kEnd fHist' rHist' acc
  let acc2 := biCheckRevVsPrevLoop n m to s win kEnd fHist' rHist' acc1
  if acc2.found && 2 * s ≥ acc2.bestS + to + maxStep then
    acc2
  else if s < maxHalfS then
    wfaBiSplitLoop q qStart n t tStart m tx to te maxStep maxHalfS (s + 1)
      stIn tc kEnd fHist' rHist' acc2
  else
    acc2
termination_by maxHalfS - s

def wfaBiSplitSliceCore (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64)
    (tx to te : UInt32) (stIn tc : UInt8) : UInt64 :=
  let qStart := min qOff.toNat q.size
  let n := min qLen.toNat (q.size - qStart)
  let tStart := min tOff.toNat t.size
  let m := min tLen.toNat (t.size - tStart)
  if tx == 0 || te == 0 || n + m ≤ 2 ||
     n ≥ 1048576 || m ≥ 1048576 ||
     tx.toNat > 16384 || to.toNat > 16384 || te.toNat > 16384 then
    0
  else
    let x := tx.toNat
    let o := to.toNat
    let e := te.toNat
    let maxStep := max x (o + e)
    let maxHalfS := min 1048575 (((n + m + 2) * (o + e + x)) / 2 + maxStep + 2)
    let kEnd : Int := Int.ofNat m - Int.ofNat n
    let initAcc : BiMidAcc := { found := false, bestS := 0, stMid := 0, iMid := 0, jMid := 0 }
    let res := wfaBiSplitLoop q qStart n t tStart m x o e maxStep maxHalfS 0 stIn tc kEnd #[] #[] initAcc
    if !res.found || res.bestS ≥ 2097152 || res.iMid ≥ 1048576 || res.jMid ≥ 1048576 then
      0
    else
      ((1 : UInt64) <<< 63) |||
      (((UInt64.ofNat res.stMid) &&& 0x3) <<< 61) |||
      (((UInt64.ofNat res.bestS) &&& 0x1FFFFF) <<< 40) |||
      (((UInt64.ofNat res.iMid) &&& 0xFFFFF) <<< 20) |||
      ((UInt64.ofNat res.jMid) &&& 0xFFFFF)

@[noinline]
def wfaBiSplitSlice_pureSpec (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64)
    (tx to te : UInt32) (stIn tc : UInt8) : UInt64 :=
  wfaBiSplitSliceCore q qOff qLen t tOff tLen tx to te stIn tc

@[extern "leanalign_simd_biwfa_split"]
def wfaBiSplitSlice (q : @& ByteArray) (qOff qLen : UInt64)
    (t : @& ByteArray) (tOff tLen : UInt64)
    (tx to te : UInt32) (stIn tc : UInt8) : UInt64 :=
  wfaBiSplitSliceCore q qOff qLen t tOff tLen tx to te stIn tc

theorem wfaBiSplitSlice_eq_pureSpec (q : ByteArray) (qOff qLen : UInt64)
    (t : ByteArray) (tOff tLen : UInt64) (tx to te : UInt32) (stIn tc : UInt8) :
    wfaBiSplitSlice q qOff qLen t tOff tLen tx to te stIn tc =
      wfaBiSplitSlice_pureSpec q qOff qLen t tOff tLen tx to te stIn tc := rfl

end LeanAlign.Primitives.Simd
