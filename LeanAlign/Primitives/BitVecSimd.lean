import Std.Tactic.BVDecide

namespace LeanAlign.Primitives

/-!
# Level A: Bit-Vector & Narrow-Lane SIMD Register Algebra (`bv_decide` Certified)

Provides machine-checked fixed-width register semantics for:
1. Packed byte-lane inequality masks (`neqLaneMask64`).
2. Myers (1999) / Edlib 64-bit multi-block bit-parallel carry recurrence (`myersStep64`),
   proving all 64 lanes match the scalar edit-distance delta state machine via `bv_decide`.
3. Farrar (2007) unsigned 8-bit (`UInt8`) and 16-bit (`UInt16`) biased saturating SIMD lane
   instructions (`addsU8`, `subsU8`, `maxU8`, `addsU16`, `subsU16`, `maxU16`), proving via
   `bv_decide` that non-saturating lanes reproduce exact integer Smith-Waterman arithmetic.
-/

/-! ## 1. Packed 64-Bit Byte-Lane Comparison -/

@[inline]
def getByteLane64 (w : BitVec 64) (i : Fin 8) : BitVec 8 :=
  (w >>> (i.val * 8)).truncate 8

@[inline]
def neqLaneMask64 (a b : BitVec 64) : BitVec 8 :=
  let diff := a ^^^ b
  let b0 : BitVec 8 := if diff.extractLsb'  0 8 == 0#8 then 0#8 else 1#8
  let b1 : BitVec 8 := if diff.extractLsb'  8 8 == 0#8 then 0#8 else 2#8
  let b2 : BitVec 8 := if diff.extractLsb' 16 8 == 0#8 then 0#8 else 4#8
  let b3 : BitVec 8 := if diff.extractLsb' 24 8 == 0#8 then 0#8 else 8#8
  let b4 : BitVec 8 := if diff.extractLsb' 32 8 == 0#8 then 0#8 else 16#8
  let b5 : BitVec 8 := if diff.extractLsb' 40 8 == 0#8 then 0#8 else 32#8
  let b6 : BitVec 8 := if diff.extractLsb' 48 8 == 0#8 then 0#8 else 64#8
  let b7 : BitVec 8 := if diff.extractLsb' 56 8 == 0#8 then 0#8 else 128#8
  b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7

theorem neqLaneMask64_bit0 (a b : BitVec 64) :
    (neqLaneMask64 a b).getLsbD 0 = decide (a.extractLsb' 0 8 ≠ b.extractLsb' 0 8) := by
  simp only [neqLaneMask64]
  bv_decide

theorem neqLaneMask64_bit7 (a b : BitVec 64) :
    (neqLaneMask64 a b).getLsbD 7 = decide (a.extractLsb' 56 8 ≠ b.extractLsb' 56 8) := by
  simp only [neqLaneMask64]
  bv_decide

theorem neqLaneMask64_symm (a b : BitVec 64) :
    neqLaneMask64 a b = neqLaneMask64 b a := by
  simp only [neqLaneMask64]
  bv_decide

/-! ## 2. Myers 64-Bit Multi-Block Bit-Parallel Algebra (`myersStep64`) -/

/-- Execute one 64-row Myers bit-parallel block step with incoming horizontal carry
    `(hinP, hinN)` (`hin = hinP - hinN ∈ {-1, 0, +1}`).
    Returns `(Pout, Mout, Ph, Mh)` where:
    - `(Pout, Mout)` encode the new vertical deltas `col'[k+1] - col'[k] ∈ {-1, 0, +1}`
    - `(Ph, Mh)` encode the horizontal deltas `col'[k+1] - col[k+1] ∈ {-1, 0, +1}` (carry-out at bit `k`). -/
@[inline]
def myersStep64 (P M Eq hinP hinN : BitVec 64) :
    BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 :=
  let Xv   := Eq ||| M
  let EqH  := Eq ||| hinN
  let Xh   := (((EqH &&& P) + P) ^^^ P) ||| EqH
  let Ph   := M ||| ~~~(Xh ||| P)
  let Mh   := P &&& Xh
  let PhS  := (Ph <<< 1) ||| hinP
  let MhS  := (Mh <<< 1) ||| hinN
  let Pout := MhS ||| ~~~(Xv ||| PhS)
  let Mout := PhS &&& Xv
  (Pout, Mout, Ph, Mh)

/-- Scalar single-cell outgoing `+1` horizontal delta (`col'[k+1] - col[k+1] == +1`). -/
@[simp]
def scalarCellPh (dvP dvN eq _dhP dhN : Bool) : Bool :=
  dvN || ((!dvP) && (!eq) && (!dhN))

/-- Scalar single-cell outgoing `-1` horizontal delta (`col'[k+1] - col[k+1] == -1`). -/
@[simp]
def scalarCellMh (dvP _dvN eq _dhP dhN : Bool) : Bool :=
  dvP && (eq || dhN)

/-- Scalar single-cell outgoing `+1` vertical delta (`col'[k+1] - col'[k] == +1`). -/
@[simp]
def scalarCellPv (_dvP dvN eq dhP dhN : Bool) : Bool :=
  dhN || ((!dhP) && (!eq) && (!dvN))

/-- Scalar single-cell outgoing `-1` vertical delta (`col'[k+1] - col'[k] == -1`). -/
@[simp]
def scalarCellMv (_dvP dvN eq dhP _dhN : Bool) : Bool :=
  dhP && (eq || dvN)

/-- Disjointness invariant preservation across all 64 lanes of `myersStep64` (`bv_decide`). -/
theorem myersStep64_disjoint (P M Eq hinP hinN : BitVec 64)
    (hPM : P &&& M = 0#64)
    (hHinP : hinP &&& ~~~1#64 = 0#64)
    (hHinN : hinN &&& ~~~1#64 = 0#64)
    (hHinDisj : hinP &&& hinN = 0#64) :
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    (Pout &&& Mout = 0#64) ∧ (Ph &&& Mh = 0#64) := by
  simp only [myersStep64]
  bv_decide

/-- Lane `0` of `myersStep64` matches the scalar delta transformer fed by `(hinP, hinN)` (`bv_decide`). -/
theorem myersStep64_lane0 (P M Eq hinP hinN : BitVec 64)
    (hPM : P &&& M = 0#64)
    (hHinP : hinP &&& ~~~1#64 = 0#64)
    (hHinN : hinN &&& ~~~1#64 = 0#64)
    (hHinDisj : hinP &&& hinN = 0#64) :
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    Ph.getLsbD 0 = scalarCellPh (P.getLsbD 0) (M.getLsbD 0) (Eq.getLsbD 0) (hinP.getLsbD 0) (hinN.getLsbD 0) ∧
    Mh.getLsbD 0 = scalarCellMh (P.getLsbD 0) (M.getLsbD 0) (Eq.getLsbD 0) (hinP.getLsbD 0) (hinN.getLsbD 0) ∧
    Pout.getLsbD 0 = scalarCellPv (P.getLsbD 0) (M.getLsbD 0) (Eq.getLsbD 0) (hinP.getLsbD 0) (hinN.getLsbD 0) ∧
    Mout.getLsbD 0 = scalarCellMv (P.getLsbD 0) (M.getLsbD 0) (Eq.getLsbD 0) (hinP.getLsbD 0) (hinN.getLsbD 0) := by
  simp only [myersStep64, scalarCellPh, scalarCellMh, scalarCellPv, scalarCellMv]
  bv_decide

/-- Lanes `1 .. 63` of `myersStep64` match the scalar delta transformer fed by `(Ph[k], Mh[k])` (`bv_decide`). -/
theorem myersStep64_lane_succ_bv (P M Eq hinP hinN : BitVec 64) (k : BitVec 6)
    (hk : k < 63#6)
    (hPM : P &&& M = 0#64)
    (hHinP : hinP &&& ~~~1#64 = 0#64)
    (hHinN : hinN &&& ~~~1#64 = 0#64)
    (hHinDisj : hinP &&& hinN = 0#64) :
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    let idx  := k.zeroExtend 64
    let idx1 := (k + 1#6).zeroExtend 64
    let bit (v : BitVec 64) (s : BitVec 64) : Bool := ((v >>> s) &&& 1#64) == 1#64
    bit Ph idx1 = scalarCellPh (bit P idx1) (bit M idx1) (bit Eq idx1) (bit Ph idx) (bit Mh idx) ∧
    bit Mh idx1 = scalarCellMh (bit P idx1) (bit M idx1) (bit Eq idx1) (bit Ph idx) (bit Mh idx) ∧
    bit Pout idx1 = scalarCellPv (bit P idx1) (bit M idx1) (bit Eq idx1) (bit Ph idx) (bit Mh idx) ∧
    bit Mout idx1 = scalarCellMv (bit P idx1) (bit M idx1) (bit Eq idx1) (bit Ph idx) (bit Mh idx) := by
  simp only [myersStep64, scalarCellPh, scalarCellMh, scalarCellPv, scalarCellMv]
  bv_decide

private theorem getLsbD_eq_shift_bit (v : BitVec 64) (k : BitVec 6) :
    (((v >>> k.zeroExtend 64) &&& 1#64) == 1#64) = v.getLsbD k.toNat := by
  have h1 : (((v >>> k.zeroExtend 64) &&& 1#64) == 1#64) = ((v >>> k.zeroExtend 64).getLsbD 0) := by
    bv_decide
  have hze : (k.zeroExtend 64).toNat = k.toNat := by
    rw [BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by have := k.isLt; omega)
  rw [h1, BitVec.ushiftRight_eq', hze, BitVec.getLsbD_ushiftRight]
  simp

/-- `Nat`-indexed version of `myersStep64_lane_succ_bv` for direct inductive column proofs. -/
theorem myersStep64_lane_succ (P M Eq hinP hinN : BitVec 64) (k : Nat) (hk : k < 63)
    (hPM : P &&& M = 0#64)
    (hHinP : hinP &&& ~~~1#64 = 0#64)
    (hHinN : hinN &&& ~~~1#64 = 0#64)
    (hHinDisj : hinP &&& hinN = 0#64) :
    let (Pout, Mout, Ph, Mh) := myersStep64 P M Eq hinP hinN
    Ph.getLsbD (k + 1) = scalarCellPh (P.getLsbD (k + 1)) (M.getLsbD (k + 1)) (Eq.getLsbD (k + 1)) (Ph.getLsbD k) (Mh.getLsbD k) ∧
    Mh.getLsbD (k + 1) = scalarCellMh (P.getLsbD (k + 1)) (M.getLsbD (k + 1)) (Eq.getLsbD (k + 1)) (Ph.getLsbD k) (Mh.getLsbD k) ∧
    Pout.getLsbD (k + 1) = scalarCellPv (P.getLsbD (k + 1)) (M.getLsbD (k + 1)) (Eq.getLsbD (k + 1)) (Ph.getLsbD k) (Mh.getLsbD k) ∧
    Mout.getLsbD (k + 1) = scalarCellMv (P.getLsbD (k + 1)) (M.getLsbD (k + 1)) (Eq.getLsbD (k + 1)) (Ph.getLsbD k) (Mh.getLsbD k) := by
  let kbv : BitVec 6 := BitVec.ofNat 6 k
  have hkbv_nat : kbv.toNat = k := by
    simp [kbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 64)]
  have hkbv_lt : kbv < 63#6 := by
    rw [BitVec.lt_def, hkbv_nat]; exact hk
  have hkbv1_nat : (kbv + 1#6).toNat = k + 1 := by
    rw [BitVec.toNat_add, hkbv_nat]
    change (k + 1) % 64 = k + 1
    exact Nat.mod_eq_of_lt (by omega)
  have hbv := myersStep64_lane_succ_bv P M Eq hinP hinN kbv hkbv_lt hPM hHinP hHinN hHinDisj
  dsimp only at hbv ⊢
  simp only [getLsbD_eq_shift_bit, hkbv_nat, hkbv1_nat] at hbv
  exact hbv

/-- Signed delta `-1, 0, +1` decoded from disjoint `(posBit, negBit)`. -/
@[inline]
def deltaOfBits (posBit negBit : Bool) : Int :=
  (if posBit then 1 else 0) - (if negBit then 1 else 0)

/-- Fundamental bridge between `scalarCell*` Boolean logic and the `Nat` edit-distance cell recurrence
    `nextVal = min (diag + sub) (min (upCur + 1) (left + 1))`! -/
theorem scalarCell_dp_step (diag left upCur : Nat) (dvP dvN eq dhP dhN : Bool)
    (hDisjV : !(dvP && dvN) = true)
    (hDisjH : !(dhP && dhN) = true)
    (hV : (left : Int) - (diag : Int) = deltaOfBits dvP dvN)
    (hH : (upCur : Int) - (diag : Int) = deltaOfBits dhP dhN) :
    let sub := if eq then 0 else 1
    let nextVal := min (diag + sub) (min (upCur + 1) (left + 1))
    let ph := scalarCellPh dvP dvN eq dhP dhN
    let mh := scalarCellMh dvP dvN eq dhP dhN
    let pv := scalarCellPv dvP dvN eq dhP dhN
    let mv := scalarCellMv dvP dvN eq dhP dhN
    !(ph && mh) = true ∧
    !(pv && mv) = true ∧
    (nextVal : Int) - (left : Int) = deltaOfBits ph mh ∧
    (nextVal : Int) - (upCur : Int) = deltaOfBits pv mv := by
  intro sub nextVal ph mh pv mv
  cases dvP <;> cases dvN <;>
    (try (simp at hDisjV)) <;>
    cases dhP <;> cases dhN <;>
    (try (simp at hDisjH)) <;>
    cases eq <;> {
      have hnv : nextVal ≤ diag + sub ∧ nextVal ≤ upCur + 1 ∧ nextVal ≤ left + 1 ∧
          (nextVal = diag + sub ∨ nextVal = upCur + 1 ∨ nextVal = left + 1) := by
        dsimp only [nextVal]; omega
      clear_value nextVal
      simp [sub, ph, mh, pv, mv,
            scalarCellPh, scalarCellMh, scalarCellPv, scalarCellMv, deltaOfBits] at hnv hV hH ⊢
      omega
    }

/-! ## 3. Narrow-Lane Biased Saturating SIMD Algebra (`BitVec 8` & `BitVec 16`) -/

/-- Unsigned 8-bit saturating add (`vpaddusb` / `vqaddq_u8`). -/
@[inline]
def addsU8 (a b : BitVec 8) : BitVec 8 :=
  let sum : BitVec 9 := a.zeroExtend 9 + b.zeroExtend 9
  if sum > 255#9 then 255#8 else sum.truncate 8

/-- Unsigned 8-bit saturating subtract (`vpsubusb` / `vqsubq_u8`). -/
@[inline]
def subsU8 (a b : BitVec 8) : BitVec 8 :=
  if a ≥ b then a - b else 0#8

/-- Unsigned 8-bit lane maximum (`vpmaxub` / `vmaxq_u8`). -/
@[inline]
def maxU8 (a b : BitVec 8) : BitVec 8 :=
  if a ≥ b then a else b

/-- Unsigned 16-bit saturating add (`vpaddusw` / `vqaddq_u16`). -/
@[inline]
def addsU16 (a b : BitVec 16) : BitVec 16 :=
  let sum : BitVec 17 := a.zeroExtend 17 + b.zeroExtend 17
  if sum > 65535#17 then 65535#16 else sum.truncate 16

/-- Unsigned 16-bit saturating subtract (`vpsubusw` / `vqsubq_u16`). -/
@[inline]
def subsU16 (a b : BitVec 16) : BitVec 16 :=
  if a ≥ b then a - b else 0#16

/-- Unsigned 16-bit lane maximum (`vpmaxuw` / `vmaxq_u16`). -/
@[inline]
def maxU16 (a b : BitVec 16) : BitVec 16 :=
  if a ≥ b then a else b

/-- Non-saturating 8-bit biased diagonal step (`subsU8 (addsU8 h subBias) bias`) matches
    exact clamped integer arithmetic whenever `h.toNat + subBias.toNat ≤ 255` (`bv_decide`). -/
theorem biasedAddSubU8_exact (h subBias bias : BitVec 8)
    (hNoSat : h.zeroExtend 9 + subBias.zeroExtend 9 ≤ 255#9) :
    let res := subsU8 (addsU8 h subBias) bias
    res.zeroExtend 9 =
      if h.zeroExtend 9 + subBias.zeroExtend 9 ≥ bias.zeroExtend 9 then
        h.zeroExtend 9 + subBias.zeroExtend 9 - bias.zeroExtend 9
      else
        0#9 := by
  simp only [addsU8, subsU8]
  bv_decide

/-- Non-saturating 16-bit biased diagonal step (`subsU16 (addsU16 h subBias) bias`) matches
    exact clamped integer arithmetic whenever `h.toNat + subBias.toNat ≤ 65535` (`bv_decide`). -/
theorem biasedAddSubU16_exact (h subBias bias : BitVec 16)
    (hNoSat : h.zeroExtend 17 + subBias.zeroExtend 17 ≤ 65535#17) :
    let res := subsU16 (addsU16 h subBias) bias
    res.zeroExtend 17 =
      if h.zeroExtend 17 + subBias.zeroExtend 17 ≥ bias.zeroExtend 17 then
        h.zeroExtend 17 + subBias.zeroExtend 17 - bias.zeroExtend 17
      else
        0#17 := by
  simp only [addsU16, subsU16]
  bv_decide

/-! ## 64-Bit Carry Shift & `UInt64` `(hi32, lo32)` Packing Lemmas (`bv_decide`) -/

theorem shift63_hin_props (Ph Mh : BitVec 64) (hDisj : Ph &&& Mh = 0#64) :
    let hinP := (Ph >>> 63) &&& 1#64
    let hinN := (Mh >>> 63) &&& 1#64
    hinP &&& ~~~1#64 = 0#64 ∧
    hinN &&& ~~~1#64 = 0#64 ∧
    hinP &&& hinN = 0#64 ∧
    hinP.getLsbD 0 = Ph.getLsbD 63 ∧
    hinN.getLsbD 0 = Mh.getLsbD 63 ∧
    !(Ph.getLsbD 63 && Mh.getLsbD 63) = true := by
  refine ⟨by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide, by bv_decide⟩

theorem u32_le_bytes_roundtrip (v : UInt32) :
    let b0 := ((v &&& 0xFF).toUInt8).toUInt32
    let b1 := (((v >>> 8) &&& 0xFF).toUInt8).toUInt32 <<< 8
    let b2 := (((v >>> 16) &&& 0xFF).toUInt8).toUInt32 <<< 16
    let b3 := (((v >>> 24) &&& 0xFF).toUInt8).toUInt32 <<< 24
    (b0 ||| b1 ||| b2 ||| b3) = v := by
  bv_decide

theorem u64_le_bytes_roundtrip (v : UInt64) :
    let lo : UInt32 := (v &&& 0xFFFFFFFF).toUInt32
    let hi : UInt32 := (v >>> 32).toUInt32
    let b0 := ((lo &&& 0xFF).toUInt8).toUInt64
    let b1 := (((lo >>> 8) &&& 0xFF).toUInt8).toUInt64 <<< 8
    let b2 := (((lo >>> 16) &&& 0xFF).toUInt8).toUInt64 <<< 16
    let b3 := (((lo >>> 24) &&& 0xFF).toUInt8).toUInt64 <<< 24
    let b4 := ((hi &&& 0xFF).toUInt8).toUInt64 <<< 32
    let b5 := (((hi >>> 8) &&& 0xFF).toUInt8).toUInt64 <<< 40
    let b6 := (((hi >>> 16) &&& 0xFF).toUInt8).toUInt64 <<< 48
    let b7 := (((hi >>> 24) &&& 0xFF).toUInt8).toUInt64 <<< 56
    (b0 ||| b1 ||| b2 ||| b3 ||| b4 ||| b5 ||| b6 ||| b7) = v := by
  bv_decide

theorem u64_pack_hi (d e : Nat) (hd : d < UInt32.size) :
    ((((UInt64.ofNat d) <<< 32) ||| ((UInt64.ofNat e) &&& 0xFFFFFFFF)) >>> 32).toNat = d := by
  have hbv : ∀ (x y : BitVec 64), x < (1#64 <<< 32) →
      (((x <<< 32) ||| (y &&& 0xFFFFFFFF#64)) >>> 32) = x := by
    intro x y hx; bv_decide
  have hd2 : d < 2 ^ 64 := by change d < 4294967296 at hd; omega
  have h2 : (BitVec.ofNat 64 d).toNat = d := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd2]
  have hlt : BitVec.ofNat 64 d < (1#64 <<< 32) := by
    rw [BitVec.lt_def, h2]
    exact hd
  change ((((BitVec.ofNat 64 d) <<< 32) ||| ((BitVec.ofNat 64 e) &&& 0xFFFFFFFF#64)) >>> 32).toNat = d
  rw [hbv _ _ hlt, h2]

theorem u64_pack_lo (d e : Nat) (he : e < UInt32.size) :
    ((((UInt64.ofNat d) <<< 32) ||| ((UInt64.ofNat e) &&& 0xFFFFFFFF)) &&& 0xFFFFFFFF).toNat = e := by
  have hbv : ∀ (x y : BitVec 64), y < (1#64 <<< 32) →
      ((((x <<< 32) ||| (y &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64)) = y := by
    intro x y hy; bv_decide
  have he2 : e < 2 ^ 64 := by change e < 4294967296 at he; omega
  have h2 : (BitVec.ofNat 64 e).toNat = e := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt he2]
  have hlt : BitVec.ofNat 64 e < (1#64 <<< 32) := by
    rw [BitVec.lt_def, h2]
    exact he
  change ((((BitVec.ofNat 64 d) <<< 32) ||| ((BitVec.ofNat 64 e) &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64).toNat = e
  rw [hbv _ _ hlt, h2]

theorem u64_pack_self_mask (y : Nat) (hy : y < UInt32.size) :
    (((UInt64.ofNat y) <<< 32) ||| (UInt64.ofNat y)) =
      (((UInt64.ofNat y) <<< 32) ||| ((UInt64.ofNat y) &&& 0xFFFFFFFF)) := by
  have hbv : ∀ (v : BitVec 64), v < (1#64 <<< 32) → (v &&& 0xFFFFFFFF#64) = v := by
    intro v hv; bv_decide
  have hy2 : y < 2 ^ 64 := by change y < 4294967296 at hy; omega
  have h2 : (BitVec.ofNat 64 y).toNat = y := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy2]
  have hlt : BitVec.ofNat 64 y < (1#64 <<< 32) := by
    rw [BitVec.lt_def, h2]
    exact hy
  apply UInt64.eq_of_toBitVec_eq
  change ((BitVec.ofNat 64 y) <<< 32) ||| (BitVec.ofNat 64 y) =
    ((BitVec.ofNat 64 y) <<< 32) ||| ((BitVec.ofNat 64 y) &&& 0xFFFFFFFF#64)
  rw [hbv _ hlt]

theorem i32_zeroExtend64_no_overflow_flag (x : Int32) :
    ((UInt64.ofBitVec (x.toBitVec.zeroExtend 64)) &&& ((1 : UInt64) <<< 63)) = 0 := by
  bv_decide

theorem i32_zeroExtend64_truncate32 (x : Int32) :
    Int32.ofBitVec ((UInt64.ofBitVec (x.toBitVec.zeroExtend 64)).toBitVec.truncate 32) = x := by
  bv_decide

theorem prefixMask64_bv (rem k : BitVec 6) :
    let m := (1#64 <<< rem.zeroExtend 64) - 1#64
    (((m >>> k.zeroExtend 64) &&& 1#64) == 1#64) = decide (k < rem) := by
  bv_decide

theorem prefixMask64_getLsbD (rem k : Nat) (hr : rem < 64) (hk : k < 64) :
    (((1#64 <<< rem) - 1#64)).getLsbD k = decide (k < rem) := by
  let rbv : BitVec 6 := BitVec.ofNat 6 rem
  let kbv : BitVec 6 := BitVec.ofNat 6 k
  have hr_nat : rbv.toNat = rem := by simp [rbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr]
  have hk_nat : kbv.toNat = k := by simp [kbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]
  have hze_r : (rbv.zeroExtend 64).toNat = rem := by
    rw [BitVec.toNat_setWidth, hr_nat, Nat.mod_eq_of_lt (by omega)]
  have hsh : (1#64 <<< rbv.zeroExtend 64) = (1#64 <<< rem) := by
    rw [BitVec.shiftLeft_eq', hze_r]
  have hbv := prefixMask64_bv rbv kbv
  dsimp only at hbv
  rw [getLsbD_eq_shift_bit, hk_nat, hsh] at hbv
  rw [hbv]; simp [BitVec.lt_def, hk_nat, hr_nat]

theorem carry63_props (Ph Mh : BitVec 64) (hDisj : Ph &&& Mh = 0#64) :
    let nextP := (Ph >>> 63) &&& 1#64
    let nextN := (Mh >>> 63) &&& 1#64
    nextP &&& ~~~1#64 = 0#64 ∧
    nextN &&& ~~~1#64 = 0#64 ∧
    nextP &&& nextN = 0#64 ∧
    nextP.getLsbD 0 = Ph.getLsbD 63 ∧
    nextN.getLsbD 0 = Mh.getLsbD 63 := by
  bv_decide

end LeanAlign.Primitives
