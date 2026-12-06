import LeanAlign

open LeanAlign.Kernel
open LeanAlign.Spec
open LeanAlign.ExecDP
open LeanAlign.FFI

private def assertEq {α : Type} [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw <| IO.userError s!"Assertion failed [{label}]: actual={repr actual}, expected={repr expected}"

private def assertTrue (label : String) (cond : Bool) : IO Unit := do
  if !cond then
    throw <| IO.userError s!"Assertion failed [{label}]: expected true"

def main : IO Unit := do
  assertEq "version" (coreVersion ()) "0.5.0-m4"

  -- M1/M3 Myers Levenshtein & Hamming regression checks
  assertEq "levenshtein(kitten, sitting)"
    (coreLevenshteinDistance "kitten".toUTF8 "sitting".toUTF8) 3

  assertEq "levenshtein(ACGT, AGT)"
    (coreLevenshteinDistance "ACGT".toUTF8 "AGT".toUTF8) 1

  let r1 := coreAlign "ACGT".toUTF8 "AGT".toUTF8 0 2 0
  assertEq "align(ACGT, AGT) status" r1.status statusOk
  assertEq "align(ACGT, AGT) dist" r1.distance 1
  assertEq "align(ACGT, AGT) cigar" r1.cigar "1=1I2="

  let r2 := coreAlign "AGT".toUTF8 "ACGT".toUTF8 0 2 0
  assertEq "align(AGT, ACGT) dist" r2.distance 1
  assertEq "align(AGT, ACGT) cigar" r2.cigar "1=1D2="

  let r3 := coreAlign "ACGT".toUTF8 "ATGT".toUTF8 0 2 0
  assertEq "align(ACGT, ATGT) cigar ext" r3.cigar "1=1X2="

  let r3m := coreAlign "ACGT".toUTF8 "ATGT".toUTF8 0 2 1
  assertEq "align(ACGT, ATGT) cigar classic" r3m.cigar "4M"

  -- M3 Edlib Semi-Global SHW (Prefix) & HW (Infix) modes + multi-block (>64bp, >128bp)
  let rShw := coreAlign "ACGT".toUTF8 "ACGTGGGG".toUTF8 1 2 0
  assertEq "SHW(ACGT, ACGTGGGG) status" rShw.status statusOk
  assertEq "SHW(ACGT, ACGTGGGG) dist" rShw.distance 0
  assertEq "SHW(ACGT, ACGTGGGG) tStart" rShw.targetStart 0
  assertEq "SHW(ACGT, ACGTGGGG) tEnd" rShw.targetEnd 4
  assertEq "SHW(ACGT, ACGTGGGG) cigar" rShw.cigar "4="

  let rHw := coreAlign "ACGT".toUTF8 "TTTTACGTGGGG".toUTF8 2 2 0
  assertEq "HW(ACGT, TTTTACGTGGGG) status" rHw.status statusOk
  assertEq "HW(ACGT, TTTTACGTGGGG) dist" rHw.distance 0
  assertEq "HW(ACGT, TTTTACGTGGGG) tStart" rHw.targetStart 4
  assertEq "HW(ACGT, TTTTACGTGGGG) tEnd" rHw.targetEnd 8
  assertEq "HW(ACGT, TTTTACGTGGGG) cigar" rHw.cigar "4="

  -- Multi-block 130bp boundary check (> 2 * 64)
  let q130 := (String.ofList (List.replicate 65 'A' ++ List.replicate 65 'C')).toUTF8
  let t131 := (String.ofList (List.replicate 64 'A' ++ ['G'] ++ List.replicate 65 'C' ++ ['T'])).toUTF8
  let rMulti := coreAlign q130 t131 0 2 0
  assertEq "Myers 130bp multi-block dist" rMulti.distance 2

  assertEq "hamming(ACGTACGT, ACGTTCGA)"
    (coreHammingDistance "ACGTACGT".toUTF8 "ACGTTCGA".toUTF8) 2

  assertEq "cigarToClassic"
    (coreCigarToClassic "3=2X1I4=2D5X2S".toUTF8) (some "5M1I4M2D5M2S")

  -- M2/M3 Gotoh Affine Global (NW) & Narrow-Lane SIMD Local (SW)
  let emptyMat := ByteArray.empty
  let nwIdent := coreGotohAlign "ACGT".toUTF8 "ACGT".toUTF8 0 2 0 1 1 2 4 4 2 emptyMat
  assertEq "gotoh NW identical status" nwIdent.status statusOk
  assertEq "gotoh NW identical score" nwIdent.score 8
  assertEq "gotoh NW identical cigar" nwIdent.cigar "4="

  let nwIdentFast := coreGotohAlign "ACGT".toUTF8 "ACGT".toUTF8 0 0 0 1 1 2 4 4 2 emptyMat
  assertEq "gotoh NW SIMD score" nwIdentFast.score 8

  let nwEmptyR := coreGotohAlign "AAAA".toUTF8 "".toUTF8 0 2 0 1 1 2 4 4 2 emptyMat
  assertEq "gotoh NW(AAAA, '') score" nwEmptyR.score (-12)
  assertEq "gotoh NW(AAAA, '') cigar" nwEmptyR.cigar "4I"

  let nwEmptyL := coreGotohAlign "".toUTF8 "GGG".toUTF8 0 2 0 1 1 2 4 4 2 emptyMat
  assertEq "gotoh NW('', GGG) score" nwEmptyL.score (-10)
  assertEq "gotoh NW('', GGG) cigar" nwEmptyL.cigar "3D"

  let nwGap := coreGotohAlign "ACGTGGGGACGT".toUTF8 "ACGTACGT".toUTF8 0 2 0 1 1 2 4 4 2 emptyMat
  assertEq "gotoh NW 4bp indel score" nwGap.score 4
  assertEq "gotoh NW 4bp indel cigar" nwGap.cigar "4=4I4="

  let swSub := coreGotohAlign "TTTTACGTACGTAAAA".toUTF8 "GGGGACGTACGTCCCC".toUTF8 3 2 0 1 1 2 5 4 2 emptyMat
  assertEq "gotoh SW island status" swSub.status statusOk
  assertEq "gotoh SW island score" swSub.score 16
  assertEq "gotoh SW island qStart" swSub.queryStart 4
  assertEq "gotoh SW island qEnd" swSub.queryEnd 12
  assertEq "gotoh SW island tStart" swSub.targetStart 4
  assertEq "gotoh SW island tEnd" swSub.targetEnd 12
  assertEq "gotoh SW island cigar" swSub.cigar "4S8=4S"

  let swSubFast := coreGotohAlign "TTTTACGTACGTAAAA".toUTF8 "GGGGACGTACGTCCCC".toUTF8 3 0 0 1 1 2 5 4 2 emptyMat
  assertEq "gotoh SW Narrow-SIMD score" swSubFast.score 16

  let protNW := coreGotohAlign "HEAGAWGHEE".toUTF8 "PAWHEAE".toUTF8 0 2 0 2 1 0 0 10 1 emptyMat
  assertEq "gotoh BLOSUM62 NW status" protNW.status statusOk
  assertTrue "gotoh BLOSUM62 NW cigar non-empty" (protNW.cigar.length > 0)

  let protSW := coreGotohAlign "HEAGAWGHEE".toUTF8 "PAWHEAE".toUTF8 3 2 0 2 1 0 0 10 1 emptyMat
  assertEq "gotoh BLOSUM62 SW status" protSW.status statusOk
  assertTrue "gotoh BLOSUM62 SW positive score" (protSW.score > 0)

  let protSWFast := coreGotohAlign "HEAGAWGHEE".toUTF8 "PAWHEAE".toUTF8 3 0 0 2 1 0 0 10 1 emptyMat
  assertEq "gotoh BLOSUM62 SW SIMD == PATH score" protSWFast.score protSW.score

  -- Gate 2 smoke check on all 12 primitives vs pureSpec
  for modeVal in [0, 1, 2, 3, 4, 5, 6, 7, 8] do
    let eqMask := coreSimdEquivCheck
      "TTTTACGTACGTAAAA".toUTF8 "GGGGACGTACGTCCCC".toUTF8
      (encodeSimpleSubSpec 2 (-5)) 0 0 16 4 2 modeVal.toUInt8
    assertEq s!"coreSimdEquivCheck mode={modeVal}" eqMask 0

  let eqMaskM4 := coreSimdEquivCheckM4 q130 0 130 t131 0 131 4 6 4 3 4096 0 0
  assertEq "coreSimdEquivCheckM4 130bp" eqMaskM4 0

  -- M4 Ukkonen k-threshold & Hirschberg linear-space alignment checks
  let rkPass := coreAlignEx q130 t131 0 2 0 2 0
  assertEq "coreAlignEx k=2 pass status" rkPass.status statusOk
  assertEq "coreAlignEx k=2 pass dist" rkPass.distance 2

  let rkFail := coreAlignEx q130 t131 0 2 0 1 0
  assertEq "coreAlignEx k=1 exceeded status" rkFail.status statusThresholdExceeded

  let rHirsch := coreAlignEx q130 t131 0 2 0 (-1) 1
  assertEq "coreAlignEx Hirschberg status" rHirsch.status statusOk
  assertEq "coreAlignEx Hirschberg dist" rHirsch.distance 2

  -- M4 Exact Gap-Affine WFA & BiWFA vs Gotoh checks
  let wfaGap := coreGotohAlignEx "ACGTGGGGACGT".toUTF8 "ACGTACGT".toUTF8 0 2 0 1 1 2 4 4 2 emptyMat 3
  assertEq "BiWFA NW 4bp indel status" wfaGap.status statusOk
  assertEq "BiWFA NW 4bp indel score == Gotoh" wfaGap.score nwGap.score
  assertEq "BiWFA NW 4bp indel cigar" wfaGap.cigar "4=4I4="

  let wfa130 := coreGotohAlignEx q130 t131 0 2 0 1 1 2 4 4 2 emptyMat 3
  let got130 := coreGotohAlignEx q130 t131 0 2 0 1 1 2 4 4 2 emptyMat 2
  assertEq "BiWFA 130bp status" wfa130.status statusOk
  assertEq "BiWFA 130bp score == Gotoh" wfa130.score got130.score

  let wfaScoreOnly := coreGotohAlignEx q130 t131 0 0 0 1 1 2 4 4 2 emptyMat 3
  assertEq "WFA 130bp score == BiWFA PATH score" wfaScoreOnly.score wfa130.score

  IO.println "All LeanAlign M4 4-layer Myers/Ukkonen/Hirschberg, WFA/BiWFA & Gotoh SIMD tests passed."
