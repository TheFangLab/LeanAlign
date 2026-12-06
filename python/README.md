# leanalign (Python Bindings)

Zero-copy, GIL-free Python bindings to **LeanAlign** — a formally verified, SIMD-accelerated pairwise sequence alignment and edit distance library written in Lean 4 (`zero sorry`).

```python
from leanalign import AffineScoring, BLOSUM62, align, align_batch

# Unit-cost Levenshtein edit distance + verified Extended CIGAR
r1 = align("ACGTACGT", "ACGTTCGT", mode="NW", task="path")
print(r1.distance, r1.cigar)  # 1 '4=1X3='

# Exact Gap-Affine WFA / Linear-Space BiWFA
sc = AffineScoring(match_score=2, mismatch_penalty=4, gap_open=4, gap_extend=2)
r2 = align("ACGTACGTACGT", "ACGTAGTACGT", mode="NW", task="path", scoring=sc)
print(r2.score, r2.cigar)  # 14 '4=1D7='

# Local Smith-Waterman with BLOSUM62
r3 = align("ARNDCQEG", "XXRNDCYY", mode="SW", task="path", matrix=BLOSUM62)
print(r3.score, r3.cigar)  # 26 '1S4=3S'
```
