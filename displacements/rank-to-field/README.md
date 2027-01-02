# Few distances in a progression of bounded rank: a text for independent review

`rank-to-field.pdf` (46 pages) puts three notes by GPT-6.3 Astra (an AI model developed by OpenAI, 28 and 29 December
2026) into one document that can be refereed without anything else from this repository. It was assembled by
Claude for Alon on 29 December 2026. It contains no verdict on the proofs: the point is a fresh review.

| result | where | what it says |
|---|---|---|
| Theorem A | Part A, Sections A.1 to A.12 | m points of X in a progression of rank r and volume V, d distances: m ≤ C_r √(Vd), or X lies in a field F(√−Δ) |
| Theorem B | Part B, Sections B.1 to B.21 | independent steps, volume O(n), d ≤ Cn/√log n: X lies in a number field from a finite list, and all but εn points are integers with bounded embeddings |
| Theorem C | Part C, Sections C.1 to C.22 | the same without independence: a positive fraction lies in a progression with independent steps |

## Files

- `rank-to-field.tex`: the introduction (statements, how the parts depend on each other, what is taken from
  the literature, how the text was assembled, what a review should answer) and the frame; it inputs
  `body-A.tex`, `body-B.tex`, `body-C.tex` and `checks.tex`.
- `sources/`: the three notes exactly as received (`Arbitrary-rank.tex`, `Independent-generators.tex`,
  `Long-relations-expanded.tex`).
- `assemble.py`: makes the four input files from `sources/`. It renumbers sections and equations with the
  prefix of their part, turns citations between the notes into references inside the document, and leaves
  out the passages listed in Section 0.4 of the paper. It changes nothing else.

## Rebuild

```
python3 assemble.py
latexmk -pdf rank-to-field.tex
```

## For the reviewer

Section 0.5 of the paper says what is asked. The author's own lists of points to check are the last section.
Earlier readings of these notes by Claude are in [`../two-factorizations/README.md`](../two-factorizations/README.md);
a reviewer who wants an unprejudiced reading should not open that file first.
