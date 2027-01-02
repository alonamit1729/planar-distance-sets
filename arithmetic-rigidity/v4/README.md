# Arithmetic rigidity, version 4 (draft, not posted; Hexagon package ready)

This folder holds version 4 of *Arithmetic rigidity of planar sets with few distinct distances*
([Hexagon 2612.04304](https://hexagonmath.org/2612.04304)). Version 3, as posted on 21 December 2026, stays
unchanged in [`../v3/`](../v3). Version 4 is a draft written on 2 January 2027. It has not been posted, and it will
not be posted before Alon has read it and it has been sent to Price and to Goel, as promised to both.

## What changed from version 3

- Theorem C (Theorem 1.3) is now the structure theorem of Price and Goel (Goel, Theorems 4.10 and 6.1 of
  [Hexagon 2612.04101v2](https://hexagonmath.org/2612.04101v2)). Section 3.2 states it and describes its proof.
  It is proved in Lean, in one build with Goel's development and our project, from Price's library extended to
  every constant and ported to Lean 4.37.1 ([`../price-library/every-ratio-4.37.1/`](../price-library/every-ratio-4.37.1),
  [`../lean/PriceLibrary/`](../lean/PriceLibrary)).
- Theorem D (Theorem 1.4) and Corollary E (Corollary 1.5) no longer have a hypothesis. Theorem C of version 3
  (rigidity below 0.9 times the square-lattice constant, on three assertions read from Price's proofs) is contained
  in Theorem D and was dropped, together with Hypotheses P and BC and everything that depended on them.
- Corollary 1.6 (proved as Corollary 6.4) is new: for every real number c only finitely many fields have a
  constant below c. It was open problem 5 of version 3.
- Section 8 is new. It says what the formal proofs establish, what they assume and who wrote them (Table 1), and it
  corrects three statements that Section 8 of version 3 made about the formal proofs.
- Appendix A is new. It lists the 28 classical theorems that the formal proofs assume, with their sources. The
  sieve lemma, which the formal proofs of version 3 assumed in a false form, is proved in Lean and no longer
  assumed (see the last paragraph of Section 8).
- Section 9 is the provenance section of version 3 (its Section 8), updated.

## Before posting

1. The repair of the sieve lemma was merged on 2 January 2027 (PR 236), and the text, Appendix A and its sources now
   follow [`../lean/LITERATURE-CHECK.md`](../lean/LITERATURE-CHECK.md). The checks that depend on the list of
   classical statements were rerun on the repaired list the same day (PR 238): `../lean/PriceLibraryAudit.log` is
   unchanged. Later that day two statements that follow from the others were dropped from the list (PR 251: Prachar's
   theorem for the Eisenstein integers, from Delange's theorem, and the separation of points by characters, from their
   density), so it has 28 statements, and the kernel check in [`../lean/PriceLibrary/kernels/`](../lean/PriceLibrary/kernels)
   now covers 142,884 declarations, the number that Section 8 gives. Nothing is left to do here.
2. Paper 2 ([`../../lattice-circles/`](../../lattice-circles)) quoted the sieve lemma in the same false form. Its
   corrected version 3 was published on 2 January 2027 as
   [Hexagon 2612.05389v3](https://hexagonmath.org/2612.05389v3), and the bibliography item `circles` in
   `paper/extra-bib.tex` now points to it. Its 92 labels have the same numbers as in version 1, so the frozen
   numbers in `paper/companions/lattice-circles-v1.aux` stay valid. Nothing is left to do here.
3. The Hexagon package is built (see below), and every URL in it was checked on 2 January 2027: all resolve,
   except that these sessions cannot open the public repositories of Price and Goel. Hexagon's References tab
   shows a bibliography entry as written: a `\gfile` link there appears as its path twice, and a `\ref` as its
   bare label (as on the page of Paper 2). So the entries of `paper/extra-bib.tex` that linked files of this
   repository or cited another entry now use plain text and a plain `\url`, in the PDF as well. Hexagon's form
   accepts Formalization links only to Mathlib, Palomar, Prove2.me or Tau Ceti, so the metadata says to leave
   that field empty, and the author comments link the Lean project [`../lean/`](../lean) and Price's library
   extended to every constant on Lean 4.37.1
   [`../price-library/every-ratio-4.37.1/`](../price-library/every-ratio-4.37.1). What is left is to wait for
   the comments of Price and Goel, who received the draft at commit `28ed5ff`, and to rebuild the package if
   the text changes.

## Hexagon package

[`hexagon/`](hexagon) holds the upload for version 4: `arithmetic-rigidity-v4-hexagon.zip` (the flattened
source `arithmetic-rigidity.tex` with `anc/constants.py` and `anc/discs.py`) and `hexagon-metadata.txt` (the
fields of Hexagon's form in its order, with what changes from version 3). After any change to the text, run
`sh paper/build.sh` and then `sh tools/package.sh`, which runs `tools/flatten.py`, zips the result with the
two programs and compiles the ZIP from scratch with three pdfLaTeX passes (51 pages and no warnings on
2 January 2027). Then update the page count, the abstract and the author comments in `hexagon-metadata.txt`
if they changed. `tools/flatten.py` inlines the section files and the bibliography, replaces the references to
the companion papers by their frozen numbers, drops "draft of" from the date, and writes `\Z`, `--` and
quotation marks in the bibliography as the References tab can show them. It stops if a bibliography entry
contains `\cite`, `\ref`, `\gfile`, `\gdir`, `\href` or `\texttt`.

## Build

`paper/build.sh` works as in version 3: it regenerates `paper/bib-auto.tex` (from `../hexagon/*-bib.tex` and
`paper/extra-bib.tex`, keeping the cited keys) and compiles `paper/arithmetic-rigidity.tex` (51 pages). Edit the
section files `paper/s*.tex` and `paper/sa-classical.tex`. The theorem numbers of the two companion papers are read
from `paper/companions/*.aux`, frozen at their first posted versions. On 2 January 2027 every number that this paper
uses was compared with a build of the posted versions 2 of both companions, and all agree.

## Map from version 3

| Version 3 | Version 4 |
|---|---|
| Theorem 1.3 (Theorem C: rigidity on Price's assertions) | removed; contained in Theorem 1.4. Theorem 1.3 is now the structure theorem |
| Theorem 1.4, Corollary 1.5 (on Goel's structure theorem) | Theorem 1.4, Corollary 1.5, without hypothesis |
| none | Corollary 1.6 (finitely many fields below every level) |
| Section 3.2, Hypotheses 3.6 (P) and 3.7 (BC), Remark 3.8, Lemma 3.9, Theorem 3.10, Remark 3.11 | removed |
| Section 3.5, Hypothesis 3.12 (Goel's theorem) | Section 3.2, Theorem 3.6 |
| Lemma 3.13 | Lemma 3.7 |
| Corollary 4.5 | removed |
| Section 6.1, items 6.1 to 6.6 (results on Price's assertions) | removed |
| Sections 6.2, 6.3, 6.4 | Sections 6.1, 6.2, 6.3 |
| Theorems 6.7, 6.8, Corollary 6.9 | Theorems 6.1, 6.2, Corollary 6.3 |
| none | Corollary 6.4 |
| Remark 6.10, Proposition 6.11, Corollary 6.12, Lemma 6.13, Corollary 6.14, Remark 6.15 | 6.5, 6.6, 6.7, 6.8, 6.9, 6.10 |
| Section 8 (AI provenance) | Section 9; Section 8 is the new section on the proofs in Lean |
| none | Appendix A (the classical theorems) |

Other documents that cite version 3 by number (the note on the graph of shortest distances cites Hypothesis 3.12
and Proposition 6.11(b)) keep citing version 3 until they are next revised.

`anc/constants.py` certifies the enclosures of the two constants (copied from `../v3/anc/`).
`anc/discs.py` (new in version 4; no proof uses it) counts the points and distances of discs of the triangular and the square
lattice for the remark after Corollary E: run `python3 anc/discs.py` (about two seconds).
