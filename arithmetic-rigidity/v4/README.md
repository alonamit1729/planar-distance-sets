# Arithmetic rigidity, version 4 (draft, not posted)

This folder holds version 4 of *Arithmetic rigidity of planar sets with few distinct distances*
([Hexagon 2612.04304](https://hexagonmath.org/2612.04304)). Version 3, as posted on 21 December 2026, stays
unchanged in [`../v3/`](../v3). Version 4 is a draft written on 2 January 2027. It has not been posted, and it will
not be posted before Alon has read it and it has been sent to Price and to Goel, as promised to both.

## What changed from version 3

- Theorem C (Theorem 1.3) is now the structure theorem of Price and Goel (Goel, Theorems 4.10 and 6.1 of
  [Hexagon 2612.04101v2](https://hexagonmath.org/2612.04101v2)). Section 3.2 states it and describes its proof.
  It is proved in Lean from Price's library extended to every constant
  ([`../price-library/every-ratio/`](../price-library/every-ratio)), apart from one step between two versions of
  Lean that was checked by comparing printouts.
- Theorem D (Theorem 1.4) and Corollary E (Corollary 1.5) no longer have a hypothesis. Theorem C of version 3
  (rigidity below 0.9 times the square-lattice constant, on three assertions read from Price's proofs) is contained
  in Theorem D and was dropped, together with Hypotheses P and BC and everything that depended on them.
- Corollary 1.6 (proved as Corollary 6.4) is new: for every real number c only finitely many fields have a
  constant below c. It was open problem 5 of version 3.
- Section 8 is new. It says what the formal proofs establish, what they assume and who wrote them (Table 1), and it
  corrects three statements that Section 8 of version 3 made about the formal proofs.
- Appendix A is new. It lists the 31 classical theorems that the formal proofs assume, with their sources.
- Section 9 is the provenance section of version 3 (its Section 8), updated.

## Before posting

1. The repair of the sieve lemma (Iwaniec–Kowalski, Lemma 6.3, false near the level of the sieve) must be merged.
   Then the statement of item 2 of Appendix A, the sources of the appendix and the number of classical theorems
   (the macro `\nclassical` in `paper/preamble.tex`: 31 now, 30 if the lemma is proved in Lean) are updated from
   [`../lean/LITERATURE-CHECK.md`](../lean/LITERATURE-CHECK.md). A comment at the top of `paper/sa-classical.tex`
   says the same.
2. [`../lean/GoelAudit.lean`](../lean/GoelAudit.lean) must state all of Theorem D and Corollary E, as Section 8
   says it does. On 2 January 2027 it states their first statements only.
3. Paper 2 ([`../../lattice-circles/`](../../lattice-circles)) quotes the sieve lemma in the same false form and gets a
   corrected version; the bibliography item `circles` in `paper/extra-bib.tex` then points to that version.
4. Every URL in the text is checked, and the Hexagon package is built with `tools/flatten.py`.

## Build

`paper/build.sh` works as in version 3: it regenerates `paper/bib-auto.tex` (from `../hexagon/*-bib.tex` and
`paper/extra-bib.tex`, keeping the cited keys) and compiles `paper/arithmetic-rigidity.tex` (50 pages). Edit the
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
