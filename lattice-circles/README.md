# Lattice points on almost all circles against additive characters

Paper: [`paper/lattice-circles.tex`](paper/lattice-circles.tex), [PDF](paper/lattice-circles.pdf). Author Alon Amit;
not refereed (see its AI Provenance section). Posted as [Hexagon 2612.05389](https://hexagonmath.org/2612.05389): version 1 on
21 December 2026, version 2 (source checks of the earlier angular results, PRs 50-51) on 24 December 2026, version 3 (below) on
2 January 2027.

Version 3 (posted 2 January 2027) corrects one quotation. Versions 1 and 2 quoted the fundamental lemma of the
sieve from Iwaniec–Kowalski (Lemma 6.3) for every sifting limit up to the level of the sieve, a form that is false when
the sifting limit is close to the level. Section
2.8 now quotes it in the range where it holds, from the note in
[`../arithmetic-rigidity/sieve-lemma/`](../arithmetic-rigidity/sieve-lemma), which writes out the proof, gives a
counterexample near the level, and checks both in Lean (Koukoulopoulos, *The Distribution of Prime Numbers*, Theorem
19.1, is a published form with a correct range). Lemma 2.4 is now stated for γ ≤ 1/560 instead of γ ≤ 1/20. No
theorem changes.

Since version 3 the source on `main` has three small changes for the next version, suggested by GPT-6.3 Astra when it
refereed the sieve note ([`../requests-for-astra/2027-01-02-reply/`](../requests-for-astra/2027-01-02-reply)); no
statement or number of the paper changes. Remark 2.6 takes γ = c/log(2/ε), which stays bounded as ε tends to 1 (the
order 1/log(1/ε) did not). The remark after the proof of Lemma 2.4, Section 9 and the caption of Table 2 say that the
table's parameters have z > Y^(1/10), outside the range of the lemma, so that the table checks only the main term.
Section 2.8 also cites Proposition 4 of the note and the remark after it: the printed lemma fails even for a fixed
density, among them the density used here. Lemma 2.4 keeps γ ≤ 1/560; the argument of Section 4 of the note that
would keep γ ≤ 1/20 is not added. When the next version is prepared, its provenance section should credit Astra for
these changes.

Its results first appeared in the first version of *Arithmetic rigidity of planar sets with few distinct distances*
(version 1 of [Hexagon 2612.04304](https://hexagonmath.org/2612.04304), sources in [`../arithmetic-rigidity/hexagon/`](../arithmetic-rigidity/hexagon)),
as Theorem E of Part II and its versions in Parts III and IV. Here they are self-contained and stated without
reference to distances; the rewritten paper, version 3 of 2612.04304 ([`../arithmetic-rigidity/v3/`](../arithmetic-rigidity/v3)), cites this paper. It does not depend on the companion paper on norms in number fields.

## Results and where they are checked

| paper | statement | source in 2612.04304v1 | checks |
|---|---|---|---|
| Thm 1.1 | fibre sums over almost all circles, Z[i], off the major arcs | Part II, Thm E | `arithmetic-rigidity/code/D/p6/fibre_sums.py`, `window_check.py`; `R/p7/` |
| Lemma 2.4 | exponential sums over sifted Gaussian integers (γ ≤ 1/560 since version 3) | Part II, Lemma R | `arithmetic-rigidity/code/D/p6/rough_sums.py`; `R/phase9/checks.py` |
| Section 3 | the same for Z[omega] | Part II, Eisenstein section | `arithmetic-rigidity/code/D/p7/cm_fibres.py`; `R/phase9/eisenstein_checks.py` |
| Thm 1.2 = Thm 7.2 | any number field stable under complex conjugation, truncated fibre sums | Part IV, Thm E | Lean: `arithmetic-rigidity/lean`, `PartIV.Asm4.theoremE` (from classical results stated as hypotheses) |
| Cor 7.4 | CM fields | Part III, Thm E | follows from Thm 7.2 |
| Sec 2.8 | the fundamental lemma of the sieve, in the form quoted (since version 3) | none | Lean: `PartII.LemmaRProof.fundamentalLemma_proof` in [`SieveFundamentalLemma.lean`](../arithmetic-rigidity/lean/ArithmeticRigidity/PartII/SieveFundamentalLemma.lean), no hypotheses; note [`../arithmetic-rigidity/sieve-lemma/`](../arithmetic-rigidity/sieve-lemma) |

Numbers quoted in Section 9 of the paper are printed in the log files next to the scripts above.

## Build

`cd paper && latexmk -pdf lattice-circles.tex` (run twice if references changed).

## Hexagon

Package for version 3 (posted 2 January 2027 from this ZIP; the posted source is identical to it):
[`hexagon/lattice-circles-hexagon.zip`](hexagon/lattice-circles-hexagon.zip)
(the paper's `.tex`, one file; pdfLaTeX, 35 pages) and [`hexagon/hexagon-metadata.txt`](hexagon/hexagon-metadata.txt)
(form fields; the block at the top says what to change for version 3). The ZIPs of versions 1 and 2 are in the history
of this folder. The paper's code links point to `main`.
