# Lattice points on almost all circles against additive characters

Paper: [`paper/lattice-circles.tex`](paper/lattice-circles.tex), [PDF](paper/lattice-circles.pdf). Author Alon Amit;
not refereed (see its AI Provenance section). Posted as [Hexagon 2612.05389](https://hexagonmath.org/2612.05389) (version 1, 21 December 2026). Version 2 (source checks of the earlier angular results, PRs 50-51) submitted 24 December 2026 from the current [`hexagon/`](hexagon) ZIP.

Its results first appeared in the first version of *Arithmetic rigidity of planar sets with few distinct distances*
(version 1 of [Hexagon 2612.04304](https://hexagonmath.org/2612.04304), sources in [`../arithmetic-rigidity/hexagon/`](../arithmetic-rigidity/hexagon)),
as Theorem E of Part II and its versions in Parts III and IV. Here they are self-contained and stated without
reference to distances; the rewritten paper, version 3 of 2612.04304 ([`../arithmetic-rigidity/v3/`](../arithmetic-rigidity/v3)), cites this paper. It does not depend on the companion paper on norms in number fields.

## Results and where they are checked

| paper | statement | source in 2612.04304v1 | checks |
|---|---|---|---|
| Thm 1.1 | fibre sums over almost all circles, Z[i], off the major arcs | Part II, Thm E | `arithmetic-rigidity/code/D/p6/fibre_sums.py`, `window_check.py`; `R/p7/` |
| Lemma 2.4 | exponential sums over sifted Gaussian integers | Part II, Lemma R | `arithmetic-rigidity/code/D/p6/rough_sums.py`; `R/phase9/checks.py` |
| Section 3 | the same for Z[omega] | Part II, Eisenstein section | `arithmetic-rigidity/code/D/p7/cm_fibres.py`; `R/phase9/eisenstein_checks.py` |
| Thm 1.2 = Thm 7.2 | any number field stable under complex conjugation, truncated fibre sums | Part IV, Thm E | Lean: `arithmetic-rigidity/lean`, `PartIV.Asm4.theoremE` (from classical results stated as hypotheses) |
| Cor 7.4 | CM fields | Part III, Thm E | follows from Thm 7.2 |

Numbers quoted in Section 9 of the paper are printed in the log files next to the scripts above.

## Build

`cd paper && latexmk -pdf lattice-circles.tex` (run twice if references changed).

## Hexagon

Package for the first Hexagon version (posted 21 December 2026 as [Hexagon 2612.05389](https://hexagonmath.org/2612.05389), built from this ZIP as of commit 47e4ee9, before the source-check edits of the later commits): [`hexagon/lattice-circles-hexagon.zip`](hexagon/lattice-circles-hexagon.zip) (the
flattened `.tex`) and [`hexagon/hexagon-metadata.txt`](hexagon/hexagon-metadata.txt) (form fields). The paper's code links
point to `main`.
