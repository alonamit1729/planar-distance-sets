# Norms in number fields

Paper: *Norms in number fields*, by Alon Amit ([PDF](paper/norms-in-number-fields.pdf), not refereed), posted as
[Hexagon 2612.05376](https://hexagonmath.org/2612.05376) (version 1, 21 December 2026). It is split off from [Hexagon 2612.04304](https://hexagonmath.org/2612.04304) (*Arithmetic rigidity of
planar sets with few distinct distances*) and collects the results there that are about norms of a quadratic extension
`K/F`, stated in their natural generality. The AI Provenance section of the paper says who produced what.

## Results and where they are proved

Numbers are those of the compiled PDF. "amit-ar" is version 1 of [Hexagon 2612.04304](https://hexagonmath.org/2612.04304) (version 3, the rewritten paper, cites this one instead of containing these results); its sources, programs and Lean files are in
[`../arithmetic-rigidity`](../arithmetic-rigidity).

| result | paper | proof, checks |
|---|---|---|
| Theorem A: norm Kneser inequality at the finite places, two-set form with the geometric mean, any nonarchimedean local field | Theorem 3.4, Corollary 3.5 | proof in the paper; amit-ar Theorems 11.3, 25.3; note of ChatGPT-Astra in `../arithmetic-rigidity/sources/astra-local-norm-products.txt`; Lean: `PartIV.NKLevel.normKneserLevel` |
| Cases of equality (saturated subgroups, the dyadic example) | Theorem 3.6 | proof in the paper (Step 2 for general `F_v` is new here); amit-ar Theorem 17.4 |
| Two-set inequalities at the infinite places, sharp constants 4/π, 1, 6/π; geometric-mean form | Theorem 4.2, Proposition 4.7 | amit-ar 36.1, 36.6; Lean `PartIV.TwoSet.thm_twoset`, `prop_geomean`; searches in `../arithmetic-rigidity/code/R/phase16/` |
| Norm Kneser inequality with all places, constant `c_∞` | Theorem 4.8 | amit-ar 36.7; Lean `PartIV.NCC.normKneserInf` |
| Theorem B: relative norms in boxes by type, all signatures; all radii; CM fields with residue classes | Theorem 5.1, Corollaries 5.13, 5.14 | amit-ar 31.2, 4.1, 4.23; Lean `PartIV.Asm5` chain; checks `../arithmetic-rigidity/code/N/phase13/eq_check.gp` |
| Theorem C: norms of differences of boxes (CM: asymptotic; all fields: upper bound for diamonds and boxes) | Theorems 6.2, 6.5 | amit-ar 4.2; `../arithmetic-rigidity/code/R/phase14b/norm_cover.py` |
| Theorem D: the gap, `κ = 0.70449…` for Q(√−3), `0.97303…` for Q(i), `≥ 1.066` otherwise | Theorems 7.1, 7.2, 7.9 | amit-ar 4.3, 40.1, 5.6; constants certified by `../arithmetic-rigidity/hexagon/anc/constants.py`; cyclotomic values `../arithmetic-rigidity/code/C/p4/`, rechecked in `code/R/p5/`; table of `c_K` from `code/C/cK_*.gp`; non-CM tests `code/R/phase17/`, `code/R/phase19/`; Lean `PartIII.gapOther` |

The classical theorems used are listed in Section 2.4 of the paper; which of them were compared with a printed source is
recorded in [`../arithmetic-rigidity/lean/LITERATURE-CHECK.md`](../arithmetic-rigidity/lean/LITERATURE-CHECK.md).

## Building

```
cd paper && latexmk -pdf norms-in-number-fields.tex
```

The main file inputs `preamble.tex`, the section files `s1-intro.tex` to `s10-provenance.tex` and `bib.tex`.

## Hexagon package

`hexagon/norms-in-number-fields-hexagon.zip` holds the flattened source `hexagon/norms-in-number-fields.tex` (generated
from `paper/`; edit `paper/` and flatten again) and `anc/constants.py`. It compiles with pdflatex in three passes
(46 pages). `hexagon/hexagon-metadata.txt` has the fields of the Hexagon submission form, in order. This package was posted as
version 1 of [Hexagon 2612.05376](https://hexagonmath.org/2612.05376) on 21 December 2026 (from commit 58383e7).
`hexagon/norms-in-number-fields-v2-hexagon.zip` is version 2 (23 December 2026): it cites the lattice-circles paper as
[Hexagon 2612.05389](https://hexagonmath.org/2612.05389) instead of "forthcoming", and corrects the description of
`G` in the introduction; the metadata file starts with its author comments.
