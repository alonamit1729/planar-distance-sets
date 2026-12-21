# Arithmetic rigidity, version 3 (Paper 3 of the split)

On 21 December 2026 the paper *Arithmetic rigidity of planar sets with few distinct distances*
(Hexagon 2612.04304, sources in `../hexagon/`, left unchanged) was divided into three papers:

| Paper | Folder | Contents |
|---|---|---|
| 1. Norms in number fields | `norms-in-number-fields/` | counts of relative norms, norm Kneser inequality, the constants and the gap |
| 2. Lattice points on almost all circles against additive characters | `lattice-circles/` | the minor arc estimate (Theorem E) |
| 3. This folder | `arithmetic-rigidity/v3/` | dense subsets of boxes (one proof for all fields), rigidity theorems C, D, Corollary E |

## Build

`paper/build.sh` regenerates `paper/bib-auto.tex` (from `../hexagon/*-bib.tex` and `paper/extra-bib.tex`,
keeping the cited keys), compiles Papers 1 and 2 (their `.aux` files give the theorem numbers cited here,
through `xr-hyper`), then compiles `paper/arithmetic-rigidity.tex`. Edit the section files `paper/s*.tex`.

## Map from version 2

| v2 (`../hexagon/`) | v3 |
|---|---|
| Part I, Sections 1-3 | `s1-intro`, `s2-fields`, `s3-boxes` |
| Part I, model sets, constants, gap, equidistribution | Paper 1; `s4-constants` quotes what is used |
| Part II (Z[i], Z[omega]) and Part III (CM fields) | dropped: the general proof covers them; the minor arc estimate is in Paper 2 |
| Part IV, dense-subset theorem (Prop. N, Prop. F, limit theorem, diamonds) | `s5a`-`s5d` |
| Part I, rigidity proofs, earlier work, provenance | `s6-rigidity`, `s7-earlier`, `s8-provenance` |

`anc/constants.py` certifies the enclosures of c_tri and c_sq (copied from `../hexagon/anc/`).
