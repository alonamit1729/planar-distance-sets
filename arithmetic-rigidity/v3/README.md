# Arithmetic rigidity, version 3 (Paper 3 of the split)

On 21 December 2026 the paper *Arithmetic rigidity of planar sets with few distinct distances*
([Hexagon 2612.04304](https://hexagonmath.org/2612.04304), versions 1 and 2, sources in `../hexagon/`, left unchanged) was divided into three papers,
all three now on Hexagon:

| Paper | Folder | Contents |
|---|---|---|
| 1. Norms in number fields ([Hexagon 2612.05376](https://hexagonmath.org/2612.05376)) | `norms-in-number-fields/` | counts of relative norms, norm Kneser inequality, the constants and the gap |
| 2. Lattice points on almost all circles against additive characters ([Hexagon 2612.05389](https://hexagonmath.org/2612.05389)) | `lattice-circles/` | the minor arc estimate (Theorem E) |
| 3. Arithmetic rigidity of planar sets with few distinct distances ([Hexagon 2612.04304](https://hexagonmath.org/2612.04304), version 3): this folder | `arithmetic-rigidity/v3/` | dense subsets of boxes (one proof for all fields), rigidity theorems C, D, Corollary E |

## Build

`paper/build.sh` regenerates `paper/bib-auto.tex` (from `../hexagon/*-bib.tex` and `paper/extra-bib.tex`,
keeping the cited keys) and compiles `paper/arithmetic-rigidity.tex`. Edit the section files `paper/s*.tex`.
Both companion papers are posted (Hexagon 2612.05376v1 and 2612.05389v1), so their theorem numbers are
frozen: `paper/companions/*.aux` hold the labels of the posted versions (built from the uploaded ZIPs; Paper 2
from `lattice-circles/hexagon/lattice-circles-hexagon.zip` at commit 47e4ee9), read through `xr-hyper`.
When a companion paper gets a new version that changes its numbering, replace its `.aux` and the bibliography item.

## Hexagon

`tools/flatten.py` writes `hexagon/arithmetic-rigidity.tex`: one file, the cross-paper references replaced by
numbers. `hexagon/arithmetic-rigidity-v3-hexagon.zip` (that file + `anc/constants.py`) and
`hexagon/hexagon-metadata.txt` are the package for version 3 of 2612.04304 (51 pages), uploaded as of commit da80d6f and posted on
21 December 2026.

## Map from version 2

| v2 (`../hexagon/`) | v3 |
|---|---|
| Part I, Sections 1-3 | `s1-intro`, `s2-fields`, `s3-boxes` |
| Part I, model sets, constants, gap, equidistribution | Paper 1; `s4-constants` quotes what is used |
| Part II (Z[i], Z[omega]) and Part III (CM fields) | dropped: the general proof covers them; the minor arc estimate is in Paper 2 |
| Part IV, dense-subset theorem (Prop. N, Prop. F, limit theorem, diamonds) | `s5a`-`s5d` |
| Part I, rigidity proofs, earlier work, provenance | `s6-rigidity`, `s7-earlier`, `s8-provenance` |

`anc/constants.py` certifies the enclosures of c_tri and c_sq (copied from `../hexagon/anc/`).
