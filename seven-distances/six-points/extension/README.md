# The (6,7) sets over five points with at most four distances (exact extension)

Every six-point set with seven distances that contains five points with at most four distances is one of these five-point
sets plus a point. The five-point lists are complete (the table's cells (5,2), (5,3), (5,4)), so adding one point in every
possible way gives all such six-point sets, in exact arithmetic. This was the first method used for the cell, and it is
independent of the direct solve in the folder above, which it cross-checks.

Run from this folder, with `fd/` a copy of (or link to) `affinemess-website/tools/fixed-distances` (the scripts use
`fd/cells/cellcert.py`, `fd/g7fin/gen`, `fd/g7count` and a scratch folder `fd/tmp`) and the website checkout next to this
repository (`../../../../affinemess-website`, for `cells/fam_5_4.json` and the table's lists). Needs python-flint,
cypari2, mpmath, sympy, numpy, msolve, Singular.

| step | script | output |
|---|---|---|
| exact coordinates of the 34 rigid (5,3) and 468 rigid (5,4) sets in a number field K = Q[t]/m, points (x, u sqrt(w)) | `base54.py 3`, `base54.py 4` | `base53.json`, `base54.json` |
| every point added to a rigid base: intersections of two loci (bisectors, circles) in K(sqrt D); equalities decided exactly (flint, mod m) | `extend_rigid.py` | `ext53.pkl`, `ext54.pkl` (not committed, 66 MB; rerun) |
| similarity classes | `dedupe.py` | `classes.pkl` (not committed, 58 MB): 141,088 rigid (6,7) sets |
| family patterns over (5,2), (5,3) and rigid (5,4) | `fam34.py` | `fam34.pkl` |
| the 25 flexible (5,4) types: certified points, then a point added | `flexbase.py`, `extflex.py`, `flexleft.py` | `flexbase.json.gz`, `flexhits.pkl`, `flex_left.json` |
| no isolated set hides on a flexible (5,4) type (tangencies) | `hidden.py`, `hidden2.py` | `hidden_sets.json` (0 isolated) |
| all family patterns (2,780 curves, 26 surfaces) | `famcmp.py` | `families.json`: [pattern, dimension, bases] |
| comparison with the table's lists and with the direct solve | `compare.py`, `cmp7.py`, `known.py`, `match2.py` | printed |

`pat.py`: canonical pattern (least restricted-growth string under the 720 relabellings, as `../enum.c`).

Result: 141,088 rigid sets and 2,806 family patterns, all found by the direct solve, which finds nothing more over these
bases (`match2.py`). The comparison found the two bugs of the first direct run described in `../README.md`.
