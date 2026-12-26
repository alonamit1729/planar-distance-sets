# Collinear sets in the Fixed Distances table

Question: does the table of n-point sets with d distances (<https://affinemess.com/#applets/fixed-distances>) miss any
sets whose points all lie on a line? Checked on 26 December 2026, for every cell with d ≤ 7.

**A collinear set is never rigid in the plane.** Put its points on a circle of radius R, at arc lengths equal to their
positions on the line. Two points at distance D get the chord 2R sin(D/2R), which depends only on D and increases with
D while the whole arc is shorter than half the circle. So equal distances stay equal and different ones stay different,
and as R → ∞ the arc tends to the line. Every collinear set is therefore a limit of non-collinear sets with the same
pattern. It belongs to a family, and what can be missing from the table is only that family.

**Where they occur.** The distances from the leftmost point are all different, so n collinear points have at least
n − 1 distances: only cells with n ≤ d + 1 can contain collinear sets.

**Result.** Up to reversal there are 56 collinear patterns with at least three points and d ≤ 7,
51 in solid cells and 5 in the dashed cells (7,7), (8,7). In every cell the family of each one is listed. In (6,7) three patterns on the
line, {0, s, 2s, c, c+s, c+2s} with c < s, s < c < 2s or c > 2s, are one pattern in the plane: its two-parameter family (two congruent
isosceles triangles on one circle, one a rotation of the other) was missing from the table while the cell held lower bounds, and is
card 2309 since the cell was classified ([`seven-distances/six-points/`](../seven-distances/six-points)). Every (6,7) family through a
collinear set now has a card on the page (`match.log`).

| file | what it does |
|---|---|
| `lines.py 8` | all patterns of collinear sets with at most 8 distances, one point at a time, in exact rational arithmetic (positivity by z3); writes `lines8.pkl` |
| `brute.py` | independent check: the patterns that fix the set on the line, against all integer sets up to 30 or 40 |
| `arcs.py` | bends every pattern onto a circle, checks the pattern in floating point, and gives the rank bound for the dimension |
| `match.py` | looks each pattern up in the table's families (needs `affinemess-website` next to this repository) |

| `branches.pdf` (`.tex`) | proof that on eight cards of the table the drawn set cannot be flexed to its collinear set without two points merging, and how each can be moved there through states where points merge |
| `branches.py` | the exact computations behind it (Singular, msolve; input `branches.json`, output `branches-check.log`) |

Run the first four in this order (`pip install z3-solver numpy sympy`); they take under a minute. The logs are the output.
Card numbers in `match.log` are those of the table's entry pages.
