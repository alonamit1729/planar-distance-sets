# Five points, seven distances: an independent check of the (5, 7) cell

The table of n-point d-distance sets on affinemess.com
([cell (5, 7)](https://affinemess.com/#applets/fixed-distances/n5d7)) says: up to symmetry there are 76
ways to split the ten pairs of five points into seven distance classes, all 76 occur in the plane, each as
a 3-parameter family (up to similarity), and there are no rigid, 1- or 2-parameter configurations.
That cell was computed with msolve and Singular in `tools/fixed-distances` of `alonamit1729/affinemess-website`.
The code here is new, shares nothing with it, and uses only Python, NumPy, SymPy and mpmath (interval
arithmetic). It confirms the cell in full. The optional regression suite is separate from the three main steps.

| step | claim | file | how it is proved |
|---|---|---|---|
| 1 | There are exactly 76 types (set partitions of the 10 pairs into 7 classes, up to the 120 relabellings of the points): 40 of shape 2·2·2·1⁴, 30 of shape 3·2·1⁵, 6 of shape 4·1⁶. | `patterns.py` | Canonical forms (minimum over S₅) of all 5880 partitions, and independently Burnside's lemma. The same code gives 124 types for d = 3, as in the table. |
| 2 | All 76 types are realizable, each with a 3-parameter family. | `realize.py` → `realizations_5_7.json` | For each type a configuration with exactly the seven prescribed distance classes is found numerically, three coordinates are fixed at dyadic rationals, and the Krawczyk interval test certifies a unique exact solution of the remaining 3×3 system in a tiny box. On that box, interval arithmetic shows that the seven class distances are pairwise different and nonzero, and Krawczyk's success implies the 3×3 Jacobian block is invertible. By the implicit function theorem the type's realization space contains a smooth 3-dimensional manifold there. |
| 3 | No type has hidden rigid, 1- or 2-parameter configurations. | `degenerate.py` → `degenerate_5_7.json` | See below. |

Coordinates are taken in the slice p₀ = (0, 0), p₁ = (1, 0), which fixes direct similarities of labelled points. Reflection in the x-axis remains if indirect similarities are allowed. Thus a
type is three equations (one per extra coincidence) in six unknowns.

## Step 3 in detail

Where the Jacobian of the three equations has rank 3, the realization space is a 3-manifold and the other
distances stay distinct nearby, so the configuration lies on a 3-parameter family. A rigid or
lower-dimensional configuration (the x² + y² = 0 phenomenon) can only occur at a real point where the rank
drops.

- For each type, the ideal of the equations plus all 3×3 minors of the Jacobian is saturated by the ten
  squared distances and the 21 differences of class distances (a Gröbner basis computation in SymPy, exact
  over ℚ). For **70 types** this gives the unit ideal: the rank never drops at a nondegenerate point, even
  over ℂ.
- For the other **6 types** the valid rank-deficient set is a smooth surface of rank exactly 2.
  Types 20, 57, 63, 71 and 73 have four collinear points there. **Type 60** has two distinct
  lines through p₀, containing the triples 013 and 024. In that row p₂ = p₁ is a collision and
  p₂ = −p₁ would force D₃₄ = D₀₁, an extra equality (D denotes squared distance).
- In the labelled slice, each exceptional germ is two smooth 3-dimensional branches meeting
  transversely inside a smooth 4-dimensional manifold. See [the local proof](SINGULAR.md).
  The tabulated family is one branch. Its indicated parameter slice is the intersection with
  the other branch. All rows are restricted to distinct points and exactly the prescribed
  seven classes. Each branch contains smooth valid configurations arbitrarily close to the
  crossing, so local dimension is always 3.
- `degenerate.py` checks both inclusions. It substitutes the special slice into the saturated
  basis and reconstructs the six coordinates from recovered parameters modulo that basis,
  inverting only D₁₂ for 71 and D₂₃ for 73. The interval minor is an additional witness.

| type | classes of size > 1 (points 0–4) | rank-deficient configurations | family through them |
|---|---|---|---|
| 20 | {01, 02, 13}, {03, 12} | p₂, p₀, p₁, p₃ equally spaced on a line, p₄ anywhere | p₂ = (cos a, sin a), p₃ = (1 − cos a, sin a), p₄ free; a = π |
| 57 | {01, 02}, {03, 14}, {04, 13} | \|p₂\| = 1, p₃ = (s, 0), p₄ = (1 − s, 0) | p₃ = (s, t), p₄ = (1 − s, −t); t = 0 |
| 60 | {01, 02}, {03, 24}, {04, 13} | \|p₂\| = 1, p₃ = (1 − α, 0), p₄ = α p₂ | p₃ = (1 − α, β), p₄ = α p₂ + β p₂⊥; β = 0 |
| 63 | {01, 02, 34}, {04, 13} | \|p₂\| = 1, p₃ = (s + 1, 0), p₄ = (s, 0) | p₄ = (s, t), p₃ = p₄ + p₁; t = 0 |
| 71 | {01, 02}, {12, 34}, {14, 23} | \|p₂\| = 1, p₁, p₂, p₃, p₄ collinear with p₃ − p₄ = p₂ − p₁ | p₄ free, p₃ = p₄ + p₂ − p₁; p₄ on line p₁p₂ |
| 73 | {02, 13}, {03, 12}, {04, 23} | p₂ = (1 − s, 0), p₃ = (s, 0), \|p₄\| = \|2s − 1\| | p₃ = (s, t), p₂ = (1 − s, −t), p₄ = rotation of p₃ − p₂; t = 0 |

The old computation also reported full Jacobian rank everywhere for 70 types and six types needing a closer
look; the two counts agree. Type numbers are positions in `orbit_reps(7)` from `patterns.py`.

## Audit

ChatGPT audited Step 3 on 26 December 2026. It corrected the description of the six exceptional types: an
earlier version of this page said that all six have four collinear points, which is false for type 60
(the points (0, 0), (1, 0), (0, 1), (−2, 0), (0, 3) have rank 2 and only the collinear triples 013 and 024).
The local proof in [`SINGULAR.md`](SINGULAR.md), the check of the reverse inclusion in `degenerate.py` and the
tests in `test_singular.py` are from that audit. The statement of the cell is unchanged.

## Run

    pip install sympy mpmath numpy
    python3 patterns.py 7     # 76 types (Burnside and canonical forms)
    python3 realize.py        # 76 of 76 certified realizable, smooth 3-dimensional families
    python3 degenerate.py     # 70 full rank + 6 checked in both directions
    python3 -m unittest -v test_singular

`patterns.py d` works for any d; `realize.py` and `degenerate.py` are written for d = 7 (three equations).
