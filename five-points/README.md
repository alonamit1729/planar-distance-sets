# Five points, seven distances: an independent check of the (5, 7) cell

The table of n-point d-distance sets on affinemess.com
([cell (5, 7)](https://affinemess.com/#applets/fixed-distances/n5d7)) says: up to symmetry there are 76
ways to split the ten pairs of five points into seven distance classes, all 76 occur in the plane, each as
a 3-parameter family (up to similarity), and there are no rigid, 1- or 2-parameter configurations.
That cell was computed with msolve and Singular in `tools/fixed-distances` of `alonamit1729/affinemess-applets`.
The code here is new, shares nothing with it, and uses only Python, NumPy, SymPy and mpmath (interval
arithmetic). It confirms the cell in full. Total running time is about 10 seconds.

| step | claim | file | how it is proved |
|---|---|---|---|
| 1 | There are exactly 76 types (set partitions of the 10 pairs into 7 classes, up to the 120 relabellings of the points): 40 of shape 2·2·2·1⁴, 30 of shape 3·2·1⁵, 6 of shape 4·1⁶. | `patterns.py` | Canonical forms (minimum over S₅) of all 5880 partitions, and independently Burnside's lemma. The same code gives 124 types for d = 3, as in the table. |
| 2 | All 76 types are realizable, each with a 3-parameter family. | `realize.py` → `realizations_5_7.json` | For each type a configuration with exactly the seven prescribed distance classes is found numerically, three coordinates are fixed at dyadic rationals, and the Krawczyk interval test certifies a unique exact solution of the remaining 3×3 system in a tiny box. On that box, interval arithmetic shows that the seven class distances are pairwise different and nonzero, and Krawczyk's success implies the 3×3 Jacobian block is invertible. By the implicit function theorem the type's realization space contains a smooth 3-dimensional manifold there. |
| 3 | No type has hidden rigid, 1- or 2-parameter configurations. | `degenerate.py` → `degenerate_5_7.json` | See below. |

Coordinates are taken in the slice p₀ = (0, 0), p₁ = (1, 0), which meets every similarity class once, so a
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
- For the other **6 types** the rank does drop, always on a 2-dimensional set of configurations in which
  four of the points are collinear (the printed bases show it; for type 71 one also uses that a real
  cross product (p₃ − p₄) × (p₄ − p₁) = 0 with p₂ ≠ p₁ makes p₁, p₂, p₃, p₄ collinear). Geometrically, a
  quadrilateral with two pairs of equal opposite sides (or the analogous condition) has two real branches,
  parallelogram and isosceles trapezoid, which cross exactly at the collinear position. For each of these
  types `degenerate.py` writes down an explicit 3-parameter family that solves the equations identically
  (checked symbolically), whose boundary is the whole rank-deficient set (checked symbolically), and on
  which a 3×3 minor of the Jacobian is not identically zero (certified by interval evaluation). So every
  rank-deficient configuration is a limit of smooth points of a 3-parameter family of the same type: none
  is isolated, and none lies on a lower-dimensional piece. The real dimension is never more than 3 either,
  since a 4-dimensional piece would consist of rank-deficient points, and those form only 2-dimensional sets.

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

## Run

    pip install sympy mpmath numpy
    python3 patterns.py 7     # 76 types (Burnside and canonical forms)
    python3 realize.py        # 76 of 76 certified realizable, smooth 3-dimensional families
    python3 degenerate.py     # 70 full rank + 6 checked; asserts 76

`patterns.py d` works for any d; `realize.py` and `degenerate.py` are written for d = 7 (three equations).
