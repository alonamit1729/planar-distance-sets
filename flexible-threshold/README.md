# How few distances can a flexible planar set have?

Note: [`flexible-threshold.pdf`](flexible-threshold.pdf) (source `flexible-threshold.tex`), 28 December 2026, working note, not checked by anyone
but its author (Claude).

Question (Alon, 28 December 2026): two regular m-gons on one circle, one turning against the other, flex with n = 2m points and
⌊3m/2⌋ ≈ 3n/4 distances. Is every set with fewer than (3/4 − ε)n distances rigid for large n?

- **The count is right, and it is optimal for points on a circle** (Theorem 23a of the rigidity draft in `erdos-fishburn-research`).
- **In general the answer is no.** 9 points with 5 distances flex (T + t·iT); three translating discs of the triangular lattice have
  (2/3 + o(1))n distances (Proposition 3, with an exact formula); a lattice disc with one point sliding on a mirror line has (1/2 + o(1))n.
  So the threshold is conjecturally 1/2 (only the upper side is proved): the asymptotic form of Conjecture A (n ≤ 2d for flexible sets).
- **Rigid sets are algebraic** (Theorem 5): every rigid set is similar to one with algebraic coordinates, and every flexible set flexes through
  sets with transcendental coordinates (a flexible set may itself be algebraic). So X(n,d) is finite iff all its sets are algebraic, and the rigidity threshold is the algebraicity threshold; on Price's Assertion A or Goel's Theorem 5.2 flexible sets have
  d/(n/√log n) → ∞ (Corollary). Unconditionally only d ≥ cn/log n (Guth–Katz) is known.
- **New structure theorem** (Theorem 6, unconditional): a flexible set with d ≤ c₀n/log(2K) distances has two K-point subsets that stay
  directly congruent along the flex while the angle between them changes. In the examples below 3/4 such pairs have at most 3 points.

| file | what it does |
|---|---|
| `families.py` | the flexible families of the note, as functions of the parameter |
| `counts.py` -> `counts.log` | exact numbers of distances (integer arithmetic, FFT for difference sets), checked against floating point for small members (2 s) |
| `search.py` -> `search.log` | beam search over the translation vectors V of products U_R + tV (heuristic, 1 min) |
| `turning.py` -> `turning.log` | lists the direct motions with at least 3 matches in small members and tests whether they turn (10 s) |

Both need `numpy`. The computations illustrate the note; no proof uses them.
