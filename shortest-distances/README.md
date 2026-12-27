# The graph of shortest distances

Working note (27 December 2026, second version, not refereed): [`shortest-distances.pdf`](shortest-distances.pdf) (source `.tex`).

For a planar set X with d distances, G(X) joins the pairs at the **smallest** distance (a penny graph). The note
records what G looks like for every set with coordinates in the [Fixed Distances table](https://affinemess.com/fixed-distances.html)
(118,549 sets: every classified cell with d ≤ 8, and the d = 7 lists), proves that a covering patch of equilateral
triangles makes a set a lattice piece and that a rigid class graph makes it rigid, explains why G is a poor tool for
the deletion arguments that the diameter graph drives, and gives examples that break small-d patterns for large d.
Section 4 is about cycles: triangles and rhombi are faces; sets with n ≥ 2d + 2 can have girth 4 without squares,
girth 5, girth 6, no cycle, or a matching; inside the triangular lattice the girth is 3 or at least 6; and a
conjecture for sets close to the maximum.

| file | what it is |
|---|---|
| `graphs.py` | builds G for every set, writes `summary.json` (per cell and kind: connected, isolated points, triangles, edges against Harborth's bound, rigidity of G, triangle patches, degrees on and inside the hull) and `special.txt` (the sets behind Observations 2-4 of the note) |
| `examples.py` | Examples 10 and 11 of the note, in exact integer arithmetic; output in `examples.log` |

| `cycles.py` | girth, triangles, 4-cycles without a chord (and how many are squares), smallest degree, 2-connectedness, and for n ≥ 2d the independence and chromatic numbers; writes `cycles.json` and `cycles-special.txt` (Section 4.2) |
| `lattices.py` | the smallest discs with n ≥ 2d + 2 in the square lattice, the honeycomb, the integers of Q(√−7) and a rhombic lattice, with their graphs (Theorem 16); exact; output `lattices.log` |
| `pentagonal.py`, `pentagonal.c` | model sets of Z[ζ₅]: checks Proposition 17 on small sets and counts the two sets of Theorem 16 with about 595,000 points; output `pentagonal.log` (build the C program first: `gcc -O2 -o pentagonal pentagonal.c -lm`) |

Run: `pip install numpy scipy`, with a checkout of `alonamit1729/affinemess-website` next to this repository (or
`$AFFINEMESS_WEBSITE`), then `python3 graphs.py` (about 30 seconds), `python3 examples.py`, `python3 cycles.py`, `python3 lattices.py` and `python3 pentagonal.py` (seconds each).
Distances are split into their classes from the coordinates; the script asserts a clean split for every set, so G is
exact. The rigidity rank of G is a floating-point rank.
