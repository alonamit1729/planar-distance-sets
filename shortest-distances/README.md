# The graph of shortest distances

Working note (27 December 2026, not refereed): [`shortest-distances.pdf`](shortest-distances.pdf) (source `.tex`).

For a planar set X with d distances, G(X) joins the pairs at the **smallest** distance (a penny graph). The note
records what G looks like for every set with coordinates in the [Fixed Distances table](https://affinemess.com/fixed-distances.html)
(118,549 sets: every classified cell with d ≤ 8, and the d = 7 lists), proves that a covering patch of equilateral
triangles makes a set a lattice piece and that a rigid class graph makes it rigid, explains why G is a poor tool for
the deletion arguments that the diameter graph drives, and gives examples that break small-d patterns for large d.

| file | what it is |
|---|---|
| `graphs.py` | builds G for every set, writes `summary.json` (per cell and kind: connected, isolated points, triangles, edges against Harborth's bound, rigidity of G, triangle patches, degrees on and inside the hull) and `special.txt` (the sets behind Observations 2-4 of the note) |
| `examples.py` | Examples 10 and 11 of the note, in exact integer arithmetic; output in `examples.log` |

Run: `pip install numpy scipy`, with a checkout of `alonamit1729/affinemess-website` next to this repository (or
`$AFFINEMESS_WEBSITE`), then `python3 graphs.py` (about 30 seconds) and `python3 examples.py` (seconds).
Distances are split into their classes from the coordinates; the script asserts a clean split for every set, so G is
exact. The rigidity rank of G is a floating-point rank.
