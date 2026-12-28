# Equilateral triangles and few distances

Working note, 28 December 2026 (Alon Amit and Claude), not refereed: `equilateral.pdf`, `equilateral.tex`.

For a finite planar set X with n points, let Δ(X) be the number of equilateral triangles with vertices in X.

| result | where | rests on |
|---|---|---|
| D(X) ≤ C n/√(log n) and Δ(X) ≥ (ρ₄/3 + ε) n² (ρ₄/3 = 0.12658…) force X into Q(√−3), with all but ηn points a dense subset of a disc of the triangular lattice | Theorem 1, Corollary 2 | Shao's theorem (arXiv 1308.2247, Theorem 2.1) and the three-generator theorem in [`../three-generators`](../three-generators) |
| a triangular lattice disc has (0.1955 + o(1)) n² equilateral triangles; no set with o(n) distances has more; the threshold ρ₄/3 is sharp (four-ball sets in Q(√−3, √2)) | Proposition 3 | Shao; Theorem 4.1(b) of Hexagon 2612.04304 for the example |
| Δ(X) ≥ (ρ₄/3 + ε) n² implies D(X) ≥ (c_tri − o(1)) n/√(log n), the sharp constant | Corollary 4 | Theorems 5.1 and 4.2 of Hexagon 2612.04304 |
| for sets with (c_tri + o(1)) n/√(log n) distances: a piece with Δ(Y) ≥ (ρ₄/3 + ε)|Y|² is equivalent to ChatGPT's statements (D), (E), (P), (L), and implies that X lies in the triangular lattice | Corollary 5 | the above and Theorem 1 of [`../chatgpt`](../chatgpt) |

Nothing uses the manuscripts of Price or Goel. Open: proving the hypothesis on triangles for extremal sets
(Problem 7), and the statement for progressions of every rank (Problem 8). The proofs have been read by
their author only.

`triangles.py` computes the constants ρ_m and counts triangles exactly in lattice discs, in the best lattice
sets of [`../../shortest-distances/lattice_best.json`](../../shortest-distances/lattice_best.json), and in
the four-ball sets; output in `triangles.log`. Run `python3 triangles.py > triangles.log` (numpy and scipy,
about 2 minutes).

`table_sets.py` counts the equilateral triangles of every rigid set of the Fixed Distances table with at most
8 distances (it uses the loader of `../../shortest-distances/graphs.py` and needs a checkout of
`affinemess-website` next to this repository); output in `table_sets.log`. Of the 344 sets with n ≥ 2d
points, 312 have T/n² ≥ 0.38; the others are polygon sets, except two lattice pieces just below the
threshold. Run `python3 table_sets.py > table_sets.log` (about 2 minutes).
