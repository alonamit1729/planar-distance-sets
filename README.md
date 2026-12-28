# Planar distance sets

Code, data and LaTeX sources for papers on finite sets of points in the plane that determine few distinct
distances, by Alon Amit and Claude (Anthropic). Write g(d) for the largest number of points in the plane
that determine at most d distinct distances. Erdős and Fishburn (1996) determined g(d) for d ≤ 6.

| folder | paper | result |
|---|---|---|
| [`seven-distances/`](seven-distances) | *The largest planar seven-distance sets*, [Hexagon 2610.00534v3](https://hexagonmath.org/2610.00534v3) (code as posted: tag [`g7-v3`](https://github.com/alonamit1729/planar-distance-sets/releases/tag/g7-v3)); also the note *Fourteen points, seven distances* ([`fourteen/`](seven-distances/fourteen)) | g(7) = 16, with exactly two sixteen-point sets, sixteen fifteen-point sets and 84 fourteen-point sets |
| [`eight-distances/`](eight-distances) | *The largest planar eight-distance set* ([PDF](eight-distances/paper/eight-distances.pdf)); its first version, *Planar eight-distance sets have at most nineteen points* ([PDF](eight-distances/paper/first-proof.pdf)), with another proof of the bound; also the note *How far does a lemma-free search for g(8) get?* ([`search-scale/`](eight-distances/search-scale)), and the note *The nineteen-point planar set with eight distances is unique* ([`nineteen/`](eight-distances/nineteen)) | g(8) = 19, attained only by the hexagon of side 2 in the triangular lattice; exactly five eighteen-point, 27 seventeen-point, 137 sixteen-point, 572 fifteen-point and 1906 fourteen-point sets with eight distances ([`ranks/`](eight-distances/ranks)) |
| [`arithmetic-rigidity/`](arithmetic-rigidity) | *Arithmetic rigidity of planar sets with few distinct distances*, [Hexagon 2612.04304](https://hexagonmath.org/2612.04304) (version 3, posted 21 December 2026, from [`v3/`](arithmetic-rigidity/v3); versions 1 and 2 from [`hexagon/`](arithmetic-rigidity/hexagon)). Also research reports, not refereed: *Understanding Price's algebraicity theorem*, *Toward quadratic arithmetic rigidity of extremal planar distance sets*, and three papers on dense subsets of lattices and model sets (PDFs in [`paper/`](arithmetic-rigidity/paper)) | Study of Assertion A of [Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1); dense subsets of model sets in any number field have asymptotically at least as many distances as the extremal window, with sharp constants; conditionally on that manuscript, large near-extremal sets lie in the triangular lattice |
| [`norms-in-number-fields/`](norms-in-number-fields) | *Norms in number fields* ([PDF](norms-in-number-fields/paper/norms-in-number-fields.pdf)), [Hexagon 2612.05376](https://hexagonmath.org/2612.05376) (version 1, 21 December 2026), split off from Hexagon 2612.04304 | Norm Kneser inequality at all places with its cases of equality; relative norms of integers in boxes with explicit constants; norms of differences of boxes, and the gap: only Q(√−3) and Q(i) have constant below 1 |
| [`lattice-circles/`](lattice-circles) | *Lattice points on almost all circles against additive characters* ([PDF](lattice-circles/paper/lattice-circles.pdf)), [Hexagon 2612.05389](https://hexagonmath.org/2612.05389) (version 1, 21 December 2026), split off from Hexagon 2612.04304 | For almost all circles the lattice points cancel against any additive character off the major arcs; the same for relative norms in any number field stable under complex conjugation |
| [`collinear/`](collinear) | (check of the Fixed Distances table) | No collinear set is rigid in the plane: each bends into a circular arc with the same pattern. All 56 collinear patterns with at most seven distances compared with the table |
| [`loops/`](loops) | *One-parameter families of planar distance sets close up into loops* ([PDF](loops/loops.pdf)) | Every one-parameter family with a given pattern of equal distances, continued through states where points merge, is a closed loop; conditions under which a merger cannot be avoided |
| [`five-points/`](five-points) | (check of the Fixed Distances table) Independent check of the cell (5, 7) | the 76 seven-distance types of five points are all realizable, each a 3-parameter family, with no rigid or lower-dimensional configurations |
| [`shortest-distances/`](shortest-distances) | *The graph of shortest distances of planar sets with few distances* ([PDF](shortest-distances/shortest-distances.pdf)), working note | The graph of pairs at the smallest distance for every set in the Fixed Distances table: it becomes connected, triangle-rich and rigid near the maximum; a covering patch of triangles forces a lattice piece; the graph is a poor tool for deletion arguments |
| [`distance-profiles/`](distance-profiles) | *What each point sees: distance profiles of planar sets with few distances* ([PDF](distance-profiles/distance-profiles.pdf)), working note | For each point, how many points it sees at each distance: in lattice discs the profile is r(N) cut off by the rim (never unimodal, one profile per symmetry orbit); each point sees between a quarter and all of the distances; profiles are far from flat; fewer than n/10 distances needs about 10^22 points |
| [`displacements/`](displacements) | *The displacement conjecture at the extremal scale* (ChatGPT, 27 December 2026, [PDF](displacements/chatgpt/Displacement-16.pdf)) and Claude's [review](displacements/REVIEW.md), working note | Under the extremal distance bound, the Erdős–Fishburn conclusion is equivalent to an additive statement (a piece with \|Y−Y\| < 16\|Y\|, or energy above the four-ball's, or a rank-3 progression); the step from a rank-3 progression to an imaginary quadratic field avoids Price and Goel, the additive step is open |
| [`disks-and-hexagons/`](disks-and-hexagons) | *Disks versus hexagons in the triangular lattice* (ChatGPT, 27 December 2026, [PDF](disks-and-hexagons/chatgpt/Disks-and-hexagons.pdf)), Claude's [review](disks-and-hexagons/REVIEW.md) and the extension *How fast do discs overtake hexagons?* ([PDF](disks-and-hexagons/rate.pdf)), working notes | The lattice disc with at most k distances eventually beats the best Bao–Yu hexagon by the factor 2π/(3√3) = 1.209; each hexagon with sides r, s realises exactly the norms of the regular hexagon of side r+s, misses a share ≫ 1/√log of the norms up to its diameter, so the limit comes at a logarithmic rate, (log k)^(−1/4) by Astra's follow-up (4% at 27 million points) |

Each folder has its own README: what each file proves, how to run it, and how long that takes. The papers
cite these folders, and `eight-distances/` uses the seven-distance code (`fewdist.py`, `fourteen/`), so keep
the folders side by side.

## Elsewhere

- The g(7) proof as an annotated notebook: <https://affinemess.com/16-7-proof.html>, and runnable in the
  browser at <https://alonamit1729.github.io/live-notebooks/16-7-proof.html> (built from this repository by
  `alonamit1729/live-notebooks`).
- The table of all known counts of n-point d-distance sets: <https://affinemess.com/fixed-distances.html>
  (its own computations are in `tools/fixed-distances` of `alonamit1729/affinemess-applets`).

## Versions

A paper that is submitted or posted gets a tag here (for example `g7-v1`), and cites the code at that tag,
so readers always find the code the paper describes. The folders moved here from the website repository
`alonamit1729/affinemess-applets` on 4 December 2026; each folder's README says from which commit.
