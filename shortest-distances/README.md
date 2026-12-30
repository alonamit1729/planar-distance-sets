# The graph of shortest distances

Working note (30 December 2026, tenth version): [`shortest-distances.pdf`](shortest-distances.pdf) (source `.tex`).
Section 5.3 (Theorems 23 and 30) was read by one referee, ChatGPT (Astra), on 30 December 2026; the tenth version
makes the repairs of that report. No human has refereed the note.

For a planar set X with d distances, G(X) joins the pairs at the **smallest** distance (a penny graph). The note
records what G looks like for every set with coordinates in the [Fixed Distances table](https://affinemess.com/fixed-distances.html)
(118,549 sets: every classified cell with d ≤ 8, and the d = 7 lists), proves that a covering patch of equilateral
triangles makes a set a lattice piece and that a rigid class graph makes it rigid, explains why G is a poor tool for
the deletion arguments that the diameter graph drives, and gives examples that break small-d patterns for large d.
Section 4 is about cycles: triangles and rhombi are faces; sets with n ≥ 2d + 2 can have girth 4 without squares,
girth 5, girth 6, no cycle, or a matching; inside the triangular lattice the girth is 3 or at least 6.
Section 5 is about sets close to the maximum g(d): one stray point can reduce G to a single edge in sets that are
asymptotically as good as lattice discs (only beyond about 10^3000 points); the graph G* of the typical
nearest-neighbour distance is the robust object; a subset of the triangular lattice within a factor 1 + η of the
best possible number of distances is, up to εn points, a full disc of a sublattice (Theorem 23; one referee read the
proof and accepted it after local repairs, which this version makes), so its G* has about 3n edges and 2n triangles;
on Goel's structure theorem (Hexagon 2612.04101, Theorem 6.1) the same holds for all planar sets
with n ≥ (1 − η) g(d) points (Theorem 30, through the finite adeles; read by the same referee; the third version
claimed this with a circular argument). The analytic part of that proof is a statement without any unproved
hypothesis (Theorem 30′): a sequence of planar sets with asymptotically the fewest distances consists of almost
discs as soon as the sets have lattice cores of every proportion below 1; what an unconditional Theorem 30 still
needs is exactly those cores; an exchange argument (Proposition 40, Corollary 41) then shows that a set with exactly g(d)
points has at most as many holes in its core as it has stray points, which explains the "law of six" in the core; a point off the lattice costs such a set at least n^(1-δ) private distances
(Proposition 42), and since adding a neighbour to a set costs at most as many new distances as the set has runs in that direction (Lemma 43), such a set has no point off the lattice, or at least n^(1/2-δ) of them, or a lattice part with n^(1-δ) holes (Proposition 44); thresholds 2/3, 3/4, 6/7 for triangles and for vertices
of degree 5 and 6 at a fixed share of g(d), conditional on a density conjecture (its missing piece, a gap at the split primes, is proved at level q for every split prime, Proposition 35, so the conjecture holds for periodic sets whose period is a split prime or has only nonsplit prime factors, Corollary 36, and for every period when the set of classes is not too thin, Proposition 37); and in the data each point missing
from g(d) costs at most 6 triangles and 6 edges. Section 6 asks how few distance classes determine a rigid set: in the table the two shortest classes determine every rigid set with n ≥ 2d+1 points (66 sets), and the shortest class alone every one with n ≥ 2d+2; each of these 66 sets is one patch of triangles of its two shortest distances, and such a patch leaves only the ratio of the two distances free (proved); a set with 23 points and 11 distances already needs its three shortest classes, and for large d no fixed number of shortest classes suffices (both proved). Section 5.6 computes the best lattice sets for d ≤ 48 (two values improve
on Bao and Yu, arXiv 2509.00880): they are filled hexagon-like patches that attain or nearly attain Harborth's edge
bound; from the hexagon of side 11 on discs are better, which answers a conjecture of Bao and Yu, and sets with nearly
the fewest distances then never attain Harborth's bound.

| file | what it is |
|---|---|
| `graphs.py` | builds G for every set, writes `summary.json` (per cell and kind: connected, isolated points, triangles, edges against Harborth's bound, rigidity of G, triangle patches, degrees on and inside the hull) and `special.txt` (the sets behind Observations 2-4 of the note) |
| `examples.py` | Examples 10 and 11 of the note, in exact integer arithmetic; output in `examples.log` |

| `cycles.py` | girth, triangles, 4-cycles without a chord (and how many are squares), smallest degree, 2-connectedness, and for n ≥ 2d the independence and chromatic numbers; writes `cycles.json` and `cycles-special.txt` (Section 4.2) |
| `lattices.py` | the smallest discs with n ≥ 2d + 2 in the square lattice, the honeycomb, the integers of Q(√−7) and a rhombic lattice, with their graphs (Theorem 16); exact; output `lattices.log` |
| `near.py` | sets with n ≥ 0.75 g(d): G against G*, least numbers of triangles and edges against T − 6m and E − 6m (Observation 22), and how often each distance occurs in lattice discs; output `near.log`, `near.json` |
| `stray.py` | Theorem 19: exact n and number of distances of a lattice disc with one stray point, with thresholds on the circles; output `stray.log` (about 1 minute) |
| `kneser_split.py` | Observation 34: can a set of residue classes modulo a split prime q = 7, 13, 19 save distances cheaply? Exact clique search; output `kneser_split.log` (about 10 minutes) |
| `split_level_q.py` | finite check for the proposition on split primes at level q (Proposition 35): the two eigenvalue bounds for the split primes 19 ≤ q < 20000; output `split_level_q.log` (seconds) |
| `split_level_49.py` | search (simulated annealing) for cheap savings among the 343 classes modulo p²·p̄ for q = 7, the first level not covered by Proposition 35; none found; output `split_level_49.log` (2 minutes) |
| `lattice_best.py` | Table 2: the largest subsets of the triangular lattice with d distances in an exact search over families of norms, and their graphs; `python3 lattice_best.py DMAX 4 12 > lattice_best.log` (DMAX = 48: about 15 minutes), sets in `lattice_best.json` |
| `lattice_all.py` | all the largest sets of that search for d ≤ 32, up to symmetry: how many, filled or not, connected or not; output `lattice_all.log` (about 2 minutes; reads `lattice_best.json`) |
| `local_search.py` | exchange test on the sets of `lattice_best.json`: remove up to 3 points that carry a private distance, add one more than were removed; also the cheapest single addition and the runs of each set; output `local_search.log` (under a minute) |
| `cheapest_addition.py` | cheapest single lattice point to add to hexagons and discs (new distances it creates, against the number of runs); output `cheapest_addition.log` |
| `class_rigidity.py` | Section 6: for every rigid set of the table with n ≥ 2d − SLACK, the least number of distance classes whose internal equalities determine the set to first order; output `class_rigidity.log`, `class_rigidity.json` (SLACK 1, seconds) and `class_rigidity_3.log`, `class_rigidity_4.log` (SLACK 3 and 4, 20 seconds each); needs the website checkout like `graphs.py` |
| `class_rigidity_examples.py` | the same test for the m shortest classes of lattice examples (square lattice, honeycomb, triangular lattice without every third line, rhombic, ring of √−7); output `class_rigidity_examples.log` |
| `class_rigidity_exact.py` | exact version of the class test for the 2642 sets with 8 distances and 14 to 17 points (ranks modulo a prime, with `../eight-distances/ranks/rigid.py`); same counts as the floating-point run; output `class_rigidity_exact.log` (40 seconds, standard library) |
| `linked_edges.py` | the hypothesis of the proposition on two classes for pieces of the triangular lattice (Section 6), counted on the triangular-lattice sets with 8 distances and 14 to 17 points, against the exact first-order test; output `linked_edges.log` (seconds) |
| `chains.py` | hypothesis of the proposition on chains (Section 6) on the rigid sets of the table with n ≥ 2d − 1: G connected and its edges linked through the two shortest distances; output `chains.log` (seconds; needs the website checkout like `graphs.py`) |
| `patches2.py` | hypothesis of the proposition on patches of two classes (Section 6): one edge-connected patch of triangles of the two shortest distances covers the set; true for all 66 rigid sets of the table with n ≥ 2d + 1; output `patches2.log` (seconds; needs the website checkout) |
| `patches_k.py` | the same for the k shortest distances, k = 1 to 4, on the rigid sets with n ≥ 2d − 3 (Table 4 of the note): three distances cover every set with n ≥ 2d, four cover every set with n ≥ 2d − 2; output `patches_k.log` (seconds; needs the website checkout) |
| `zoo_classes.py` | patches and class rigidity for the four lattice discs with n ≥ 2d + 2 of `lattices.py`: all are one patch of their two shortest distances; the rhombic disc (931 points) needs its four shortest classes; output `zoo_classes.log` (two minutes) |
| `cut_line.py` | best lattice sets with one lattice line removed: 198 sets with n ≥ 2d + 1 and d ≤ 24, none determined by its two shortest classes; the smallest has 23 points and 11 distances; exact ranks over Q; output `cut_line.log` (seconds) |
| `subsets_two_classes.py` | every subset with n ≥ 2d + 1 of the best lattice sets with 9, 10, 11 distances: all 232 and 2,325 subsets for d = 9, 10 are determined by their two shortest classes; 33 of 20,854 for d = 11 need three; exact; output `subsets_two_classes.log` (6 minutes) |
| `subsets_patches.py` | the same subsets for d = 9, 10 as patches: all 232 and 2,316 of 2,325 are one patch of their two shortest distances; output `subsets_patches.log` (seconds) |
| `subsets_2d2.py` | subsets with n ≥ 2d + 2 of the best lattice sets with 12, 13, 14 distances: no exception for 12 and 13; for 14 distances 15 subsets with 30 points need three classes; floating-point ranks; output `subsets_2d2.log` (minutes) |
| `subsets_one_class.py` | subsets with n ≥ 2d + 3 of the best lattice sets with 11, 13, 14 distances: the shortest class alone determines 325 of 379, 308 of 497, 4,220 of 6,580; the two shortest determine all; floating-point ranks; output `subsets_one_class.log` (a minute) |
| `minus_one.py` | the 46 best lattice sets with one point removed (all d ≤ 48), two (d ≤ 24) or three (5 ≤ d ≤ 16): all 3,107, all but 3 of 15,114 and all but 7 of 37,258 are determined by their two shortest classes (the exceptions have fewer than 2d + 1 points); floating-point ranks; output `minus_one.log` (a few minutes) |
| `minus_one_patches.py` | the same sets with one or two points removed as patches: all 3,107 and all but 3 of 15,114 are one patch of triangles of their two shortest distances; exact; output `minus_one_patches.log` (a few minutes) |
| `attach.py` | Section 6.1 (Lemma "Attachment"): exact certificate that the two shortest classes determine a lattice set (seeds, points attached by two bars, unions); the best lattice sets with 1 point removed (d ≤ 48), 2 (d ≤ 32), 3 (d ≤ 24), 4 (d ≤ 16); output `attach.log` (a few minutes; reads `cut_line.py`, `lattice_best.json`) |
| `lattice_2d1.py` | Table "all lattice sets with n ≥ 2d+1": every subset of the lattice in the norm families with at least 2d+1 points, certified by `attach.py` or else by exact ranks; `python3 lattice_2d1.py DMIN DMAX`, output `lattice_2d1_DMIN_DMAX.log` (d ≤ 13: about 10 minutes; d = 14 to 16: about 40 minutes, 3 GB of memory) |
| `patch_removal.c` | check of Theorem "Removing points from a patch" on every patch inside the hexagon of side 2 and a 4 × 6 parallelogram (19 million cases); `gcc -O2 -o patch_removal patch_removal.c && ./patch_removal > patch_removal.log` (about 2 minutes) |
| `hexagons.py` | Proposition 48: hexagons against discs (the hexagon of side 11 loses), and edges of lattice discs against Harborth's bound; output `hexagons.log` (2 minutes) |
| `pentagonal.py`, `pentagonal.c` | model sets of Z[ζ₅]: checks Proposition 17 on small sets and counts the two sets of Theorem 16 with about 595,000 points; output `pentagonal.log` (build the C program first: `gcc -O2 -o pentagonal pentagonal.c -lm`) |

Run: `pip install numpy scipy`, with a checkout of `alonamit1729/affinemess-website` next to this repository (or
`$AFFINEMESS_WEBSITE`), then `python3 graphs.py` (about 30 seconds), `python3 examples.py`, `python3 cycles.py`, `python3 lattices.py`, `python3 pentagonal.py`, `python3 near.py > near.log` (seconds each) `python3 stray.py > stray.log`, `python3 hexagons.py 30 > hexagons.log`, and the two longer runs in the table.
Distances are split into their classes from the coordinates; the script asserts a clean split for every set, so G is
exact. The rigidity rank of G is a floating-point rank.
