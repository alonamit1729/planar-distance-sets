# What each point sees: distance profiles

Working note (27 December 2026, not refereed): [`distance-profiles.pdf`](distance-profiles.pdf) (source `.tex`).

For a point p of a finite planar set X, its **profile** counts, for each distance r of X, the points of X at distance r
from p. The note looks at the profiles of the table's sets (d ≤ 8), of the best lattice sets of
[`../shortest-distances`](../shortest-distances) (d ≤ 48) and of triangular-lattice discs up to 10,891 points.
Results: sets with fewer than n/10 distances need about 10^22 points (Section 2); in a lattice disc the profile of p is
r(N) (the number of Eisenstein integers of norm N) up to the distance from p to the rim and a truncated copy beyond
(Proposition 1), so profiles are never unimodal and all start 6, 6, 6, 12, 6, ...; a point at distance ρR from the
centre sees between (s*(ρ)/2)² and ((1+ρ)/2)² of the distances (Proposition 3, proved), the centre a quarter; profiles
are concentrated, off the Cauchy–Schwarz bound by a factor of order √(log n) (Proposition 5); equal profiles come only
from symmetries in discs and in every set with g(d) points (Observations 6, 7). Section 5 (second version, same day): what holds for every set: bounds on one profile, pairs of profiles as the margins of
a matrix with entries 0, 1, 2 (so at most one point sees fewer than √((n−2)/2) distances), one distance across all profiles,
and a deletion bound (k distances of a set with g(d) points cannot be removed by deleting fewer than g(d) − g(d−k) points;
equality for every k in the hexagon of side 2; every distance occurs ≥ c√(log d) times for infinitely many d).
Section 6 (third version): two-point tables: sparse in the data, mirror pairs and rich bisectors forced (Proposition 14),
Stewart's theorem turns a line with k points into quadratic progressions in the set of squared distances (Lemma 15), so
d ≥ c√(nk) (Proposition 16); the inverse question that would bring in arithmetic without Price.
Section 7: what this suggests for Erdős–Fishburn (a proof without Price contains Erdős's distinct-distances conjecture;
homogeneity Conjecture 17, and why profiles alone do not force the lattice).

| file | what it is |
|---|---|
| `profiles.py` | all statistics of the note for the table's sets (rigid, d = 3..8, n ≥ 2d − 1), the best lattice sets and discs with R² ≤ 3000; output `profiles.log`, and `profiles.json` (profiles of the sets with g(d) points and of every set with a coincidence); about 30 seconds; needs the website checkout next to this repository, as `../shortest-distances/graphs.py` does |
| `disc_ratio.py` | Section 2: exact counts of Loeschian numbers up to 4·10^8 and the size at which d/n = 1/10; output `disc_ratio.log` (seconds) |
| `covers.py` | Section 5: the general bounds checked on the 13 sets with g(d) points, d ≤ 8, including least vertex covers of unions of k distance graphs (Table 2); output `covers.log` (seconds; needs the website checkout) |
| `tables.py` | Section 6: two-point tables of the sets with g(d) points, the best lattice sets and discs (fill, mirror pairs, bisectors, longest line); output `tables.log` (seconds; needs the website checkout) |
| `figures.py` | Figures 1 and 2 (`fig-profiles.png`, `fig-seen.png`) |

Run: `pip install numpy scipy matplotlib`, then `python3 profiles.py > profiles.log`, `python3 disc_ratio.py > disc_ratio.log`, `python3 figures.py`.
