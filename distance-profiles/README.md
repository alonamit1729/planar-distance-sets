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
from symmetries in discs and in every set with g(d) points (Observations 6, 7). Section 5: what this suggests for
Erdős–Fishburn (a homogeneity conjecture, and why profiles alone do not force the lattice).

| file | what it is |
|---|---|
| `profiles.py` | all statistics of the note for the table's sets (rigid, d = 3..8, n ≥ 2d − 1), the best lattice sets and discs with R² ≤ 3000; output `profiles.log`, and `profiles.json` (profiles of the sets with g(d) points and of every set with a coincidence); about 30 seconds; needs the website checkout next to this repository, as `../shortest-distances/graphs.py` does |
| `disc_ratio.py` | Section 2: exact counts of Loeschian numbers up to 4·10^8 and the size at which d/n = 1/10; output `disc_ratio.log` (seconds) |
| `figures.py` | Figures 1 and 2 (`fig-profiles.png`, `fig-seen.png`) |

Run: `pip install numpy scipy matplotlib`, then `python3 profiles.py > profiles.log`, `python3 disc_ratio.py > disc_ratio.log`, `python3 figures.py`.
