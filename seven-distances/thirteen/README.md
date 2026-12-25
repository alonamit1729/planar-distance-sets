# Thirteen points, seven distances

Up to similarity there are exactly **330** sets of 13 points in the plane with exactly seven distinct distances:

| sets | |
|---|---|
| 320 | pieces of the triangular lattice, squared distances proportional to 1, 3, 4, 7, 9, 12, 13 |
| 1 | piece of the triangular lattice, squared distances proportional to 1, 3, 4, 7, 9, 12, 16 |
| 7 | the regular 15-gon minus two vertices |
| 1 | the regular 14-gon minus a vertex |
| 1 | the regular 13-gon with its centre, minus a vertex of the 13-gon |

All are rigid: there is no continuous family. They are listed in `result.json` (ratios of the squared distances, as a rational or as a
minimal polynomial with the index of the root; the matrix of distance ranks; and which run found the set). The three 13-point sets with six
distances also turn up: the regular 13-gon, the regular 12-gon with its centre, and a lattice piece.

This is a computer-assisted proof. It rests on the certified list of patterns `../certificates/L7.json`, on Singular (primary decomposition),
PARI and FLINT, and on the programs here. Dot, a ChatGPT agent, audited parts of it (below);
nobody else has checked it.

## The reduction

Let X have 13 points and at most seven distances, and let m be the number of points on its diameters. Lemma numbers are those of
`../paper/seven-distances.pdf`. An independent set I of the diameter graph together with the points off it is a set A with at most six
distances.

* If the diameter graph is not a single cycle, |A| >= 13 - floor(m/2) >= 7 (Lemma 8).
* If it is a single cycle with m <= 11, |A| = 13 - (m+1)/2 >= 7.
* If it is a 13-cycle, X is the regular 13-gon (Lemma 11), which has only six distances.

A can be taken to contain seven points that are not collinear. If |A| >= 8, then A is not collinear, since n collinear points have at least n - 1
distances; so some seven of its points are not collinear. If |A| = 7, then m >= 11 and I has at least five points in strictly convex position.

So X contains seven non-collinear points K with at most six distances, and K has one of the 4667 patterns of L7.

## Seven points

`solve.py` solves every pattern: all 3x3 minors of the Gram matrix, saturated by the condition that the lengths are different and not zero, then
minimal primes. 4607 patterns have finitely many solutions (`solutions7.json`); 60 have a curve of them (`families7.json`). Up to similarity
the rigid sets number 2, 42, 508 and 7161 for 3, 4, 5 and 6 distances. The table's cells (7,3) to (7,6) have the same counts, obtained
there with a different solver (msolve).

## Adding six points

As in `../fourteen/README.md`, with n = 7 and a budget of b = 7 - |distances of K| new distances. A new point y whose new values each occur at
most twice has a set S of points of K at old distances. The cases with at least two points in S are those of the fourteen-point proof.
Two more occur here:

* **S is one point** (needs b >= 3). Of the six new distances at least 6 - b pairs are equal. If their bisectors do not meet in a point they are
  one line, and y is on that line and on an old circle about the point of S.
* **S is empty** (needs b = 4, so K is the regular heptagon or the regular hexagon with its centre). If y is not where two bisectors meet, it slides on a line
  that is the bisector of three pairs. K with y then has seven distances already, so it is a one-parameter family with budget 0 and five points to
  add, treated like the other families (`hexagon_slide.py`, `number_field_families.py r7`).

**Exact and fast** (`core.py`). The search runs modulo a 62-bit prime at which the number field of K has a root. Reduction is a ring homomorphism,
so equal distances stay equal, and a candidate or a choice of six with too many distances mod p has too many. What survives is recomputed exactly.
Candidates f +- h nv with h outside the field are compared exactly as pairs.

**Choices with a candidate outside the field of K** (`certified_extensions.py`). If K is rational, all coordinates are rational combinations of square
roots of squarefree integers, which are linearly independent over Q, so points and distances are compared exactly. Otherwise the distances are
enclosed in intervals with outward rounding; a choice is excluded only if no seven numbers meet all the intervals, and a choice that is
still undecided at 1024 bits stops the program with an error. None is. The only choices that survive are rational K with candidates over
Q(√3): subsets of the regular 12-gon with its centre, which has six distances.

**Points that reduce to a point of K.** A constructed point y may agree mod p with a point u of K without being equal to it. *Lemma.* Let D0 be the
set of the squared distances of K together with 0. If reduction mod p is injective on the differences D0 - D0 and y is constructed from linear equations
that stay independent mod p, then y = u mod p implies y = u. *Proof.* The equations say that y has equal distances to two points of K, or that
its squared distances to two points of K differ by a given r - s with r, s in D0. The squared distances of u to the points of K lie in D0. So u satisfies
the equations mod p, hence exactly, by injectivity; and their solution is unique. For a construction from three prescribed distances the same
holds with each distance. The program checks injectivity for every K, and compares exactly if it fails.

The exact arithmetic, the interval search and the lemma are due to Dot, a ChatGPT agent, who audited the program for eleven points. Before, choices outside
the field were compared as 50-digit decimals with a tolerance of 1e-9, and points agreeing mod p with a point of K were skipped without proof. All runs for
11, 12 and 13 points were repeated with the new program, and gave the same sets.

## The families

All 60 patterns have curves of genus 0, 61 curves in all. 52 are conics with a rational point, three are lines, four are rational curves of
degree 4 or 5, and two split into conics over Q(sqrt 5) (pattern 417) and over the cubic field of the regular heptagon (715). `params.py` and
`number_field_families.py` parametrise them and check the parametrisation against the prime ideal. The curves are smooth, so a
parametrisation misses at most the point at s = infinity, which is added when it is finite. `curves_check.py` checks that they are smooth and that the
parametrisations have degree one. It also checks that no polynomial loses its degree in the modular gcds of `sym.py` and `nf.py`, for 11, 12 and 13 points
(`curves_check.log`), so that a constant gcd modulo the prime does exclude a common root.

`sym.py` repeats the construction with s symbolic. It collects polynomials such that K(s0) can lie in a 13-point set only if s0 is a root of one of them
(or K(s0) degenerates). Candidates valid for every s are combined depth first, and every combination that is incompatible for general s contributes its own
polynomial. No six fit together for every s, so no 13-point set moves in a family. `families.py` then extends K(s0) at each of the 17450 values for the 58
patterns over Q; the other two patterns have 455 and 431 values.

## Checks

* The 330 sets are exactly the 330 in the table's cell (13,7), which came from an unrelated search inside known point sets (`collate.py`).
* A direct search for the sets with squared distances 1, 3, 4, 7, 9, 12, 13 gives the same 320 lattice sets.
* Every 13-point subset of the 81 fourteen-point lattice sets of `../fourteen` is found.
* `core.py` agrees with the slower program of `feasibility/` (`fourteen.py` adapted to seven points) on 94 patterns; `sym.py` gives the same special values as
  `fourteen.py` on the five families compared.

`collate.log` has the final output.

## Running it

SymPy, gmpy2, python-flint, cypari2, and Singular 4.3 or later. About an hour on four cores for `solve.py`, and about an hour for the rest. The first line is
optional, since its results are here (`solutions.json` would hold both files together).

    python3 solve.py
    python3 rigid.py 4 36000                       # writes rigid.jsonl (40 MB, not kept)
    python3 families.py sym && python3 families.py ext 4 36000
    for f in r7 417 715; do python3 number_field_families.py $f; done
    python3 hexagon_slide.py
    python3 collate.py                             # reads the table from ../../../affinemess-website
