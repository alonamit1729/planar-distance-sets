# Eleven points, seven distances

Up to similarity there are exactly **2094** sets of 11 points in the plane with exactly seven distinct distances:

| sets | |
|---|---|
| 1815 | pieces of the triangular lattice, squared distances proportional to 1, 3, 4, 7, 9, 12, 13 |
| 57 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 13, 16 |
| 48 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 13, 19 |
| 18 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 12, 16 |
| 15 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 13, 21 |
| 2 + 2 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 12, 19 and 1, 3, 4, 7, 9, 12, 21 |
| 3 | pieces of the square lattice, 1, 2, 4, 5, 8, 9, 10 |
| 56 | the regular 15-gon minus four vertices |
| 16 | the regular 14-gon minus three vertices |
| 14 | the regular 13-gon with its centre, minus three vertices of the 13-gon |
| 29 | sets with squared distances in Q(√3) |
| 9 | the three 12-point sets of `../twelve` over Q(√6) and Q(√33), minus a point |
| 9 | sets over Q(√5) (four), Q(√2) (two) and the cubic field of the regular 9-gon (three) |
| 1 | two regular pentagons on one circle, turned by 12° against each other, with the centre |

All are rigid: there is no continuous family. They are listed in `result.json` (ratios of the squared distances, as a rational, or as a
minimal polynomial with the index of the root; the matrix of distance ranks; and which run found the set). The table's cell (11,7) had 2085 of
them, from a search inside known point sets; the nine over Q(√6) and Q(√33) are the ones it missed
(`../../../affinemess-website/tools/fixed-distances/d7/add11.py` has closed forms).

This is a computer-assisted proof. It rests on the certified lists of patterns `../certificates/L5.json` to `L7.json`, on the solutions of the
seven-point patterns in `../thirteen` (Singular), on PARI and FLINT, on SAT solvers (CaDiCaL, repeated with Glucose), and on the programs here, in
`../twelve` and in `../thirteen`. Dot, a ChatGPT agent, audited parts of the shared program (`../thirteen/README.md`);
nobody else has checked it.

## The reduction

Let X have 11 points and at most seven distances, and let m be the number of points on its diameters. Lemma numbers are those of
`../paper/seven-distances.pdf`. An independent set I of the diameter graph together with the points off it is a set A with at most six
distances, and |A| = 11 - m + |I|.

* If the diameter graph is not a single cycle, |A| >= 11 - floor(m/2) (Lemma 8), which is at least 7 for m <= 9.
* If it is a single cycle (m is odd), |A| = 11 - (m+1)/2, which is at least 7 for m <= 7.
* Left over: **m = 11**; **m = 10**, when no six of the ten points are independent; and **m = 9 with a 9-cycle**.

If |A| >= 7, then X contains seven points, not all on a line, with at most six distances. For |A| >= 8 this is so because n collinear points have
at least n - 1 distances, so A is not collinear. If |A| = 7 then m >= 7 and I has at least three points in strictly convex position.

**The three cases left over** (`convex.py`). If some seven points of X, not all on a line, have at most six distances we are back in the main case.
So let every seven non-collinear points determine all seven distances. The m points on diameters are in strictly convex position and every two
diameters meet (Lemma 8). Up to rotation and reflection this leaves 99 diameter graphs for m = 11, 22 for m = 10, and the 9-cycle. For each,
the ranks 1 to 7 of the distances are found with a propositional formula, with the conditions (A), (B), (C) of `../twelve/README.md`, the diameters
given, and all seven ranks present in every seven points. Each rank pattern is solved with Singular, and each realisation is extended by
11 - m points that add no distance.

| m | diameter graphs | rank patterns | with a realisation | |
|---|---|---|---|---|
| 11 | 99 | 4 | 4 | subsets of the regular 15-gon |
| 10 | 22 | 185 | 9, and 2 with a curve | |
| 9 | 1 | 239 | 0 | |

**The curve** ([`two-pentagons.pdf`](two-pentagons.pdf)). The two patterns with a curve of solutions are the same family of ten-point sets: two regular pentagons on one
circle, turned against each other by any angle. One point can be added without a new distance only at isolated angles: at 12° the centre, and at 24° a point of
the circle (a subset of the regular 15-gon). So the family does not carry over to eleven points. The note proves all this by hand; the proof that no other point can be
added is due to Dot, a ChatGPT agent. `pentagons.py` finds the same independently, by a search over Q(√5) with the angle symbolic.

Together these cases give 41 sets, of which 11 are not found by the main case.

So every other X contains seven non-collinear points K with at most six distances, and K has one of the 4667 patterns of L7.

## Adding four points

This is the computation of `../thirteen/README.md` with four points to add instead of six; the ways a new point can be attached to K depend only on K and
on the budget 7 - |distances of K|, not on the number of points. The same programs are used, with the number changed:

* `rigid.py`: the 4607 patterns with finitely many solutions (`../thirteen/solutions7.json`), 8038 realisations;
* `families.py`: the 58 patterns with a curve of solutions over Q (59 curves), first with the parameter symbolic (`sym`), then at each of the
  17461 special values (`ext`);
* `number_field_families.py`: the patterns 417 and 715, whose curves are over Q(√5) and the cubic field of the regular heptagon, and the regular heptagon
  with a point sliding on an axis (three more points to add);
* `hexagon_slide.py`: the regular hexagon with its centre and a point sliding on a common bisector (three more points).

On no curve do four candidates fit together for every value of the parameter ("flexible 0" in the logs), so no 11-point set moves in a family.

## Checks

* All 2085 sets of the table's earlier list, which came from an unrelated search inside known point sets, are found (`collate.py`).
* Every 11-point subset of the 957 twelve-point sets of `../twelve` is found (2119 sets, some with fewer than seven distances).
* The run also finds the sets with fewer distances: 64 with six and four with five, the exact counts of the table's cells (11,6) and (11,5).
* A direct search by distances alone gives the same sets for each of the eight lists of integer squared distances above.
* The regular 15-, 14- and 13-gon rows agree with the number of ways to choose 4, 3 and 3 vertices up to symmetry (56, 16, 14).
* `hits11.py`: recomputes all choices with candidates outside the field of K, for all 4607 patterns, exactly or with certified intervals
  (`../thirteen/certified_extensions.py`). The only ones that survive are over Q(√3): the regular 12-gon with its
  centre, minus two points, which has six distances.
* `python3 -m unittest test_certified_extensions`: tests of the exact arithmetic, the intervals, and the two cases that the first version of the program
  treated without proof.
* Dot, a ChatGPT agent, audited the steps with candidates outside the field of K and the reduction mod p, and proposed the exact arithmetic now used
  (`../thirteen/README.md`).
* The cases m = 11 and m = 9 were also run without fixing the diameter graph (m = 11) or without the simplification of the clauses (m = 9), with the same 4
  and 239 patterns.
* `python3 convex.py test`: the formula accepts 2643 subsets of 9 to 11 vertices of the regular 11- to 15-gon, as it must.
* `python3 pentagons.py check`: a numerical search over the angle of the two pentagons finds the same two sets.
* `python3 pentagons.py cases`: the table of 21 cases in `two-pentagons.pdf`, in exact arithmetic.

`collate.log`, `convex.log`, `pentagons.log`, `hits11.log`, `sym.log` and `number_field_families.log` have the output; `convex.jsonl` has the rank patterns.

## Running it

SymPy, NumPy, gmpy2, python-flint, cypari2, python-sat, and Singular 4.3 or later. About an hour and a half on four cores.

    python3 rigid.py 4                                        # writes rigid.jsonl (not kept)
    python3 families.py sym 4 && python3 families.py ext 4    # writes facs.json, mem.jsonl (not kept)
    for f in r7 417 715; do python3 number_field_families.py $f; done
    python3 hexagon_slide.py && python3 hits11.py
    python3 convex.py 4 && python3 pentagons.py               # delete convex.jsonl first to repeat the search
    python3 collate.py                                        # reads the table's list from ../../../affinemess-website
