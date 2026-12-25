# Twelve points, seven distances

Up to similarity there are exactly **957** sets of 12 points in the plane with exactly seven distinct distances:

| sets | |
|---|---|
| 894 | pieces of the triangular lattice, squared distances proportional to 1, 3, 4, 7, 9, 12, 13 |
| 10 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 13, 16 |
| 7 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 13, 19 |
| 4 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 12, 16 |
| 2 | pieces of the triangular lattice, 1, 3, 4, 7, 9, 13, 21 |
| 1 | piece of the square lattice, 1, 2, 4, 5, 8, 9, 10 |
| 19 | the regular 15-gon minus three vertices |
| 7 | the regular 14-gon minus two vertices |
| 6 | the regular 13-gon with its centre, minus two vertices of the 13-gon |
| 4 | subsets of the sums of two twelfth roots of unity, squared distances in Q(√3) |
| 2 | sets with three-fold symmetry, squared distances in Q(√6) |
| 1 | set with three-fold symmetry, squared distances in Q(√33) |

All are rigid: there is no continuous family. They are listed in `result.json` (ratios of the squared distances, as a rational, or as a
minimal polynomial with the index of the root; the matrix of distance ranks; and which run found the set). The table's cell (12,7) had 954 of
them, from a search inside known point sets; those of the last two rows, over Q(√6) and Q(√33), are the three it missed. One of the two over Q(√6): an
equilateral triangle of side √2 and, from each vertex, three unit steps outwards 60° apart. `../../../affinemess-website/tools/fixed-distances/d7/add12.py` has
closed forms for all three.

This is a computer-assisted proof. It rests on the certified lists of patterns `../certificates/L5.json` to `L7.json`, on the solutions of the
seven-point patterns in `../thirteen` (Singular), on PARI and FLINT, on SAT solvers (CaDiCaL, repeated with Glucose), and on the programs here and
in `../thirteen`. Dot, a ChatGPT agent, audited parts of the shared program (`../thirteen/README.md`);
nobody else has checked it.

## The reduction

Let X have 12 points and at most seven distances, and let m be the number of points on its diameters. Lemma numbers are those of
`../paper/seven-distances.pdf`. An independent set I of the diameter graph together with the points off it is a set A with at most six
distances.

* If the diameter graph is not a single cycle and m <= 11, |A| >= 12 - floor(m/2) >= 7 (Lemma 8).
* If it is a single cycle with m <= 9 (m is odd), |A| = 12 - (m+1)/2 >= 7.
* Left over: **m = 12**, and **m = 11 with an 11-cycle**. Here only six points are guaranteed.

In the first two cases X contains seven points, not all on a line, with at most six distances. If |A| >= 8 this is so because n collinear
points have at least n - 1 distances, so A is not collinear. If |A| = 7 then m >= 9 and I has at least four points in strictly convex position.

**The two cases left over** (`convex.py`). The points on diameters are in strictly convex position (Lemma 8), so there are twelve, or eleven, points
in convex position with at most seven distances. If some seven of them have at most six distances we are back in the main case. Otherwise every seven
of them determine all seven distances. The program writes this as a propositional formula in the *ranks* 1 to 7 of the distances of the pairs, with these
conditions, all of which hold for points in strictly convex position:

* (A) if x, w1, w2, y are in convex order and |x w2| <= |y w2|, then |x w1| < |y w1| (the bisector of xy crosses the arc from x to y once);
* (B) in a convex quadrilateral the two diagonals together are longer than two opposite sides together, so they are not dominated by them;
* (C) any five or six points with at most six distances have a pattern in L5 or L6;
* (D) every point is on a diameter (m = 12), or the diameters are exactly p_y p_(y+5) (the 11-cycle; Step 1 of the proof of Lemma 11, with 11 for 13).

For the 11-cycle the formula has no solution. For m = 12 it has two solutions up to rotation and reflection. In both, the rank of a pair is the smaller sum of
the side ranks along its two arcs (`arc_rule`), and this puts the points on a circle by a short geometric argument (*The largest planar eight-distance set*, Proposition 7). Solved with Singular, each has exactly one
realisation with its order of lengths: the regular 14-gon minus two opposite vertices, and the regular 15-gon minus the vertices of an equilateral
triangle. In these two sets every seven points do determine seven distances, so the main case cannot find them; they are added by hand.

So every other X contains seven non-collinear points K with at most six distances, and K has one of the 4667 patterns of L7.

## Adding five points

This is the computation of `../thirteen/README.md` with five points to add instead of six; the ways a new point can be attached to K depend only on K and
on the budget 7 - |distances of K|, not on the number of points. The same programs are used, with the number changed:

* `rigid.py`: the 4607 patterns with finitely many solutions (`../thirteen/solutions7.json`), 8038 realisations;
* `families.py`: the 58 patterns with a curve of solutions over Q (59 curves), first with the parameter symbolic (`sym`), then at each of the
  17456 special values (`ext`);
* `number_field_families.py`: the patterns 417 and 715, whose curves are over Q(√5) and the cubic field of the regular heptagon, and the regular heptagon
  with a point sliding on an axis (four more points to add);
* `hexagon_slide.py`: the regular hexagon with its centre and a point sliding on a common bisector (four more points).

On no curve do five candidates fit together for every value of the parameter ("flexible 0" in the logs), so no 12-point set moves in a family.

## Checks

* All 954 sets of the table's earlier list, which came from an unrelated search inside known point sets, are found (`collate.py`).
* Every 12-point subset of the 330 thirteen-point sets of `../thirteen` is found (941 sets, some with fewer than seven distances).
* A direct search by distances alone gives the same sets for each of the six lists of integer squared distances above.
* The run also finds the sets with fewer distances: 14 with six and one with five, as in the table's cells (12,6) and (12,5).
* `hits12.py`: recomputes all choices with candidates outside the field of K, for all 4607 patterns, exactly or with certified intervals
  (`../thirteen/certified_extensions.py`). The only ones that survive are over Q(√3): the regular 12-gon with its centre, minus a vertex, which has six distances.
* `python3 convex.py test`: the conditions (A), (B), (C) hold for the regular 11- and 12-gon, all 12-point subsets of the regular 13-, 14- and 15-gon, and
  3000 random convex pieces of the triangular and square lattices.
* The three new sets were rebuilt from closed forms, and their seven squared distances compared exactly with SymPy (`add12.py`, named above).

`collate.log`, `convex.log`, `hits12.log`, `sym.log` and `number_field_families.log` have the output.

## Running it

SymPy, gmpy2, python-flint, cypari2, python-sat, and Singular 4.3 or later. About 40 minutes on four cores.

    python3 convex.py                                         # 3 minutes
    python3 rigid.py 4                                        # writes rigid.jsonl (90 MB, not kept)
    python3 families.py sym 4 && python3 families.py ext 4    # writes facs.json, mem.jsonl (not kept)
    for f in r7 417 715; do python3 number_field_families.py $f; done
    python3 hexagon_slide.py && python3 hits12.py
    python3 collate.py                                        # reads the table's list from ../../../affinemess-website
