# Thirteen points, seven distances: how long would the classification take?

**Superseded:** the classification has since been carried out, see [`..`](..). This is the measurement made before it, not a proof. It asks whether the method of [`../../fourteen`](../../fourteen) settles the cell (13,7) of the
fixed-distances table (now: at least 330 rigid sets), and at what cost. CPU times are for one core, with gmpy2 installed.

## The reduction (checked)

Let X have 13 points and at most seven distances, m points on its diameters. By Lemma 8 of the paper, an independent set of the
diameter graph together with the points off it has at most six distances and

* at least 13 - floor(m/2) >= 7 points if the diameter graph is not a single cycle (m <= 13);
* 13 - (m+1)/2 >= 7 points if it is a single cycle with m <= 11.

If it is a 13-cycle, X is the regular 13-gon (Lemma 11), which has six distances. So every 13-point set with exactly seven
distances contains seven points with at most six, i.e. one of the 4667 patterns of `../../certificates/L7.json`.

## The seven-point sets with a free parameter

60 patterns (9 with five distances, 51 with six) have a curve of solutions, 61 curves in all. `famsol.json` has the prime ideals
(Singular, all 3x3 Gram minors, saturated). **Every curve has genus 0.**

| patterns | curve |
|---|---|
| 52 | a conic with a rational point (28 ellipses, 24 parabolas in the squared lengths), as at n = 14 |
| 4307, 4631 | a line |
| 4408 | a line and a rational quintic |
| 567, 502 | a rational quartic with a smooth rational point |
| 4516 | a rational quintic with a smooth rational point |
| 417 | two conjugate rational curves over Q(sqrt 5) |
| 715 | three conjugate rational curves over a cubic field |

`parametrise` in `fourteen.py` handles the 52 conics. The other eight need their own parametrisation, and 417 and 715 need the
symbolic step over a number field.

## What `fourteen.py` lacks at n = 7

* *One old distance* (cores with 3 or 4 distances): y on a common bisector and on one old circle. Added in `ext7.py`.
* *No old distance* (only the regular heptagon and the hexagon with its centre): y slides on a symmetry axis. Then the eight points
  already have seven distances, so this is a one-parameter family with nothing left to spend. `slide.py` runs it for the hexagon
  (18 s). The heptagon needs the same over a cubic field and has not been run.
* *Parallel bisectors with s symbolic* (`fourteen.py` asserts they do not occur; they do in family 349): added in `sv.py`. Six points
  irrational over Q(s) then work for every s; combining them with the others is **not** done yet.

## Timings

| part | sample | measured | extrapolated |
|---|---|---|---|
| solving the patterns (`solve7.py`) | 400 of 4571 | 161 s on 4 cores | 2 h |
| rigid sets, 5 or 6 distances (`ext_s.py`) | 400 of 4571 patterns | 0.9 s a pattern, worst 15 s | 1.1 h |
| rigid sets, 4 distances (`ext7.py low`) | all 34 patterns | 4 min | 4 min |
| heptagon, hexagon with centre, isolated candidates (`d3b.py`, floating point) | both | 5 s | |
| families with six distances (`famtime2.py`) | 10 of 51 | 3 to 23 min each, mean 12 | 10 h |
| families with five distances | all 9 | five: 0.5 to 3 h each, mean 1.1; four (693, 750, 1672, 3746) did not finish the symbolic step in 15 min | 10 h or more |

For a family the symbolic step was run in full and five of its special values (about 150 to 370) were extended; the time for
the rest is extrapolated from those five.

**Total: about 24 CPU hours, so six hours on four cores**, if the eight families that are not conics and the four slow ones behave
like the others. The spread of the samples makes 18 to 40 CPU hours plausible. The
four slow symbolic steps are the one part with no measured upper bound.

## What the sample found

The rigid sets sampled (the 400 patterns and all with four distances) already give 322 different 13-point sets with exactly
seven distances: 320 with squared distances proportional to 1, 3, 4, 7, 9, 12, 13, one with 1, 3, 4, 7, 9, 12, 16, and the regular
13-gon with its centre minus a vertex. The table has the same numbers for these three kinds. Its other eight are the regular 14-gon minus
a vertex and the seven sets "regular 15-gon minus two vertices". No set outside the table turned up. Three of
the 15 families sampled in full (104, 349, 738) gave 13-point sets, all with squared distances 1, 3, 4, 7, 9, 12, 13. No choice involving an irrational
point survived.

## Running it

Needs SymPy, gmpy2 and Singular 4.3 or later (`sat` returning an ideal). From this folder:

    python3 solve7.py s400.json s400sol.json && python3 ext_s.py s400sol.json out.jsonl 4 900 && python3 summ.py out.jsonl
    python3 famtime2.py 4 900 5 fam.jsonl 350 3497 545 1906 2675 3052 738 149 982 74      # and the nine: 1 104 349 583 693 750 1672 3702 3746
