# Six points, seven distances: the cell (6,7)

The complete list of planar six-point sets with exactly seven distinct distances, up to similarity: the cell (6,7) of the
[Fixed Distances table](https://affinemess.com/#applets/fixed-distances/n6d7). Until now the table showed lower bounds
only for this cell.

**Result** (`result.json`):

* **1,653,764 rigid sets** (isolated up to similarity), listed in `rigid6_7.txt.gz` (see "Files" below). Until 29 December 2026 the
  file on the release `g7-six-points-v1` listed 1,653,788: it also held the 24 sets in `data/removed-from-v1.txt`,
  which lie on families (step 7). The release now holds the corrected file (checksum in `SHA256SUMS`).
* **9,093 patterns carrying continuous families**: 8,933 with curves only, 160 with 2-parameter families. `families6_7.txt.gz`
  gives one real configuration of the largest family of each.
* 67 further patterns have positive-dimensional complex solutions but no real configuration on them. Eight of them
  have rigid sets on separate zero-dimensional components (counted above).
* No collinear set is rigid. Any collinear set bends into a circular arc with the same pattern (put the points on a large
  circle at the same arc lengths), so it always lies on a family.

## Method

A *pattern* splits the 15 pairs of six points into seven classes (pairs at equal distance). There are 579,529 patterns
up to relabelling the points (`enum.c`). For each one, the unknowns are the squared distances s1..s6 of classes 1..6,
with class 0 scaled to 1. The equations are the 3×3 minors of the 5×5 matrix C_ij = s_0i + s_0j − s_ij (rank ≤ 2: the
points lie in a plane). A real solution is a configuration when C is positive semidefinite and the seven values are
distinct and non-zero.

1. **Direct solve, all patterns** (`solve6.py`, run on AWS with `run_all.sh`). msolve isolates the real solutions. The
   inequation "values distinct and non-zero" is imposed by three Rabinowitsch variables t0, t1, t2, each inverting the
   product of a third of the 27 factors s_c, s_c − 1, s_a − s_b. This split makes msolve about 100 times faster than one
   variable. Outcome: 155,404 patterns with no solution, 414,965 with finitely many, and 9,160 positive-dimensional
   (after the reruns below).
2. **Positive-dimensional patterns** (`curves6.py`, and `curves7.py` for the 336 where the first was too slow or ran out of
   memory). The solution set is split into components by generic projection: eliminate to d+1 random linear
   coordinates, factor, and saturate. `curves7.py` starts from the minors alone, without the t's: their Gröbner basis
   takes 0.01 s where the t-version needed over 15 GB. It then drops every component on which one of the 27 factors
   vanishes identically. On 50 patterns that `curves6.py` had solved, the two give the same components and rigid points.
   For each component, the scripts record real configurations found on 40 random slices, its singular points, and its
   collinear points. The zero-dimensional part left over gives the rigid sets in these patterns.
3. **Hidden rigid sets on families.** A rigid set can also sit at an isolated real point of a curve or surface. Such a
   point is singular.
   * Curves: all 348 real singular configurations (`acnode.py`) lie on a real branch. Slices 10⁻⁷ away find real points
     within 10⁻⁷ of each.
   * Surfaces (`surfaces.py`, 160 patterns). Let X be a surface. Its singular locus lies in the curve
     C = X ∩ {∇g(As) = 0} for two generic projections g of X to 3-space, since a generic projection is a local isomorphism
     wherever its image is smooth. An isolated real point of X is isolated in C as well, so it is a singular point of C or
     an isolated point of C. Those candidates are found exactly, through a plane projection of C. Each real candidate is
     tested by slicing X near it. All 1,842 candidates lie on real sheets of X. Only one was not resolved this way, the
     collinear set {−4, −1, 0, 1, 2, 5}. The test can miss a thin real region, and here it did: the arc argument above
     shows that set is not rigid, and the arc points lie on X (checked). A large slice distance is never taken as proof
     that a point is isolated.
4. **Components without a sampled real point.** 136 components showed no real configuration on 40 random slices.
   `degenerate.py` finds that most of them lie inside a hyperplane s_c = 0, s_c = 1 or s_a = s_b, by comparing the
   dimension and degree of V(P + f) with V(P). curves7.py tests whether f lies in the ideal, which misses non-reduced
   components (the nine 3-dimensional ones are such). For the rest, all curves, `realcheck.py` sweeps a generic linear
   form l along the curve. Its breakpoints are the critical points of l, the singular points, the points with a degenerate
   value and the points of Gram rank ≤ 1. One slice per interval between breakpoints meets every real arc. In 67
   patterns these components carry no real configuration, and in the other 35 the sweep only adds points to families already found.
5. **Exact extension** (`extension/`, independent code). Every set containing five points with at most four distances is
   one of the complete (5,2), (5,3) or (5,4) sets plus a point. Adding the point in exact arithmetic gives 141,088 rigid
   sets and 2,806 family patterns.
6. **Counting by similarity class** (`recount.py`, `collate.py`). The first run wrote each configuration as its sorted
   values. That merges two non-similar sets of one pattern when they have the same distances in a different arrangement.
   `recount.py` finds every valid assignment of the values to the classes. This adds 1,238 sets in 1,021 patterns, and
   rerunning those 1,021 patterns with the fixed solver gives the same numbers.
7. **Rigid sets of the positive-dimensional patterns** (`rigid7.py`). `curves6.py` also wrote the rigid points of these
   patterns as sorted values, and `collate.py` rebuilt each set by trying every assignment of the values to the classes
   that fits in the plane. In 16 patterns a second assignment also fits but lies on a family, so 24 sets that move were
   listed as rigid (found by ChatGPT's audit, below). `rigid7.py` recomputes the isolated part of these 1,532 patterns
   (the positive-dimensional components saturated away, the rest solved by msolve) and keeps each value on its class
   (`data/rigid7.jsonl.gz`, 5 minutes on 4 cores). Its sorted values are the same as before in every pattern; only the
   24 sets drop out. The families are unchanged: each of the 16 patterns already had one.

## Checks

* The extension (5) and the direct solve (1–7) agree set for set on everything over the (5,≤4) bases: 141,088 rigid
  sets, and every family pattern. (Before step 7 the list held three more sets over these bases, of the 24 above; the
  earlier comparison had used a recount of those patterns, not the list itself.)
* ChatGPT (OpenAI), asked by Alon to audit the list, found that a set listed as rigid in pattern 000121234505605 moves,
  while another set with the same seven distances is rigid. That led to step 7. A floating-point check of all 2,692
  sets that the list then had in the positive-dimensional patterns agrees: 24 move, and the 46 others whose Jacobian
  drops rank showed no motion; `rigid7.py` proves the latter isolated.
* ChatGPT's full audit (report of 27 December 2026) covers the 9,160 positive-dimensional patterns. In exact
  arithmetic and independently of our code, it proves that every real point on a positive-dimensional component moves,
  that these patterns hold exactly 2,668 rigid sets (the same as step 7, set for set, edge labelling included), and
  that the 24 sets move. It also recounts the 579,529 patterns and solves the 2,681 patterns with an identically zero
  minor on its own: outside the 9,160 they hold 2,084 rigid sets in 927 patterns, the same counts as our list. It does
  not check the other rigid sets or which patterns are positive-dimensional; the next item does. It found one wrong count, now fixed in `collate.py`: 1,591 patterns (not
  1,599) have both a real family and rigid sets, since eight of the 67 above have rigid sets but no real family.
  Rerunning `collate.py` gives the same list, line for line.
* Exact check of all other patterns (30 December 2026, `exact/`). ChatGPT's certificate method, which uses neither msolve nor floating point, was
  run on all 570,369 patterns outside the 9,160. It finds 1,651,096 rigid sets, one to one with our list, and proves that none of these patterns
  has a family. Five printed values have their 14th digit rounded the wrong way (`exact/result/rounding.txt`); no set or count is affected.
* All 98,615 rigid sets and all 5,488 family patterns of the table's earlier lower-bound list are found. The dimensions
  agree except for eight patterns. On five the list had a curve where there is also a 2-parameter family. On three
  (120113241460035, 111140431342065, 002332014541165 in the list's point order) it had a 2-parameter family measured
  numerically, but there are only curves: in coordinates with two points fixed and every class value distinct and
  non-zero (saturated in Singular), each has dimension 1. The Jacobian drops rank along these curves, which misled
  the numerical measurement.
* Two bugs in the first direct run were found by these comparisons and fixed before the counts above:
  * An identically zero minor was divided by its content (0/0) and passed to msolve as `nan`, which made msolve report
    no solutions. This hit 2,681 patterns, all of which were rerun.
  * The output merging described in step 5.
  The code behind the earlier table cells (`g7fin/gen/realize.py`) has neither bug.

## Files

| file | what |
|---|---|
| `enum.c` | the 579,529 patterns, and for each the fewest classes met by five of its points |
| `solve6.py`, `run_all.sh` | direct solve of every pattern (AWS run: 268 core-hours) |
| `curves6.py`, `curves7.py`, `retry_*.sh` | positive-dimensional patterns |
| `recount.py`, `collate.py` | similarity classes; the final counts and the list |
| `acnode.py`, `surfaces.py` | hidden isolated points on curves and surfaces |
| `rigid7.py`, `data/rigid7.jsonl.gz` | the rigid sets of the positive-dimensional patterns, values in class order |
| `data/removed-from-v1.txt` | the 24 sets that the release's first `rigid6_7.txt.gz` listed but that lie on families |
| `degenerate.py`, `realcheck.py` | components with no sampled real point |
| `extension/` | the exact extension of the (5,≤4) lists, with its own README |
| `exact/` | a second, exact computation of all patterns outside the 9,160 (it confirms the list), with its own README |
| `data/rerun-zero-minors.jsonl.gz` | `solve6.py` (fixed) on the 2,681 patterns with a zero minor |
| `data/recount.jsonl.gz` | `recount.py` output |
| `data/six-points-curves.jsonl.gz`, `data/curves-zero-minors.jsonl.gz`, `data/hard.jsonl.gz` | curve and surface components |
| `data/acnode.jsonl`, `data/surfaces.jsonl.gz` | the hidden-point checks (3 surfaces with `NPROJ=3`, see `surfaces.py`) |
| `data/degenerate.jsonl`, `data/realcheck.jsonl` | the components with no sampled real point |
| `result.json` | counts |
| `families6_7.txt.gz`, `families.py` | one real configuration for each of the 9,093 patterns with a family (format at the top of the file) |
| release `g7-six-points-v1` | `six-points-solutions.jsonl.gz` (AWS run, 86 MB) and `rigid6_7.txt.gz` (the list, 78 MB), with `SHA256SUMS`; `six67-check.tar` (the certificates of `exact/`, 63 MB, checksum in `exact/result/SHA256SUMS`) |

`rigid6_7.txt.gz` has one rigid set per line, with three fields:
* its pattern, as in `solve6.py`;
* the seven squared distances divided by the largest, in increasing order;
* where needed to tell sets apart, the labelling of the edges by value rank, made least under relabelling the points
  (`-` otherwise).

To rebuild the counts: put the release files and `data/` in one folder and run `python3 collate.py <folder>`.

Every rigid set and the split into finite and positive-dimensional patterns are now checked by exact computations written by ChatGPT (OpenAI): the
audit of the 9,160 positive-dimensional patterns, and `exact/` for all others. See Checks.
