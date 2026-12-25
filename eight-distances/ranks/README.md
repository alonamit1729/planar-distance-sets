# Eight distances: fifteen, sixteen and seventeen points

All planar sets with exactly eight distances, up to similarity: **27** with 17 points, **137** with 16 points and **572** with 15 points. The proof is in
[`smaller-sets.pdf`](smaller-sets.pdf) (source `smaller-sets.tex`). It is computer-assisted, rests on the 11-point list in
[`../../seven-distances/eleven`](../../seven-distances/eleven), and has not been refereed.

| points | sets | |
|---|---|---|
| 17 | 26 | triangular lattice, squared distances 1, 3, 4, 7, 9, 12, 13, 16 |
| | 1 | the regular 17-gon |
| 16 | 127 + 6 + 1 | triangular lattice, 1, 3, 4, 7, 9, 12, 13 and 16, 19 or 21 |
| | 3 | the regular 16-gon, the regular 17-gon minus a vertex, the regular 15-gon with its centre |
| 15 | 487 + 63 + 11 | triangular lattice, 1, 3, 4, 7, 9, 12, 13 and 16, 19 or 21 |
| | 11 | the regular 14-gon with its centre, the 15-gon with its centre minus a vertex, the 16-gon minus a vertex, the 17-gon minus two vertices (8 ways) |

### 14 points: a lower bound

`sets-14.json` has **1906** sets of 14 points with exactly eight distances. The list is not known to be complete.

| sets | |
|---|---|
| 1425 + 363 + 76 + 1 | triangular lattice, squared distances 1, 3, 4, 7, 9, 12, 13 and 16, 19, 21 or 25 |
| 1 | square lattice, squared distances 1, 2, 4, 5, 8, 9, 10, 13 |
| 40 | the 14-gon with its centre minus a vertex, the 15-gon with its centre minus two vertices (7), the 16-gon minus two (8), the 17-gon minus three (24) |

All sets that contain 11 points with at most seven distances are in it (`extend.py 11 14`; `check_numeric.py 11 14` agrees), and so are the pieces of the 16- and
17-gon. In any other set no three points meet all pairs at one distance. If no four points meet all diameters, the set has at least 9 points on
diameters, and those points have one of the patterns in `ranks-9` to `ranks-15`. The diameter graphs that four points cover are new: `search.py P cover4 m`. For
m = 11 to 14 points on diameters they leave 16 patterns, and for m = 7 there are 3297 (113 up to symmetry and renumbering). Not done: m = 8, 9, 10 with a cover of four points, solving these patterns, and
adding points to the patterns of `ranks-9` and `ranks-10` for 14 points. For m = 7
all 113 patterns are solved in seconds each if all Gram minors are used and the Groebner basis comes before the saturation (`survey.py`, `survey-7.jsonl`): 30 have finitely
many realisations, 82 have curves, one has none. None of the 68 curve components whose genus was computed (of 109) is rational, so the parametrisations used for 13 and 15 points
do not apply. Adding points along such curves needs a new program. Another way may be the 7-point sets with at most six distances
(`../../seven-distances/thirteen`), extended by seven points.

## Files

| | |
|---|---|
| `../extensions/extend.py 11 N` | every N-point set that contains 11 points with at most 7 distances (`extend-11-N.json`, `.log`) |
| `ranks.cpp`, `gramtable.py` | the exact search for rank patterns of points on diameters (needs FLINT) |
| `search.py` | runs it on all diameter graphs with cover number at least 5, and writes `ranks-m.jsonl.gz` (`search.log`) |
| `leaves.py` | the surviving patterns: each is a piece of a regular polygon, and only the missing vertices can be added |
| `fifteen_points.py`, `families.py`, `nine.py` | 15 points with 10 or 9 of them on diameters: solve the patterns and add 5 or 6 points (need Singular; logs beside them) |
| `control.py` | the polygon pieces that the search must find are exactly the ones it finds |
| `lists.py` | puts the lists together: `sets-15.json`, `sets-16.json`, `sets-17.json`, and the partial `sets-14.json` |
| `exact_classes.py` | the similarity classes of the extension step, checked with exact ratios |
| `direct.py`, `../extensions/check_numeric.py 11 N` | separate checks of the extension step |

`sets-N.json` has for each set the ratios of its squared distances (rounded), the matrix of distance ranks (upper triangle, row by row), and a description.

## Running

    python3 ../extensions/extend.py 11 17        # and 16, 15: 2, 4 and 12 minutes
    python3 search.py 4 15 14 13 12 11 10 9           # gunzip the results first to resume
    python3 leaves.py 11 12 13 14 15 && python3 control.py 11 12 13 14 15
    python3 fifteen_points.py 4 10 && for f in circle mirror diagonal; do python3 families.py $f; done; python3 nine.py 4    # 15 minutes
    python3 lists.py 17                          # and 16, 15
