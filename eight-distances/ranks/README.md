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

## Files

| | |
|---|---|
| `../extensions/extend.py 11 N` | every N-point set that contains 11 points with at most 7 distances (`extend-11-N.json`, `.log`) |
| `ranks.cpp`, `gramtable.py` | the exact search for rank patterns of points on diameters (needs FLINT) |
| `search.py` | runs it on all diameter graphs with cover number at least 5, and writes `ranks-m.jsonl.gz` (`search.log`) |
| `leaves.py` | the surviving patterns: each is a piece of a regular polygon, and only the missing vertices can be added |
| `fifteen_points.py`, `families.py`, `nine.py` | 15 points with 10 or 9 of them on diameters: solve the patterns and add 5 or 6 points (need Singular; logs beside them) |
| `control.py` | the polygon pieces that the search must find are exactly the ones it finds |
| `lists.py` | puts the lists together: `sets-15.json`, `sets-16.json`, `sets-17.json` |
| `exact_classes.py` | the similarity classes of the extension step, checked with exact ratios |
| `direct.py`, `../extensions/check_numeric.py 11 N` | separate checks of the extension step |

`sets-N.json` has for each set the ratios of its squared distances (rounded), the matrix of distance ranks (upper triangle, row by row), and a description.

## Running

    python3 ../extensions/extend.py 11 17        # and 16, 15: 2, 4 and 12 minutes
    python3 search.py 4 15 14 13 12 11 10 9           # gunzip the results first to resume
    python3 leaves.py 11 12 13 14 15 && python3 control.py 11 12 13 14 15
    python3 fifteen_points.py 4 10 && for f in circle mirror diagonal; do python3 families.py $f; done; python3 nine.py 4    # 15 minutes
    python3 lists.py 17                          # and 16, 15
