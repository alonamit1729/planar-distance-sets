# Eight distances: fourteen to seventeen points

All planar sets with exactly eight distances, up to similarity: **27** with 17 points, **137** with 16 points, **572** with 15 points and **1906** with 14 points. The proof is in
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
| 14 | 1425 + 363 + 76 + 1 | triangular lattice, 1, 3, 4, 7, 9, 12, 13 and 16, 19, 21 or 25 |
| | 1 | square lattice, 1, 2, 4, 5, 8, 9, 10, 13 |
| | 40 | the 14-gon with its centre minus a vertex, the 15-gon with its centre minus two vertices (7), the 16-gon minus two (8), the 17-gon minus three (24) |

## Files

| | |
|---|---|
| `../extensions/extend.py 11 N` | every N-point set that contains 11 points with at most 7 distances (`extend-11-N.json`, `.log`) |
| `ranks.cpp`, `gramtable.py` | the exact search for rank patterns of points on diameters (needs FLINT) |
| `search.py` | runs it on all diameter graphs with cover number at least 5, and writes `ranks-m.jsonl.gz` (`search.log`) |
| `leaves.py` | the surviving patterns: each is a piece of a regular polygon, and only the missing vertices can be added |
| `fifteen_points.py`, `families.py`, `nine.py` | 15 points with 10 or 9 of them on diameters: solve the patterns and add 5 or 6 points (need Singular; logs beside them) |
| `search.py P cover4 m` | the diameter graphs with cover number 4, needed only for 14 points (`ranks-m-cover4.jsonl.gz`) |
| `curves.py` | 14 points: solves the patterns with 7 to 12 points on diameters, also when they have curves of solutions that are not rational, and adds the other points (needs msolve and Singular; `curves-*.jsonl.gz`) |
| `seven.py`, `eight.py`, `squares.py` | 14 points: the special patterns (regular 7-gon and 8-gon, 9-gon minus a vertex, two squares on a circle) |
| `hits.py` | 14 points: the sets found are listed ones, and the listed ones that must be found are found (`hits.log`) |
| `survey.py` | a first look at the 7-point patterns; not part of the proof |
| `rigid.py` | every listed set is infinitesimally rigid, and no two are similar: exact, for 14 to 17 points (`rigid.log`; approach proposed by ChatGPT, see Proposition 13 in the note) |
| `control.py` | the polygon pieces that the search must find are exactly the ones it finds |
| `lists.py` | puts the lists together: `sets-15.json`, `sets-16.json`, `sets-17.json`, `sets-14.json` |
| `exact_classes.py` | the similarity classes of the extension step, checked with exact ratios |
| `direct.py`, `../extensions/check_numeric.py 11 N` | separate checks of the extension step |

`sets-N.json` has for each set the ratios of its squared distances (rounded), the matrix of distance ranks (upper triangle, row by row), and a description.

## Running

    python3 ../extensions/extend.py 11 17        # and 16, 15: 2, 4 and 12 minutes
    python3 search.py 4 15 14 13 12 11 10 9           # gunzip the results first to resume
    python3 leaves.py 11 12 13 14 15 && python3 control.py 11 12 13 14 15
    python3 fifteen_points.py 4 10 && for f in circle mirror diagonal; do python3 families.py $f; done; python3 nine.py 4    # 15 minutes
    python3 lists.py 17                          # and 16, 15

For 14 points (about 3 hours on four cores for the search and 2 for the rest):

    python3 ../extensions/extend.py 11 14 && python3 lists.py 14
    python3 search.py 4 cover4 7 8 9 10 11 12 13 14
    for m in 7 8 9 10 11 12; do python3 curves.py $m ranks-$m-cover4.jsonl.gz curves-$m.jsonl 4; done
    for m in 9 10; do python3 curves.py $m ranks-$m.jsonl.gz curves-$m-cover5.jsonl 4; done
    python3 seven.py && python3 eight.py && python3 squares.py 4      # special.log
    python3 hits.py curves-*.jsonl squares.jsonl

Rigidity of all listed sets (5 seconds, standard library only):

    python3 rigid.py
