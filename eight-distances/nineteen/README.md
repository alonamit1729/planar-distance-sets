# Nineteen points, eight distances: only the hexagon

**Superseded** by the paper `../paper/eight-distances.pdf`, which has a shorter proof. This was the first proof of uniqueness; it stays as a check.

Every set of 19 points in the plane with at most eight distinct distances is similar to the hexagon H₂ of side 2 in the triangular
lattice. The proof is computer-assisted; it is written up in [`nineteen-points.pdf`](nineteen-points.pdf) (source `nineteen-points.tex`).

1. If six points meet all pairs at the largest distance, the other 13 points have at most seven distances. They form one of the 330 sets
   of `../../seven-distances/thirteen` or one of three sets with six distances. `extend13.py` finds every way to extend each of the 333
   sets to 19 points in exact arithmetic: 305 ways, starting from 300 of the sets, and always H₂.
2. If no six points do, the results of the first g(8) = 19 paper (`../paper/first-proof.pdf`) leave at most 17 points. Its Lemma 14 was stated for 20 points; the
   note proves it for 18 or more.

| file | what it does |
|---|---|
| `extend13.py` → `extend13.json`, `extend13.log` | the extensions, exact |
| `check_numeric.py` → `check_numeric.log` | the same by a separately written numerical program; same counts |
| `subsets_check.py` → `subsets_check.log` | the 13-point subsets of H₂ with at most seven distances are exactly the 300 sets that extend |

The proof depends on the completeness of the 13-point list and on the g(8) paper. Neither has been refereed.

    pip install -r ../requirements.txt
    python3 extend13.py        # 15 seconds on four cores
    python3 check_numeric.py   # 6 seconds, reads extend13.json
    python3 subsets_check.py   # 3 seconds, reads extend13.json
