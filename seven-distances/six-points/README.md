# Six points, seven distances (work in progress)

The goal is the exact list of planar six-point sets with exactly seven distinct distances, the cell (6,7) of the
[Fixed Distances table](https://affinemess.com/#applets/fixed-distances/n6d7), which so far shows lower bounds only.

There are 579,529 ways to split the 15 pairs of six points into seven classes, up to relabelling the points
(`enum.c`, which also records the fewest classes met by five of the points).

* **Patterns containing five points with at most four distances (90,640).** Every such set is one of the rigid five-point
  sets with three or four distances (34 and 468) plus a point, or lies on a family. Done in exact arithmetic: 141,088 rigid
  sets, and 2,806 patterns that carry a family (2,780 curves, 26 surfaces). Code to follow.
* **All patterns, directly.** `solve6.py` solves each pattern with msolve (Gram-matrix system, as in the table's other
  cells). Splitting the inequation "seven different non-zero values" over three variables makes this about 100 times
  faster than one variable; `run_all.sh` runs all of them.
