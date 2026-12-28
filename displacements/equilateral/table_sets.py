#!/usr/bin/env python3
"""Equilateral triangles in the sets of the Fixed Distances table.

For every set X of the table with coordinates (loader and exact distance classes: ../../shortest-distances/graphs.py)
count the equilateral triangles Delta(X) = triples of points with three equal distances, and
T(X) = 3*Delta(X) + n, the number of ordered pairs (z,x) for which the point obtained by turning x about z
through 60 degrees is in X.  Prints, per cell (n, d) with n >= d + 1: the number of sets, the range of T/n^2 and
how many sets reach 0.38 (the threshold rho_4 of the note).

Needs a checkout of alonamit1729/affinemess-website next to this repository (see graphs.py).
Run: python3 table_sets.py > table_sets.log      (numpy, scipy; a few minutes)
"""
import collections, os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', 'shortest-distances'))
import graphs  # noqa: E402


def triangles(R):
    """Number of triples with three equal distance classes."""
    n = len(R); t = 0
    for c in range(1, R.max() + 1):
        A = (R == c).astype(np.int64)
        t += int(np.trace(A @ A @ A))
    return t // 6


if __name__ == '__main__':
    cells = collections.defaultdict(list)
    for n, d, dim, card, z, label in graphs.sets():
        if n < d + 1 or dim != 0:
            continue
        R, lo, hi = graphs.classes(z, d)
        assert hi > 1e-6 and lo < 1e-7, (n, d, card)
        t = triangles(R)
        cells[(d, n)].append(((3 * t + n) / n ** 2, t, label))
    print('rigid sets of the table with n >= d+1 points: d, n, sets, min T/n^2, max T/n^2, sets with T/n^2 >= 0.38')
    for (d, n) in sorted(cells):
        v = sorted(cells[(d, n)])
        print('  d=%d n=%2d  sets=%6d  min=%.4f  max=%.4f  reach 0.38: %6d' % (d, n, len(v), v[0][0], v[-1][0], sum(x[0] >= 0.38 for x in v)))
    print()
    print('the sets with the most points for each d (n = g(d)): T/n^2, triangles, label')
    for d in range(3, 9):
        n = max(m for (dd, m) in cells if dd == d)
        for x in sorted(cells[(d, n)]):
            print('  d=%d n=%2d  %.4f  %4d  %s' % (d, n, x[0], x[1], x[2]))
    print()
    print('distribution of T/n^2 in the cells with many points (bins of width 0.05, from 0.05):')
    for (d, n) in sorted(cells):
        if (d == 7 and n >= 13) or (d == 8 and n >= 15):
            h = collections.Counter(min(int(x[0] / 0.05), 12) for x in cells[(d, n)])
            print('  d=%d n=%2d  ' % (d, n) + ' '.join('%4d' % h.get(b, 0) for b in range(1, 13)))
    print()
    print('sets with n >= 2d and T/n^2 < 0.38: d, n, T/n^2, triangles, label')
    for (d, n) in sorted(cells):
        if n >= 2 * d:
            for x in sorted(cells[(d, n)]):
                if x[0] < 0.38:
                    print('  d=%d n=%2d  %.4f  %3d  %s' % (d, n, x[0], x[1], x[2][:110]))
