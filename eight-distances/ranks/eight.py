"""Fourteen points, m = 8, and the points on diameters form the regular octagon R (radius 1, distances d1 < d2 < d3 < D = 2).   python3 eight.py

Let Q be the other six points; together they have at most four new distances, none of them D.  All bisectors of two vertices pass through the centre, so a
point on no axis has eight different distances to R, but at most 3 + 4 are possible.  At least five points of Q are on axes and not the centre.
A point on an axis through two vertices has five different distances to R, so one is old: a finite list (i).  A point at signed distance t on one of the other axes
has the squared distances V(t) = {1 + t^2 - 2 t c_i}, c_i = cos((2i + 1) pi/8), i = 0..3.
  (i)   One of them is old: finitely many t.
  (ii)  All four are new, for every such point.  Then V(t) = V(t') for two of them.  As in seven.py this leaves finitely many t, or t' = t, or t' = -t.
        Since -t belongs to the opposite axis, the last two mean |t| = |t'|.
  (iii) All have the same |t|.  They are at least five vertices of a regular octagon of radius |t|, no further new distance is possible, so |t| d is in V(t) or old for
        some distance d of R: finitely many t."""
import math
import numpy as np
import curves as C
from seven import quadratic
P0 = lambda a: np.array([math.cos(a), math.sin(a)])
R = np.array([P0(math.pi * i / 4) for i in range(8)]); d = [2 * math.sin(math.pi * i / 8) for i in (1, 2, 3, 4)]; c = [math.cos((2 * i + 1) * math.pi / 8) for i in range(4)]
W = [t * P0(0) for i in range(5) for x in d[:3] for t in quadratic(1, -2 * math.cos(math.pi * i / 4), 1 - x * x)]                       # (i), vertex axes
T = [t for i in range(4) for x in d[:3] for t in quadratic(1, -2 * c[i], 1 - x * x)]                                                 # (i)
for i in range(4):                                                                                                                  # (ii)
    for k in range(4):
        for j in range(4):
            for l in range(4):
                if i != k and j != l:
                    rho = (c[i] - c[k]) / (c[j] - c[l])
                    if abs(rho * rho - 1) > 1e-9: T.append(2 * (c[i] - rho * c[j]) / (1 - rho * rho))
for x in d:                                                                                                                         # (iii)
    for i in range(4): T += quadratic(1 - x * x, -2 * c[i], 1)
    T += [y / x for y in d[:3]]
W += [t * P0(math.pi / 8) for t in T]; tried = most = best = 0; hits = []
for q in W:
    r = np.hypot(*(R - q).T)
    if np.hypot(*q) < 1e-9 or r.max() > d[3] + C.TOL or r.min() < C.TOL: continue
    w = C.spread(r, d); k = len(w)
    if k > 8: continue
    old = sorted(w); assert abs(old[-1] - 2) < 1e-9 and 2 * (8 - k) + 2 <= 9
    tried += 1; n, b, h = C.fill(np.vstack([R, q]), old, 8 - k, 5); most = max(most, n); best = max(best, b); hits += [np.vstack([R, q]).tolist() + x for x in h]
print('positions of the first point', len(W), 'admissible', tried, 'candidates at most', most, 'largest number added', best, 'sets', len(hits))
for h in hits:                                                                    # all lie in the regular 16-gon with diameter 2
    assert np.abs(np.hypot(*np.array(h).T) - 1).max() < 1e-6 and all(abs(math.sin(8 * math.atan2(y, x))) < 1e-5 for x, y in h)
print('all of them are pieces of the regular 16-gon')

# The regular 9-gon minus a vertex, the other possible X_D with m = 8 and four distances d1 < d2 < d3 < D.  At most seven distances occur at a further point q, so two of the
# eight points are equidistant from q and q is on an axis of the 9-gon (or the centre).  On an axis through a vertex of X_D it has five distances, so one is old.
# On the axis through the missing vertex it has the four squared distances V(t) = {1 + t^2 - 2 t c_i}, c_i = cos(2 pi i / 9), i = 1..4.  If all are new, they are all
# the new distances, so V(t) = V(t') for two such points (there are at least five points on axes); as above this leaves finitely many t, since no two c_i have sum zero.
R = np.array([P0(2 * math.pi * i / 9) for i in range(1, 9)]); d = [2 * math.sin(math.pi * i / 9) for i in (1, 2, 3, 4)]; c = [math.cos(2 * math.pi * i / 9) for i in range(5)]
T = [t for i in range(5) for x in d[:3] for t in quadratic(1, -2 * c[i], 1 - x * x)]; W = [t * P0(2 * math.pi * j / 9) for t in T for j in range(9)]
for i, k, j, l in __import__('itertools').product(range(1, 5), repeat=4):
    if i != k and j != l:
        rho = (c[i] - c[k]) / (c[j] - c[l])
        if abs(rho * rho - 1) > 1e-9: W.append(2 * (c[i] - rho * c[j]) / (1 - rho * rho) * P0(0))
tried = most = best = 0; hits = []
for q in W:
    r = np.hypot(*(R - q).T)
    if np.hypot(*(q - P0(0))) < 1e-9: continue                                     # the missing vertex has distance D to two points of X_D
    if np.hypot(*q) < 1e-9 or r.max() > d[3] + C.TOL or r.min() < C.TOL: continue
    w = C.spread(r, d); k = len(w)
    if k > 8: continue
    tried += 1; n, b, h = C.fill(np.vstack([R, q]), sorted(w), 8 - k, 5); most = max(most, n); best = max(best, b); hits += h
print('9-gon minus a vertex: positions', len(W), 'admissible', tried, 'candidates at most', most, 'largest number added', best, 'sets', len(hits)); assert not hits
