"""The largest subsets of the triangular lattice with d distances, in a restricted but exact search, and their graphs.

For a set NS of d norms (squared distances) the largest subset of Z[w] all of whose squared distances lie in NS is a
maximum clique; it is found exactly (the set is translated so that its smallest point in lexicographic order is 0).
NS runs over the sets of d of the first d + EXTRA Loeschian numbers in which the omitted numbers are among the last
WINDOW (the note uses EXTRA = 4, WINDOW = 12)
(for d <= 8 the result is the known value of g(d): 7, 9, 12, 13, 16, 19 for d = 3..8).

Printed for each d: the number of points for the first d Loeschian numbers (all lattice points within a diameter);
the best number found, and the norms below the largest one that the best set avoids; then for the best set its
shortest-distance graph: edges e against Harborth's bound h(n), triangles, smallest degree, number of components,
and whether the set consists of all the lattice points of its convex hull ("filled").

Run: python3 lattice_best.py DMAX EXTRA WINDOW [DMIN] > lattice_best.log; the sets are written to
lattice_best_EXTRA.json. The files lattice_best.log and lattice_best.json of the repository are the output of
python3 lattice_best.py 48 4 12 (about 15 minutes; it was run in two pieces, d = 3..8 and d = 9..48).
"""
import itertools, json, math, sys
import numpy as np
from scipy.spatial import ConvexHull


def loeschian(m):
    s = {a * a - a * b + b * b for a in range(80) for b in range(80)} - {0}
    return sorted(s)[:m]


def maxclique(adj, cand, need):
    """A clique with more than `need` vertices of largest size, or (need, None)."""
    best = [need]; arg = [None]

    def expand(R, P):
        order = []; colours = []; Pc = P; k = 0
        while Pc:
            k += 1; Q = Pc
            while Q:
                v = (Q & -Q).bit_length() - 1
                Pc &= ~(1 << v); Q &= ~(1 << v); Q &= ~adj[v]
                order.append(v); colours.append(k)
        for i in range(len(order) - 1, -1, -1):
            if len(R) + colours[i] <= best[0]:
                return
            v = order[i]; newP = P & adj[v]
            if newP:
                expand(R + [v], newP)
            elif len(R) + 1 > best[0]:
                best[0] = len(R) + 1; arg[0] = R + [v]
            P &= ~(1 << v)
    expand([], cand)
    return best[0], arg[0]


def best_for(norms, more_than=0):
    """Largest set containing 0 as its lexicographically smallest point, if it has more than `more_than` points."""
    S = set(norms); r = int(max(norms) ** 0.5 * 1.2) + 2
    V = [(a, b) for a in range(0, r + 1) for b in range(-r, r + 1) if (a > 0 or b > 0) and a * a - a * b + b * b in S]
    adj = [sum(1 << j for j, (c, e) in enumerate(V) if (a - c, b - e) != (0, 0)
               and (a - c) ** 2 - (a - c) * (b - e) + (b - e) ** 2 in S) for a, b in V]
    w, arg = maxclique(adj, (1 << len(V)) - 1, max(more_than - 1, 0))
    return (w + 1, [(0, 0)] + [V[i] for i in arg]) if arg else (0, None)


def graph(P):
    n = len(P); A = np.array(P); x = A[:, None, 0] - A[None, :, 0]; y = A[:, None, 1] - A[None, :, 1]
    N = x * x - x * y + y * y; E = N == 1
    e = int(E.sum()) // 2
    t = sum(1 for i in range(n) for j in range(i + 1, n) if E[i, j] for k in range(j + 1, n) if E[i, k] and E[j, k])
    lab = [-1] * n; c = 0
    for s in range(n):
        if lab[s] < 0:
            st = [s]; lab[s] = c
            while st:
                u = st.pop()
                for v in np.nonzero(E[u])[0]:
                    if lab[v] < 0:
                        lab[v] = c; st.append(v)
            c += 1
    z = A[:, 0] + A[:, 1] * complex(-0.5, math.sqrt(3) / 2)
    pts = np.c_[z.real, z.imag]; hull = ConvexHull(pts)
    lo = A.min(axis=0); hi = A.max(axis=0); inside = 0
    for a in range(lo[0], hi[0] + 1):
        for b in range(lo[1], hi[1] + 1):
            q = a + b * complex(-0.5, math.sqrt(3) / 2)
            inside += bool((hull.equations @ np.array([q.real, q.imag, 1.0]) <= 1e-9).all())
    return dict(n=n, d=len(set(N[np.triu_indices(n, 1)].tolist())), edges=e, harborth=int(math.floor(3 * n - math.sqrt(12 * n - 3))),
                triangles=t, min_degree=int(E.sum(axis=1).min()), components=c, filled=inside == n)


def main(dmax, extra=3, window=11, dmin=3):
    L = loeschian(dmax + extra + 5); out = {}
    print(' d  first d norms   best  avoids                 e  h(n)  triangles  min degree  components  filled')
    for d in range(dmin, dmax + 1):
        n0, P0 = best_for(L[:d]); res = (n0, L[:d], P0)
        for drop in itertools.combinations(range(d + extra), extra):
            if min(drop) < d + extra - window or drop == tuple(range(d, d + extra)):
                continue
            ns = [L[k] for k in range(d + extra) if k not in drop]
            n, P = best_for(ns, res[0])
            if n > res[0]:
                res = (n, ns, P)
        g = graph(res[2]); assert g['n'] == res[0] and g['d'] <= d
        avoid = [x for x in L if x < max(res[1]) and x not in res[1]]
        out[d] = dict(first=n0, best=res[0], norms=res[1], points=res[2], graph=g)
        print('%2d %8d %10d  %-18s %5d %5d %8d %10d %10d %8s' % (d, n0, res[0], avoid, g['edges'], g['harborth'], g['triangles'],
              g['min_degree'], g['components'], g['filled']) + ('' if g['d'] == d else '   (only %d distances)' % g['d']), flush=True)
        json.dump(out, open('lattice_best_%d.json' % extra, 'w'))


if __name__ == '__main__':
    a = [int(x) for x in sys.argv[1:]]
    main(*a) if a else main(40)
