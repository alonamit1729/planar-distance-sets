"""Pieces of planar lattices with n >= 2d + 2 whose graph G of shortest distances has a prescribed shape.

For a lattice with Gram form f(x, y) = A x^2 + B xy + C y^2 the squared distances are values of f, so everything
here is exact integer arithmetic. For each lattice (and an optional periodic subset) the script finds the smallest
disc, over a few centres, whose point set has n >= 2d + 2, and then computes G for it: girth, degrees, triangles,
4-cycles without a chord and how many of those are squares.

  square lattice                  f = x^2 + y^2            girth 4, 4-cycles are squares
  honeycomb in triangular lattice f = x^2 + xy + y^2, points with x - y not divisible by 3: girth 6, degree <= 3
  maximal order of Q(sqrt(-7))    f = x^2 + xy + 2y^2      G is a union of paths (no cycle)
  rhombic lattice, Q(sqrt(-15))   f = 2x^2 + xy + 2y^2     girth 4, every 4-cycle is a rhombus of angle 75.5 degrees
and the honeycomb disc with one hexagon centre added: girth 3 with only six triangles.

Run: python3 lattices.py   (pip install numpy scipy; about ten seconds). Output: lattices.log
"""
import itertools, math
import numpy as np
from scipy.signal import fftconvolve
from cycles import girth


def smallest(A, B, C, keep, centres, rmax2):
    """Smallest disc 4 f(p - c/2) <= r2 with n >= 2d + 2; returns (n, d, c, r2, points)."""
    best = None
    L = int(math.sqrt(rmax2 / (A - B * B / (4 * C)))) + 3; M = int(math.sqrt(rmax2 / (C - B * B / (4 * A)))) + 3
    xs, ys = np.meshgrid(np.arange(-L, L + 1), np.arange(-M, M + 1), indexing='ij')
    dx, dy = np.meshgrid(np.arange(-2 * L, 2 * L + 1), np.arange(-2 * M, 2 * M + 1), indexing='ij')
    g = A * dx * dx + B * dx * dy + C * dy * dy
    ok = keep(xs, ys)
    for c in centres:
        f = A * (2 * xs - c[0]) ** 2 + B * (2 * xs - c[0]) * (2 * ys - c[1]) + C * (2 * ys - c[1]) ** 2
        for r2 in np.unique(f[ok & (f <= 4 * rmax2)]):
            ind = (f <= r2) & ok; n = int(ind.sum())
            if best and n >= best[0]:
                break
            if n < 8:
                continue
            # the difference vectors that occur: support of the autocorrelation (integer counts, rounded)
            ac = np.rint(fftconvolve(ind.astype(float), ind[::-1, ::-1].astype(float))).astype(int)
            d = len(np.unique(g[(ac > 0) & (g > 0)]))
            if n >= 2 * d + 2:
                best = (n, d, c, int(r2), np.c_[xs[ind], ys[ind]]); break
    return best


def describe(name, A, B, C, keep=lambda x, y: np.ones_like(x, bool), centres=((0, 0), (1, 0), (0, 1), (1, 1)), rmax2=3000):
    n, d, c, r2, P = smallest(A, B, C, keep, centres, rmax2)
    D = P[:, None, :] - P[None, :, :]
    F = A * D[..., 0] ** 2 + B * D[..., 0] * D[..., 1] + C * D[..., 1] ** 2
    assert len(np.unique(F[F > 0])) == d
    m = F[F > 0].min(); Adj = F == m
    adj = [[int(j) for j in np.nonzero(Adj[i])[0]] for i in range(n)]
    tri = sum(1 for i in range(n) for j in adj[i] if j > i for k in adj[j] if k > j and Adj[i, k])
    rh = sq = 0; seen = set()
    for i in range(n):
        for j, l in itertools.combinations(adj[i], 2):
            if not Adj[j, l]:
                for k in adj[j]:
                    if k != i and Adj[k, l] and not Adj[i, k]:
                        key = frozenset((i, j, k, l))
                        if key not in seen:
                            seen.add(key); rh += 1; sq += F[i, k] == F[j, l]
    deg = sorted(set(map(len, adj)))
    return ('%s: disc 4f(p - c/2) <= %d, c = %s: n = %d, d = %d (n - 2d = %d); smallest squared distance %d; '
            'edges %d, degrees %s, girth %d, triangles %d, 4-cycles without chord %d (squares %d)'
            % (name, r2, c, n, d, n - 2 * d, m, Adj.sum() // 2, deg, girth(adj), tri, rh, sq))


if __name__ == '__main__':
    out = [
        describe('square lattice', 1, 0, 1, rmax2=60),
        describe('honeycomb in the triangular lattice', 1, 1, 1, keep=lambda x, y: (x - y) % 3 != 0,
                 centres=((0, 0), (1, 0), (0, 1), (1, 1), (2, 0), (2, 2), (2, 1), (1, 2)), rmax2=200),
        describe('maximal order of Q(sqrt(-7))', 1, 1, 2, rmax2=600),
        describe('rhombic lattice 2x^2 + xy + 2y^2', 2, 1, 2, rmax2=3000),
    ]
    # the honeycomb disc above (4 f <= 208 about the origin, a missing point) with the origin put back
    P = np.array([(x, y) for x in range(-9, 10) for y in range(-9, 10)
                  if 4 * (x * x + x * y + y * y) <= 208 and ((x - y) % 3 != 0 or (x, y) == (0, 0))])
    D = P[:, None, :] - P[None, :, :]; F = D[..., 0] ** 2 + D[..., 0] * D[..., 1] + D[..., 1] ** 2
    tri = int(np.trace(np.linalg.matrix_power((F == 1).astype(int), 3)) // 6)
    out.append('honeycomb disc with the centre of one hexagon added: n = %d, d = %d, triangles %d'
               % (len(P), len(np.unique(F[F > 0])), tri))
    open('lattices.log', 'w').write('\n'.join(out) + '\n'); print('\n'.join(out))
