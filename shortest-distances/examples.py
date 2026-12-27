"""Two families of examples that limit what can be true for large d (exact integer arithmetic).

1. Discs of the square lattice: their graph of shortest distances is a grid, with no triangle, and for large
   discs n >= 2d + 2. Prints the first disc (centred at a lattice point, an edge midpoint or a cell centre) with
   n >= 2d + 2.
2. Discs of the triangular lattice with the six neighbours of the centre removed: the centre is an interior point
   at distance > 1 from all others, yet not equidistant from them, and n >= 2d - 1 from d = 13 on.

Run: python3 examples.py   (a few seconds)
"""
import itertools

sq = lambda p, q: (p[0] - q[0]) ** 2 + (p[1] - q[1]) ** 2                                   # Z[i]
tri = lambda p, q: (p[0] - q[0]) ** 2 + (p[0] - q[0]) * (p[1] - q[1]) + (p[1] - q[1]) ** 2   # Z[w], w = e^{i pi/3}


def ndist(P, f):
    return len({f(p, q) for p, q in itertools.combinations(P, 2)})


print('1. Square-lattice discs (twice the coordinates of the centre given):')
for c in [(0, 0), (1, 0), (1, 1)]:
    for N in range(2, 1000):
        P = [(a, b) for a in range(-16, 17) for b in range(-16, 17) if (2 * a - c[0]) ** 2 + (2 * b - c[1]) ** 2 <= N]
        n, d = len(P), ndist(P, sq)
        if n >= 2 * d + 2:
            print('   centre %s/2, (2r)^2 <= %d: n = %d points, d = %d distances, n >= 2d + 2, no triangle' % (c, N, n, d))
            break

print('2. Triangular-lattice discs about a lattice point, minus the six neighbours of the centre:')
for N in range(4, 200):
    P = [(a, b) for a in range(-9, 10) for b in range(-9, 10) if 4 * tri((a, b), (0, 0)) <= N]
    Q = [p for p in P if tri(p, (0, 0)) != 1]
    n, d = len(Q), ndist(Q, tri)
    dc = len({tri(p, (0, 0)) for p in Q if p != (0, 0)})
    if n >= 2 * d - 1 and dc > 1:
        print('   (2r)^2 <= %d: n = %d points, d = %d distances; the centre has %d distances to the others' % (N, n, d, dc))
        break
