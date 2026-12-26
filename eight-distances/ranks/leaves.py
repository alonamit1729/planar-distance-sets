"""The rank patterns that survive ranks.cpp, and the points that can be added to them.

For every pattern of ranks-m.jsonl, up to rotation and reflection:
  * If points c, d on one side of jk have |jc| = |kd| and |kc| = |jd|, then j, k, c, d form an isosceles trapezoid with the legs jc and kd:
    they are on one circle, and the arcs jc and kd are equal.  On this circle |ab| = |ac| means that the arcs ab and ac are equal.  The program checks that these circles merge into one and that
    the linear equations for the arcs have only one solution up to a factor.  So the pattern has at most one realisation.
  * It finds a subset Y of the regular 16-gon or 17-gon with this pattern.  So Y is the realisation.
  * Y has eight distances, so every further point has only old distances to Y.  All such points are computed exactly
    (fewdist.candidate_points); they are the missing vertices of the polygon.
So every set with at most eight distances that contains Y is contained in the polygon.

python3 leaves.py m [m ...]
"""
import gzip, json, os, sys
from collections import Counter
from itertools import combinations
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [os.path.join(HERE, '..', 'extensions'), os.path.join(HERE, '..'), os.path.join(HERE, '..', '..', 'seven-distances')]
import flint
import fewdist as fd
from partA import polygon


def records(m):
    f = os.path.join(HERE, f'ranks-{m}.jsonl')
    return [json.loads(l) for l in (open(f) if os.path.exists(f) else gzip.open(f + '.gz', 'rt'))]


def canon(m, v):
    r = {p: x for p, x in zip(combinations(range(m), 2), v)}; g = lambda a, b: r[min(a, b), max(a, b)]
    return min(tuple(g((s * a + t) % m, (s * b + t) % m) for a, b in combinations(range(m), 2)) for s in (1, -1) for t in range(m))


def polygon_subsets(m):
    out = {}
    for M in (16, 17):
        for S in combinations(range(M), m):
            if S and S[0] == 0:
                c = [min(b - a, M - b + a) for a, b in combinations(S, 2)]
                if len(set(c)) == 8:
                    out.setdefault(canon(m, c), (M, S))
    return out


def one_circle(m, v):
    """The equal legs determine all arcs up to a factor, and all points are on one circle."""
    r = {p: x for p, x in zip(combinations(range(m), 2), v)}; g = lambda a, b: r[min(a, b), max(a, b)]
    circles, rows = [], []
    for j, k in combinations(range(m), 2):
        for arc in (list(range(j + 1, k)), [x % m for x in range(k + 1, j + m)]):
            a, b = (j, k) if arc and arc[0] == j + 1 and arc[-1] < k else (k, j)          # arc runs from a to b
            for c, d in combinations(arc, 2):                                               # order a, c, d, b
                if g(a, c) == g(b, d) and g(b, c) == g(a, d):
                    row = [0] * m
                    for x in range(a, a + (c - a) % m): row[x % m] += 1
                    for x in range(d, d + (b - d) % m): row[x % m] -= 1
                    circles.append({a, b, c, d}); rows.append(row)
    if not circles: return False
    S, grew = set(circles[0]), True
    while grew:
        grew = False
        for c in circles:
            if len(c & S) >= 3 and not c <= S: S |= c; grew = True
    for a in range(m):                                                                      # on the circle: |ab| = |ac|, b before c, then
        for b in range(1, m):                                                               # the arcs from a to b and from c to a are equal
            for c in range(b + 1, m):
                if g(a, (a + b) % m) == g(a, (a + c) % m):
                    rows.append([(x - a) % m < b for x in range(m)]); rows[-1] = [int(u) - int((x - a) % m >= c) for x, u in enumerate(rows[-1])]
    return len(S) == m and flint.fmpz_mat(rows).rank() == m - 1


def added(a):
    m, M, S = a; P = polygon(M, (), False)[0]
    Y = fd.Configuration([P.points[i] for i in S], P.A, P.B, P.C, P.root); assert len(Y.distances()) == 8
    C = set(fd.candidate_points(Y, 0)); return m, M, C == set(P.points) - set(Y.points)


if __name__ == '__main__':
    W = []
    for m in map(int, sys.argv[1:]):
        rec = records(m)
        count, tau = Counter(), {}
        for r in rec:
            for p in r['patterns']:
                c = canon(m, list(map(int, p))); count[c] += 1; tau[c] = r['tau']
        K = polygon_subsets(m) if count else {}
        print(f'm = {m}: leaves {sum(count.values())}, up to symmetry {len(count)}, by cover number {dict(Counter(tau.values()))}, '
              f'pieces of polygons {dict(Counter(K[c][0] for c in count if c in K))}, other {sum(c not in K for c in count)}, '
              f'on one circle with arcs determined {sum(one_circle(m, c) for c in count)}', flush=True)
        W += [(m, *K[c]) for c in count if c in K]
    with Pool() as pool:
        print('added points are exactly the missing vertices (m, polygon, true?):', dict(Counter(pool.map(added, W, 1))))
