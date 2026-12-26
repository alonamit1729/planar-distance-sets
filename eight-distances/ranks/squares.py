"""Fourteen points, m = 8, and X_D consists of two squares on one circle, turned by any angle: the only curve with b = 2 (six distances).   python3 squares.py

The squares are (+-1, 0), (0, +-1) and their images under the rotation with cosine (1 - s^2)/(1 + s^2), sine 2s/(1 + s^2).  special_values of
../../seven-distances/thirteen/sym.py finds polynomials in s such that six points can be added only if s is a root of one of them; s = infinity gives the first square again.
At every real root all points that can be added are found with curves.fill."""
import math, os, sys
from itertools import combinations
from multiprocessing import get_context
import numpy as np
import curves as C
sys.path.append(os.path.join(C.HERE, '..', '..', 'seven-distances', 'thirteen'))
from sym import RF, QBackend, special_values, fd, fmpz_poly
PATTERN = '1346532235643134652356134231'


def add(x):
    """(candidates, largest number added, sets) at s = x, or None if X_D degenerates or gets another pattern."""
    c, s = (1 - x * x) / (1 + x * x), 2 * x / (1 + x * x); Q = np.array([p for a, b in ((1, 0), (0, 1), (-1, 0), (0, -1)) for p in ((a, b), (c * a - s * b, s * a + c * b))])
    d = [math.dist(a, b) for a, b in combinations(Q.tolist(), 2)]; old = sorted(C.spread(d, []))
    if min(d) < C.TOL or len(old) < 6: return None
    k, b, h = C.fill(Q, old, 2, 6); return k, b, [Q.tolist() + y for y in h]


if __name__ == '__main__':
    q = lambda n, d=(1,): RF(fmpz_poly(list(n)), fmpz_poly(list(d))); o, z = q([1]), q([0]); c, s = q([1, 0, -1], [1, 0, 1]), q([0, 2], [1, 0, 1])
    A = [(o, z), (z, o), (z - o, z), (z, z - o)]; P = [p for x, y in A for p in ((x, y), (c * x - s * y, s * x + c * y))]
    K = fd.Configuration(P, o, o, z); D = [K.d2(a, b) for a, b in combinations(P, 2)]
    # the pattern fixes this family: its classes of equal distances are those of K
    v = PATTERN; assert len(set(D)) == 6 and all((D[i] == D[j]) == (v[i] == v[j]) for i, j in combinations(range(28), 2))
    be = QBackend(); r = special_values(K, 6, be, total=8); print(r, 'polynomials', len(be.fac)); assert not r['flexible']
    n = best = most = 0; hits = []; S = set()
    for f in be.fac:
        S |= {float(x.real) for x, _ in fmpz_poly(list(f)).complex_roots() if x.imag == 0}
    with get_context('spawn').Pool(int(sys.argv[1]) if len(sys.argv) > 1 else 4) as pool:
        for u in pool.imap_unordered(add, sorted(S), 4):
            if u: n += 1; most = max(most, u[0]); best = max(best, u[1]); hits += u[2]
    print('real values of s', len(S), 'realisations', n, 'candidates at most', most, 'largest number added', best, 'sets', len(hits))
    import json; open(os.path.join(C.HERE, 'squares.jsonl'), 'w').write(json.dumps(dict(p=PATTERN, k=6, dim=1, squares=True, K=n, hits=hits)) + '\n')
