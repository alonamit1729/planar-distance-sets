"""Fifteen points: the patterns with m = 10 points on diameters (m = 9: nine.py, which uses functions of this file).

Here the m points need not have all eight distances, so a pattern is first reduced to the ranks 1..k that occur.  Three kinds:
  piece     a piece of a regular M-gon, M <= 17; if the trapezoids put it on one circle and determine its arcs (leaves.py),
            it has no other realisation
  pentagons m = 10, and the pattern is unchanged when the numbering is shifted by two.  Distances determine a set up to congruence, so
            the shift is a rotation of order five and the set consists of two concentric regular pentagons.  If the pattern moves, it
            is one of the three families of families.py; two(p) tells which
  other     (also pieces of polygons without enough trapezoids) solved with Singular (minimal primes of the Gram minors); finitely many realisations
Every realisation is extended by 15 - m points with at most eight distances in all, by the exact search of
../../seven-distances/thirteen/core.py.  The fifteen-point sets found are compared exactly with the known ones.

python3 fifteen_points.py PROCESSES 10     prints a summary
"""
import importlib.util, json, os, sys, time
from collections import Counter
from itertools import combinations
from multiprocessing import get_context
HERE = os.path.dirname(os.path.abspath(__file__)); SEVEN = os.path.join(HERE, '..', '..', 'seven-distances')
sys.path.insert(0, HERE); sys.path.append(os.path.join(SEVEN, 'thirteen'))
from leaves import canon, one_circle, records, polygon
import core
fd = core.fd; core.TOTAL = 8
_s = importlib.util.spec_from_file_location('convex11', os.path.join(SEVEN, 'eleven', 'convex.py'))


def compress(p):
    d = sorted(set(p)); return tuple(d.index(x) + 1 for x in p)


def pieces(m):
    out = {}
    for M in range(m, 18):
        for S in combinations(range(M), m):
            if S[0] == 0:
                c = [min(b - a, M - b + a) for a, b in combinations(S, 2)]
                if len(set(c)) <= 8: out.setdefault(canon(m, compress(c)), (M, S))
    return out


def two(p):
    """For a pattern on ten points: does it consist of two pentagons, and which family?"""
    r = dict(zip(combinations(range(10), 2), p)); g = lambda a, b: r[tuple(sorted((a % 10, b % 10)))]
    if any(g(a, b) != g(a + 2, b + 2) for a, b in r): return None
    A, B = (g(0, 2), g(0, 4)), (g(1, 3), g(1, 5)); cross = [g(0, k) for k in (1, 3, 5, 7, 9)]
    if A == B: return 'circle' if len(set(cross)) == 5 and not set(cross) & set(A) else 'isolated'
    n = len(set(cross) - set(A + B))
    if len(set(cross)) == 3 and n == 3: return 'mirror'
    if len(set(cross)) == 5 and n == 4 and set(cross) & {A[1], B[1]}: return 'diagonal'     # one cross distance is a diagonal
    return 'isolated'


def known():
    """The fifteen-point sets of sets-15.json that are not pieces of the lattice, and the regular 15-gon (seven distances), by exact similarity class."""
    out = {}
    for M, centre in ((14, True), (15, True), (15, False), (16, False), (17, False)):
        P, F = polygon(M, (), centre); n = M + centre
        for S in combinations(range(n), 15):
            if n == 15 or 0 in S:
                Y = fd.Configuration([P.points[i] for i in S], P.A, P.B, P.C, P.root)
                if len(Y.distances()) <= 8:
                    out[repr(core.ff.shape_key(Y, P.root, F))] = f'regular {M}-gon' + (' with its centre' if centre and M in S else '') + (f' minus {n - 15}' if n > 15 else '')
    return out


def job(a):
    kind, m, p, data = a; t = time.time(); shapes, H, real, bad = set(), [], 0, 0
    if kind == 'piece':
        M, S = data; P = polygon(M, (), False)[0]; Y = fd.Configuration([P.points[i] for i in S], P.A, P.B, P.C, P.root)
        rk = [0] * max(p); D = [Y.d2(x, y) for x, y in combinations(Y.points, 2)]
        vals = list(dict.fromkeys(D)); q = tuple(vals.index(d) for d in D); sol = [fd.LengthSolution(q, [v / vals[0] for v in vals])]
    else:
        sys.path.insert(0, os.path.join(SEVEN, 'eleven')); V = importlib.util.module_from_spec(_s); _s.loader.exec_module(V); core.TOTAL = 8
        q = V.C.norm(p); primes = V.primes(q, 'principal')
        if any(d for d, _ in primes): primes = V.primes(q, 'all')
        assert not any(d for d, _ in primes), ('a family', p)
        sol = [s for s in V.r.r13.sols(q, primes) if s.embeddings]
    for s in sol:
        a_, h, k = core.extend(s, 15 - m); shapes |= a_; H += h; real += k
    return kind, m, p, data, real, sorted(map(repr, shapes)), len(H), round(time.time() - t, 1)


if __name__ == '__main__':
    m = int(sys.argv[2]); found = Counter(canon(m, compress(tuple(map(int, p)))) for r in records(m) for p in r['patterns']); K = pieces(m)
    kinds, W = Counter(), []
    for p in found:
        t = two(p) if m == 10 else None
        if t in ('circle', 'mirror', 'diagonal'): kinds['family ' + t] += 1
        if p in K and (t == 'circle' or one_circle(m, p)):
            kinds['piece of a polygon'] += 1; W.append(('piece', m, p, K[p]))
        elif t not in ('circle', 'mirror', 'diagonal'): kinds['other'] += 1; W.append(('other', m, p, None))
    print(f'm = {m}: patterns {len(found)}', dict(kinds), flush=True)
    everything = set()
    with get_context("spawn").Pool(int(sys.argv[1]), maxtasksperchild=1) as pool:
        for kind, _, p, data, real, sh, h, sec in pool.imap_unordered(job, W, 1):
            print(' ', kind, data or '', 'ranks', max(p), 'realisations', real, 'fifteen-point sets', len(sh), 'undecided', h, sec, 's', flush=True); everything |= set(sh); assert not h
    K = known(); names = Counter(K.get(x, 'NEW') for x in everything)
    print('fifteen-point sets:', len(everything), dict(names)); assert 'NEW' not in names
