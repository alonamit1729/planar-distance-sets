"""All planar sets X of N points with at most eight distances that contain an n-point set Y with at most seven
distances, for n = 11 or 12.  Exact arithmetic.

Y runs through the complete list of n-point sets with at most seven distances, up to similarity:
  * exactly seven: ../../seven-distances/{eleven,twelve}/result.json (2094 and 957 sets);
  * fewer: 68 and 15 sets, built here from their descriptions and counted.
Let q be the number of distances of Y and b = 8 - q.  A point y of X \\ Y has at most b new squared distances to Y.
If one value occurs three times, y is the circumcentre of three points of Y.  Otherwise at least n - 2b of its
distances are old; any n - 2b points of Y contain one of a few non-collinear "anchor" triples (the program fails if
not), and three old distances to them determine y linearly.  So the candidates are finitely many, in the field of Y.
Then every choice of N - n candidates with at most b new values in total is listed.

Floating point only proposes: which conjugate of an algebraic number is meant is certified by isolating intervals
(common_field), and similarity classes are compared by exact ratios and the matrix of distance ranks (exact_shape).

Usage: python3 extend.py n N [processes]     writes extend-n-N.json, prints a summary
"""
import json, os, sys, time
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations
from multiprocessing import Pool
from functools import cmp_to_key, lru_cache
import sympy as sp
if not __debug__:
    sys.exit('run without -O: the checks are assertions')
HERE = os.path.dirname(os.path.abspath(__file__))
SEVEN = os.path.join(HERE, '..', '..', 'seven-distances')
sys.path[:0] = [SEVEN, os.path.join(SEVEN, 'fourteen'), os.path.join(HERE, '..')]
import fewdist as fd
from partA import polygon

NAME = {11: 'eleven', 12: 'twelve'}
COUNT = {11: {7: 2094, 6: 64, 5: 4}, 12: {7: 957, 6: 14, 5: 1}}
FIELDS = {}


# ---- the sets Y --------------------------------------------------------------------------------------------------
@lru_cache(None)
def isolating(coeffs):
    """Isolating intervals of the real roots of an irreducible polynomial (leading coefficient first), in increasing order."""
    p = sp.Poly([sp.Rational(c) for c in coeffs], sp.Symbol('x'))
    assert p.is_irreducible
    return [(Fraction(int(a.p), int(a.q)), Fraction(int(b.p), int(b.q))) for (a, b), _ in p.intervals()]


def common_field(ratios):
    """Squared distances given separately, each as a rational or as (minimal polynomial, index of its real root),
    written as elements of one number field; returns (values, index of the real embedding).  PARI proposes the field, the
    embedding and the conjugates from 60-digit approximations; that they are the right ones is then checked exactly."""
    if all(isinstance(r, str) for r in ratios):
        return [Fraction(r) for r in ratios], 0
    import cypari2
    pari = cypari2.Pari()
    x, y = pari('x'), pari('y')                                              # y has lower priority than x
    def real(pol, i):
        return pari.polrootsreal(pol, precision=256)[i]
    pol = [None if isinstance(r, str) else pari.Pol([pari(c) for c in r[0]]) for r in ratios]
    pari.default('realprecision', 60)
    app = [pari(r) if isinstance(r, str) else real(p, r[1]) for r, p in zip(ratios, pol)]
    lcm = lambda p: pari.denominator(pari.content(p))
    k = max((i for i, p in enumerate(pol) if p is not None), key=lambda i: int(pari.poldegree(pol[i])))
    d = pari.poldegree(pol[k])
    den = lcm(pol[k])
    T = pari.simplify(den ** d * pari.subst(pol[k], x, x / den))            # monic integral: t = den * ratio_k
    t = den * app[k]
    for i, p in enumerate(pol):                                             # enlarge the field if it is too small
        if p is not None and len(pari.nfroots(pari.subst(T, x, y), p)) == 0:
            e = lcm(p); D = pari.poldegree(p); P = pari.simplify(e ** D * pari.subst(p, x, x / e))
            best = None
            for c in pari.polcompositum(T, P, 1):                           # c = [pol, a(theta), b(theta), k], theta = b + k a
                th = e * app[i] + c[3] * t
                if best is None or abs(pari.subst(c[0], x, th)) < best[0]:
                    best = (abs(pari.subst(c[0], x, th)), c[0], th)
            T, t = best[1], best[2]
    deg = int(pari.poldegree(T))
    f = tuple(Fraction(str(pari.polcoef(T, j))) for j in range(deg + 1))
    K = FIELDS.setdefault(f, None) or FIELDS.__setitem__(f, fd.NumberField(f)) or FIELDS[f]
    assert K.sympy_poly.is_irreducible
    roots = pari.polrootsreal(T, precision=256)
    emb = min(range(len(roots)), key=lambda j: abs(roots[j] - t))
    vals = []
    for r, p, a in zip(ratios, pol, app):
        if p is None:
            vals.append(K.element([Fraction(r)])); continue
        cand = [pari.lift(z) for z in pari.nfroots(pari.subst(T, x, y), p)]
        z = min(cand, key=lambda z: abs(pari.subst(z, y, roots[emb]) - a))
        v = K.element([Fraction(str(pari.polcoef(z, j, y))) for j in range(deg)])
        w = K.one - K.one                                                   # check: v is a root of its minimal polynomial
        for c in r[0]:
            w = w * v + Fraction(c)
        assert not w
        lo, hi = isolating(tuple(r[0]))[r[1]]                               # ... and the one with the given index
        assert K.sign(v - lo, emb) > 0 > K.sign(v - hi, emb)
        vals.append(v)
    return vals, emb


def approx_sorted(conf):
    K = next((c.K for c in (conf.A, conf.B, conf.C, *(x for p in conf.points for x in p)) if isinstance(c, fd.Alg)), None)
    ap = (lambda a: K.approx(a, conf.root)) if K else float
    D = sorted(conf.distances(), key=ap)
    return D, [ap(d) for d in D]


def shape(conf):
    """A readable name of the similarity class, for output: the ratios of the squared distances rounded to 6 decimals, and the
    canonical matrix of their ranks.  Comparisons in this program use exact_shape."""
    D, v = approx_sorted(conf)
    rk = {d: i for i, d in enumerate(D)}
    return (tuple(round(a / v[0], 6) for a in v),
            fd.canonical(tuple(rk[conf.d2(p, q)] for p, q in combinations(conf.points, 2)), named=True))


def sign(a, root):
    return a.K.sign(a, root) if isinstance(a, fd.Alg) else (a > 0) - (a < 0)


def exact_shape(conf):
    """Complete invariant up to similarity: the exact ratios of the squared distances to the smallest one, in increasing order
    (a rational, or a minimal polynomial and the index of the root), and the canonical matrix of the ranks of the distances."""
    D = sorted(conf.distances(), key=cmp_to_key(lambda a, b: sign(a - b, conf.root)))
    assert sign(D[0], conf.root) > 0
    rk = {d: i for i, d in enumerate(D)}
    return (tuple(fd.real_number_id(d / D[0], conf.root) for d in D),
            fd.canonical(tuple(rk[conf.d2(p, q)] for p, q in combinations(conf.points, 2)), named=True))


def ratio_text(r):
    return str(r[1]) if r[0] == 'Q' else f'root {r[1]} of {[str(c) for c in r[0]]}'


def sub(conf, keep):
    return fd.Configuration([conf.points[i] for i in keep], conf.A, conf.B, conf.C, conf.root)


def cores(n):
    out = []
    for k, (ratios, pattern, src) in enumerate(json.load(open(os.path.join(SEVEN, NAME[n], 'result.json')))):
        if any(isinstance(r, float) for r in ratios):
            continue                                                        # the hand-added subsets of regular polygons, below
        vals, emb = common_field(ratios)
        c = fd.place(tuple(pattern), vals)
        assert c is not None, k
        c.root = emb
        assert all(sign(b - a, emb) > 0 for a, b in zip([0] + vals, vals))   # ratios positive and increasing, so colours are ranks
        assert all(c.d2(p, q) == vals[k] for (p, q), k in zip(combinations(c.points, 2), pattern))
        out.append((f'{NAME[n]} {k}', c))
    seen = {}
    def add(name, c):
        assert len(c.points) == n
        seen.setdefault(exact_shape(c), (name, c))
    N = {}
    for m, centre in ((10, 1), (11, 0), (11, 1), (12, 0), (12, 1), (13, 0), (13, 1), (14, 0), (15, 0)):
        P = polygon(m, (), bool(centre))[0]
        if m + centre >= n:
            for S in combinations(range(m + centre), n):
                if 0 in S and (not centre or m in S):
                    key = min(tuple(sorted((s * i + r) % m for i in S if i < m)) for r in range(m) for s in (1, -1))
                    if (m, centre, key) not in N:
                        N[m, centre, key] = 1
                        c = sub(P, S)
                        if len(c.distances()) <= 7:
                            add(f'R{m}{"+c" if centre else ""} {S}', c)
    for pal in ([1, 3, 4, 7, 9, 12], [1, 3, 4, 7, 9, 13]):
        for c in fd.sets_with_distances(pal, n).values():
            add(f'lattice {pal}', c)
    have = {exact_shape(c) for _, c in out}
    assert len(have) == len(out)                                            # the listed sets are pairwise not similar
    out += [v for s, v in seen.items() if s not in have]
    got = Counter(len(c.distances()) for _, c in out)
    assert dict(got) == COUNT[n], got
    for _, c in out:                                                        # n different points of a real Euclidean plane
        assert len(set(c.points)) == n and sign(c.A, c.root) > 0 and sign(c.A * c.B - c.C * c.C, c.root) > 0
    return out



# ---- the extensions ----------------------------------------------------------------------------------------------
def extensions(conf, budget, need):
    """Candidates; every set of `need` of them within the budget; the largest number of them that fit together."""
    old = conf.distances()
    cand = list(fd.candidate_points(conf, budget).items())
    n, dist = len(cand), {}
    for i, j in combinations(range(n), 2):
        d = conf.d2(cand[i][0], cand[j][0])
        dist[i, j] = frozenset() if d in old else frozenset([d])
    hits, best = [], 0
    def search(chosen, total, req, pool):
        nonlocal best
        best = max(best, len(chosen))
        if len(chosen) == need:
            hits.append(tuple(chosen))
        for t, i in enumerate(pool):
            left = len(chosen) + len(pool) - t
            if left <= best and (left < need or len(chosen) >= need):
                return
            tot = total | req[i]
            nreq = {j: req[j] | dist[i, j] for j in pool[t + 1:]}
            nreq = {j: r for j, r in nreq.items() if len(tot | r) <= budget}
            search(chosen + [i], tot, nreq, list(nreq))
    search([], frozenset(), {i: c[1] for i, c in enumerate(cand)}, list(range(n)))
    return [c for c, _ in cand], hits, best


def job(a):
    name, conf, need = a
    t = time.time()
    q, n = len(conf.distances()), len(conf.points)
    cand, hits, best = extensions(conf, 8 - q, need)
    shapes = {}
    for h in hits:
        X = conf.with_points([cand[i] for i in h]); X.root = conf.root
        assert len(set(X.points)) == n + need and len(X.distances()) <= 8
        s = exact_shape(X); shapes.setdefault(s, [shape(X), 0])[1] += 1
    return {'set': name, 'distances': q, 'candidates': len(cand), 'largest': n + best, 'completions': len(hits),
            'sec': round(time.time() - t, 1)}, shapes


if __name__ == '__main__':
    t0 = time.time()
    n, N = int(sys.argv[1]), int(sys.argv[2])
    C = cores(n)
    print(f'{n}-point sets:', len(C), dict(Counter(len(c.distances()) for _, c in C)), f'{time.time() - t0:.0f}s', flush=True)
    res, shapes, names = [], defaultdict(int), {}
    with Pool(int(sys.argv[3]) if len(sys.argv) > 3 else os.cpu_count()) as pool:
        for r, s in pool.imap(job, [(a, c, N - n) for a, c in C], chunksize=4):
            res.append(r)
            for k, v in s.items():
                shapes[k] += v[1]; names[k] = v[0]
    print('candidates per set: at most', max(r['candidates'] for r in res), ' slowest set', max(r['sec'] for r in res), 's')
    print('largest set containing each:', sorted(Counter(r['largest'] for r in res).items()))
    print(f'completions to {N} points:', sum(shapes.values()), 'similarity classes:', len(shapes))
    H2 = fd.Configuration([(Fraction(a), Fraction(b)) for a in range(-2, 3) for b in range(-2, 3) if abs(a + b) <= 2],
                          Fraction(1), Fraction(1), Fraction(1, 2))
    sub_h2 = {exact_shape(sub(H2, S)) for S in combinations(range(19), N)}
    for (rat, _), v in sorted(shapes.items(), key=lambda x: (names[x[0]][0], -x[1])):
        print('  ', len(rat), '(' + ', '.join(map(ratio_text, rat)) + ')', 'found', v, 'times', '(in H2)' if (rat, _) in sub_h2 else '')
    json.dump({'sets': res, 'shapes': [[*names[k], v] for k, v in shapes.items()],
               'exact_ratios': [[ratio_text(r) for r in k[0]] for k in shapes]}, open(os.path.join(HERE, f'extend-{n}-{N}.json'), 'w'))
    print(f'{time.time() - t0:.0f}s')
