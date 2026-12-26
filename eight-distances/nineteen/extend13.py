"""Every set X with at least 19 points and at most eight distances that contains a 13-point set Y with at
most seven distances.  Exact arithmetic.

Y runs through the 330 sets with exactly seven distances (../../seven-distances/thirteen/result.json) and the
three with exactly six (the regular 13-gon, the regular 12-gon with its centre, a lattice piece).  A point of
X \\ Y has at most b = 8 - |distances of Y| new squared distances to Y, and all of X \\ Y together create at
most b new values.  `candidate_points` (seven-distances/fewdist.py) lists the possible points: a new value taken
three times makes the point a circumcentre; otherwise at least 13 - 2b >= 9 distances are old, no nine points
of Y are collinear (checked), and three old distances to non-collinear points determine the point linearly.

Usage: python3 extend13.py [processes]      writes extend13.json and prints a summary
"""
import json, os, sys, time
from collections import Counter
from fractions import Fraction
from itertools import combinations
from multiprocessing import Pool
HERE = os.path.dirname(os.path.abspath(__file__))
SEVEN = os.path.join(HERE, '..', '..', 'seven-distances')
sys.path[:0] = [SEVEN, os.path.join(SEVEN, 'fourteen'), os.path.join(HERE, '..')]
import fewdist as fd
from partA import polygon

H2 = [(a, b) for a in range(-2, 3) for b in range(-2, 3) if abs(a + b) <= 2]
LATTICE6 = ('1', '3', '4', '7', '9', '12')


def lattice_conf(points):
    return fd.Configuration([(Fraction(a), Fraction(b)) for a, b in points], Fraction(1), Fraction(1), Fraction(1, 2))


def ranks(conf):
    """Matrix of distance ranks (upper triangle), with the distances ordered by size."""
    xy = conf.xy()
    val = {}
    for (i, p), (j, q) in combinations(enumerate(conf.points), 2):
        val.setdefault(conf.d2(p, q), (xy[i][0] - xy[j][0]) ** 2 + (xy[i][1] - xy[j][1]) ** 2)
    order = {d: k for k, d in enumerate(sorted(val, key=val.get))}
    return tuple(order[conf.d2(p, q)] for p, q in combinations(conf.points, 2))


def shape(conf):
    return fd.canonical(ranks(conf), named=True)


def cores():
    """[(name, Configuration)]: the 333 sets.  The nine lying in regular polygons are built directly and matched
    with result.json by their matrices of distance ranks."""
    out, rest = [], []
    for k, (ratios, pattern, _) in enumerate(json.load(open(os.path.join(SEVEN, 'thirteen', 'result.json')))):
        if all(isinstance(r, str) for r in ratios):
            c = fd.place(tuple(pattern), [Fraction(r) for r in ratios])
            assert c is not None
            out.append((f'rational {k}', c))
        else:
            rest.append(tuple(pattern))
    poly = [(f'R15 minus vertices 0,{j}', polygon(15, (0, j))[0]) for j in range(1, 8)]
    poly += [('R14 minus a vertex', polygon(14, (0,))[0]), ('R13 with centre minus a vertex', polygon(13, (0,), True)[0])]
    assert sorted(shape(c) for _, c in poly) == sorted(rest) and len(rest) == 9
    six = [('R13', polygon(13)[0]), ('R12 with centre', polygon(12, (), True)[0])]
    found = fd.sets_with_distances([int(x) for x in LATTICE6], 13)
    lat = [c for c in found.values() if len(c.distances()) == 6]
    assert len(lat) == 1
    six.append(('lattice, six distances', lat[0]))
    return out + poly + six


def extensions(conf, budget, need):
    """All sets of `need` candidates creating at most `budget` new values in total, and the largest number of
    candidates that fit together."""
    old = conf.distances()
    cand = list(fd.candidate_points(conf, budget).items())
    n = len(cand)
    dist = {}
    for i, j in combinations(range(n), 2):
        d = conf.d2(cand[i][0], cand[j][0])
        dist[i, j] = frozenset() if d in old else frozenset([d])
    hits, best = [], 0

    def search(chosen, new, pool):
        nonlocal best
        best = max(best, len(chosen))
        if len(chosen) == need:
            hits.append(tuple(chosen))
        for t, i in enumerate(pool):
            if len(chosen) + len(pool) - t < max(best + 1, 0) and len(chosen) + len(pool) - t < need:
                return
            total = new[0] | new[1][i]
            nxt, req = [], {}
            for j in pool[t + 1:]:
                r = new[1][j] | dist[i, j]
                if len(total | r) <= budget:
                    nxt.append(j); req[j] = r
            search(chosen + [i], (total, req), nxt)

    search([], (frozenset(), {i: cand[i][1] for i in range(n)}), list(range(n)))
    return [c for c, _ in cand], hits, best


def job(a):
    name, conf = a
    q = len(conf.distances())
    assert len(set(conf.points)) == 13 and q in (6, 7)
    cand, hits, best = extensions(conf, 8 - q, 6)
    shapes = Counter()
    for h in hits:
        X = conf.with_points([cand[i] for i in h])
        D = X.distances()
        assert len(X.points) == len(set(X.points)) == 19 and len(D) <= 8
        rational = all(isinstance(d, (int, Fraction)) for d in D)
        lo = min(D) if rational else None
        ratios = tuple(str(d / lo) for d in sorted(D)) if rational else 'irrational'
        shapes[json.dumps([ratios, shape(X)])] += 1
    return {'set': name, 'distances': q, 'candidates': len(cand), 'largest': 13 + best, 'nineteen': len(hits),
            'shapes': dict(shapes)}


if __name__ == '__main__':
    t0 = time.time()
    C = cores()
    print('13-point sets:', len(C), Counter(len(c.distances()) for _, c in C), f'{time.time() - t0:.0f}s', flush=True)
    with Pool(int(sys.argv[1]) if len(sys.argv) > 1 else os.cpu_count()) as pool:
        res = pool.map(job, C, chunksize=1)
    target = json.dumps([[str(v) for v in (1, 3, 4, 7, 9, 12, 13, 16)], shape(lattice_conf(H2))])
    shapes = Counter()
    for r in res:
        shapes.update(r.pop('shapes'))
    json.dump(res, open(os.path.join(HERE, 'extend13.json'), 'w'), indent=0)
    print('candidates per set:', min(r['candidates'] for r in res), 'to', max(r['candidates'] for r in res))
    print('largest set containing each:', sorted(Counter(r['largest'] for r in res).items()))
    for r in res:
        if not r['set'].startswith('rational'):
            print('  ', r['set'], '->', r['largest'])
    print('nineteen-point completions:', sum(shapes.values()), 'in', len(shapes), 'similarity class(es)')
    print('every one similar to H2:', set(shapes) == {target}, f'{time.time() - t0:.0f}s')
