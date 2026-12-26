"""The 14-point sets found by curves.py (and seven.py, eight.py, nine.py, whose sets are none or pieces of the 16-gon) compared with sets-14.json.   python3 hits.py curves-*.jsonl.gz squares.jsonl.gz

A hit is numerical.  Its rank matrix M is that of the clusters of its distances (gaps above 1e-6).  If X is a true set with eight distances near it, X has the same
clusters, so its rank matrix is M.
  * If some 11 points have at most seven ranks in M, X is in the list by ../extensions/extend.py 11 14.
  * In general: every hit is a piece of a regular polygon, possibly with its centre.  K is the realisation of its pattern, so it is exactly this piece, and every
    other point is determined exactly by two old distances or as a centre, so X is exactly the hit.
Every hit must have the matrix and, to 1e-5, the ratios of a listed set.  Also a control: every listed set without 11 such points must be hit."""
import gzip, json, math, os, sys
from collections import Counter
from itertools import combinations
import numpy as np
from leaves import HERE, fd
L = {(tuple(p)): (r, n) for r, p, n in json.load(open(os.path.join(HERE, 'sets-14.json')))}


def matrix(P):
    E = list(combinations(range(len(P)), 2)); d = [math.dist(P[a], P[b]) for a, b in E]; s = sorted(d); c = [s[0]]
    for a, b in zip(s, s[1:]):
        if b - a > 1e-6: c.append(b)
    return [max(i for i, x in enumerate(c) if x <= y + 1e-9) for y in d], [(x / c[0]) ** 2 for x in c]


def eleven(p):
    """Do three points meet all pairs of some rank?"""
    E = list(combinations(range(14), 2)); by = {}
    for e, x in zip(E, p): by.setdefault(x, []).append(e)
    def cover(F, k): return not F or (k > 0 and any(cover([e for e in F if v not in e], k - 1) for v in F[0]))
    return any(cover(F, 3) for F in by.values())


def polygon_piece(P):
    """(M, number of centres) if P consists of vertices of a regular M-gon and possibly its centre, up to 1e-5."""
    P = np.array(P)
    for i, j, k in combinations(range(6), 3):
        A = 2 * np.array([P[j] - P[i], P[k] - P[i]])
        if abs(np.linalg.det(A)) < 1e-9: continue
        o = np.linalg.solve(A, [P[j] @ P[j] - P[i] @ P[i], P[k] @ P[k] - P[i] @ P[i]]); R = np.hypot(*(P - o).T); r = R.max(); on = abs(R - r) < 1e-6; c = R < 1e-6
        if (on | c).all():
            for M in (13, 14, 15, 16, 17):
                t = np.arctan2(*(P[on] - o).T) * M / (2 * math.pi); t = t - t[0]
                if abs(t - np.round(t)).max() < 1e-5: return M, int(c.sum())
    raise AssertionError('not a piece of a regular polygon')


if __name__ == '__main__':
    must = {p for p in L if not eleven(p)}; print('listed', len(L), 'without 11 points with at most 7 distances', Counter(L[p][1] for p in must)); got = Counter(); H = set(); new = 0; cache = {}; poly = Counter()
    for f in sys.argv[1:]:
        R = list(map(json.loads, gzip.open(f, 'rt') if f.endswith('.gz') else open(f))); dims = Counter()
        for r in R:
            m = next(m for m in range(5, 15) if m * (m - 1) // 2 == len(r['p'])); need = 14 - m
            assert 'error' not in r
            if 'special' in r: dims[r['special']] += 1; continue
            if r.get('squares'): dims['two squares'] += 1; continue
            dims[r['dim']] += 1
            if r['dim'] == 1:                                                            # too few points exist for every K of a curve
                assert r['k'] >= 7 and (r['k'] == 8 and len(r['generic']) < need or r['generic'] == [] or all(c is not None and c < need for c in r['counts'])), r['p']
        print(f, 'patterns', len(R), 'by dimension', dict(dims), 'realisations tried', sum(r.get('K', 0) for r in R))
        for r in R:
            for h in r.get('hits', []):
                M, q = matrix(h); key = tuple(M); poly[polygon_piece(h)] += 1
                if key not in cache: cache[key] = tuple(fd.canonical(key, named=True))
                p = cache[key]
                if len(q) < 8: got['fewer distances'] += 1; continue
                if p not in L or any(abs(a - b) > 1e-4 for a, b in zip(q, L[p][0])): new += 1; print('NEW', f, r['p'], q, M); continue
                got[L[p][1], p in must] += 1; H.add(p)
    print('hits as pieces of regular polygons (M, centre)', dict(poly))
    print('hits (name, must be hit)', dict(got), 'new', new)
    print('of the sets that must be hit', len(must & H), 'are; missing', Counter(L[p][1] for p in must - H))
