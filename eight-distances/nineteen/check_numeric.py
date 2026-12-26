"""Separately written check of extend13.py, sharing no code with it and using another list of candidate points.

Each 13-point set is rebuilt in floating point from its distances (classical multidimensional scaling; the regular
polygons from cosines).  Of the 13 distances from a new point y, either three are equal (y is a circumcentre), or
at most 2b <= 4 are new, so among any six points of Y two are at old distances: y is an intersection of two circles
with old radii about two of six fixed points.  Points are kept when they add at most b values.
Two squared distances count as equal below 1e-7 and different above 1e-4 (the shortest being 1); a difference in
between would be reported ("doubtful"), so rounding cannot decide anything silently.

Usage: python3 check_numeric.py             reads ../../seven-distances/thirteen/result.json
"""
import json, os, sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
LO, HI = 1e-7, 1e-4
doubtful = 0


def classes(old, d):
    """True where d is within LO of a value of old; counts the doubtful comparisons."""
    global doubtful
    gap = np.abs(np.asarray(d)[..., None] - np.asarray(old)).min(-1)
    doubtful += int(((gap > LO) & (gap < HI)).sum())
    return gap <= LO


def distinct(v):
    global doubtful
    v = np.sort(np.ravel(v))
    if not len(v):
        return []
    g = np.diff(v)
    doubtful += int(((g > LO) & (g < HI)).sum())
    return list(v[np.r_[True, g > LO]])


def d2(P, Q):
    return ((P[:, None] - Q[None]) ** 2).sum(-1)


def root(r):
    if isinstance(r, str):
        return float(r)
    z = np.roots([float(Fraction(c)) for c in r[0]])
    return sorted(x.real for x in z if abs(x.imag) < 1e-9)[r[1]]


def from_ranks(values, pattern, n=13):
    D = np.zeros((n, n))
    for (i, j), c in zip(combinations(range(n), 2), pattern):
        D[i, j] = D[j, i] = values[c]
    J = np.eye(n) - 1 / n
    w, V = np.linalg.eigh(-J @ D @ J / 2)
    P = V[:, -2:] * np.sqrt(w[-2:])
    assert np.abs(d2(P, P) - D).max() < 1e-7, np.abs(d2(P, P) - D).max()
    return P


def gon(n, centre):
    t = 2 * np.pi * np.arange(n) / n
    P = np.c_[np.cos(t), np.sin(t)] / (2 * np.sin(np.pi / n))
    return np.r_[P, [[0, 0]]] if centre else P


def candidates(Y, old, b):
    global doubtful
    pts = []
    for i, j, k in combinations(range(13), 3):
        A = 2 * np.array([Y[j] - Y[i], Y[k] - Y[i]])
        if abs(np.linalg.det(A)) > 1e-6:
            pts.append(np.linalg.solve(A, [Y[j] @ Y[j] - Y[i] @ Y[i], Y[k] @ Y[k] - Y[i] @ Y[i]]))
    for i, j in combinations(range(6), 2):
        e = Y[j] - Y[i]; L = e @ e; nv = np.array([-e[1], e[0]])
        for r in old:
            for s in old:
                t = (L + r - s) / (2 * L)
                h = r / L - t * t
                if abs(h) < 1e-11:          # tangent circles: a rounding error in h would be magnified by the root
                    pts.append(Y[i] + t * e)
                    continue
                doubtful += abs(h) < 1e-5
                if h > 0:
                    pts += [Y[i] + t * e + sg * np.sqrt(h) * nv for sg in (1, -1)]
    pts = np.array(pts)
    D = d2(pts, Y)
    good = []
    for p, row in zip(pts[D.min(1) > 1e-6], D[D.min(1) > 1e-6]):
        # loose test first, so that a point displaced by rounding is not lost
        g = np.abs(row[:, None] - np.array(old)).min(1)
        if len(distinct_quiet(row[g > HI])) > b:
            continue
        if all(((p - q) ** 2).sum() > 1e-6 for q in good):
            good.append(p)
    return good


def distinct_quiet(v):
    v = np.sort(v)
    return v[np.r_[True, np.diff(v) > HI]] if len(v) else v


def run(Y, need=6):
    old = distinct(d2(Y, Y)[np.triu_indices(13, 1)])
    b = 8 - len(old)
    assert len(old) in (6, 7)
    C = candidates(Y, old, b)
    n = len(C)
    if not n:
        return 0, 13, []
    CY = d2(np.array(C), Y); CC = d2(np.array(C), np.array(C))
    assert classes(old, CY).shape == (n, 13)
    # compatible sets, built one point at a time from all smaller ones (no pruning by size)
    level = [(i,) for i in range(n)]
    best, hits = 0, []
    while level:
        keep = []
        for S in level:
            v = np.r_[CY[list(S)].ravel(), [CC[i, j] for i, j in combinations(S, 2)]]
            if len(distinct(np.r_[old, v])) <= 8:
                keep.append(S)
        if keep:
            best = len(keep[0])
            if best == need:
                hits = keep
        ok = set(keep)
        level = [S + (j,) for S in keep for j in range(S[-1] + 1, n) if all(S[:t] + S[t + 1:] + (j,) in ok for t in range(len(S)))]
    return n, 13 + best, [np.r_[Y, np.array(C)[list(S)]] for S in hits]


def is_hexagon(X):
    """X is similar to H2: the point nearest the centroid is a centre with six points at distance 1, six at sqrt 3,
    six at 2, at angles multiple of 60 degrees within each ring, and the rings 30, 0 degrees apart."""
    X = X - X.mean(0)
    D = d2(X, X); X = X / np.sqrt(D[D > 1e-6].min())
    r = np.sqrt((X ** 2).sum(1)); o = np.argsort(r); X, r = X[o], r[o]
    if np.abs(r - np.r_[0, [1] * 6, [3 ** .5] * 6, [2] * 6]).max() > 1e-6:
        return False
    z = X[:, 0] + 1j * X[:, 1]; u = (z / z[1])[1:]
    want = np.exp(1j * np.pi / 3 * np.arange(6))
    H = np.r_[want, want * np.exp(1j * np.pi / 6) * 3 ** .5, 2 * want]
    return all(np.abs(u - h).min() < 1e-6 for h in H)


if __name__ == '__main__':
    sets = []
    for ratios, pattern, _ in json.load(open(os.path.join(HERE, '..', '..', 'seven-distances', 'thirteen', 'result.json'))):
        sets.append(from_ranks([root(r) for r in ratios], pattern))
    # the three sets with six distances; the lattice one is the centred hexagram: centre, 6 at 1, 6 at sqrt 3
    w = np.exp(1j * np.pi / 3 * np.arange(6)); z = np.r_[0, w, w * np.exp(1j * np.pi / 6) * 3 ** .5]
    sets += [gon(13, False), gon(12, True), np.c_[z.real, z.imag]]
    res = [run(Y) for Y in sets]
    X = [x for r in res for x in r[2]]
    print('sets:', len(sets), ' candidates per set:', min(r[0] for r in res), 'to', max(r[0] for r in res))
    print('largest set containing each:', sorted(Counter(r[1] for r in res).items()))
    print('nineteen-point completions:', len(X), ' similar to H2:', sum(map(is_hexagon, X)))
    print('doubtful comparisons:', doubtful)
    mine = [(r['candidates'], r['largest'], r['nineteen']) for r in json.load(open(os.path.join(HERE, 'extend13.json')))]
    print('candidate counts, sizes and completions agree with extend13.json as multisets:',
          Counter(mine) == Counter((r[0], r[1], len(r[2])) for r in res))
