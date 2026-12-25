"""Separately written check of extend.py: floating point, no shared code, another list of candidate points.

The n-point sets with seven distances are rebuilt from the distances in result.json by multidimensional scaling; those with
fewer distances are read from the table's data in a checkout of affinemess-website next to this repository.  At most 2b
of the distances from a new point y are new unless three are equal, so y is a circumcentre, or lies on two circles with
old radii about two of the first 2b + 2 points.  Equal means closer than 1e-7, different means further apart than 1e-4
(shortest squared distance 1); anything in between is counted as doubtful.

Usage: python3 check_numeric.py n N        compares with extend-n-N.json
"""
import json, os, sys
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from multiprocessing import Pool
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
LO, HI = 1e-7, 1e-4
n, N = int(sys.argv[1]), int(sys.argv[2])


def d2(P, Q):
    return ((P[:, None] - Q[None]) ** 2).sum(-1)


@lru_cache(None)
def root(c, i):
    import mpmath
    mpmath.mp.dps = 40
    z = mpmath.polyroots([mpmath.mpf(Fraction(a).numerator) / Fraction(a).denominator for a in c], maxsteps=500, extraprec=200)
    return float(sorted(w.real for w in z if abs(w.imag) < 1e-20)[i])


def load():
    out = []
    for ratios, pat, src in json.load(open(os.path.join(HERE, '..', '..', 'seven-distances', {11: 'eleven', 12: 'twelve'}[n], 'result.json'))):
        if any(isinstance(r, float) for r in ratios):        # rounded values in the file: polygon subsets, recognised by their size
            m, drop = next((m, d) for m, d in ((14, (0, 7)), (15, (0, 5, 10))) if abs(ratios[-1] - np.sin(np.pi * (m // 2) / m) ** 2 / np.sin(np.pi / m) ** 2) < 1e-2)
            t = 2 * np.pi * np.array([k for k in range(m) if k not in drop]) / m
            out.append(np.c_[np.cos(t), np.sin(t)] / (2 * np.sin(np.pi / m))); continue
        v = [float(Fraction(r)) if isinstance(r, str) else root(tuple(r[0]), r[1]) for r in ratios]
        D = np.zeros((n, n)); i, j = np.triu_indices(n, 1); D[i, j] = D[j, i] = np.array(v)[pat]
        J = np.eye(n) - 1 / n; w, V = np.linalg.eigh(-J @ D @ J / 2); P = V[:, -2:] * np.sqrt(w[-2:])
        assert np.abs(d2(P, P) - D).max() < 1e-7
        out.append(P)
    cats = json.load(open(os.path.join(HERE, '..', '..', '..', 'affinemess-website', 'tools', 'fixed-distances', 'data', 'applet_data.json')))['cats']
    for d in (6, 5):
        for it in cats[f'{n},{d}']['items']:
            P = np.array([[float(Fraction(c)) for c in p] for p in it['coords']]); D = d2(P, P)
            out.append(P / np.sqrt(D[D > 1e-9].min()))
    return out


def run(Y):
    doubt = 0
    def distinct(v):
        nonlocal doubt
        v = np.sort(np.ravel(v)); g = np.diff(v); doubt += int(((g > LO) & (g < HI)).sum())
        return v[np.r_[True, g > LO]]
    old = distinct(d2(Y, Y)[np.triu_indices(n, 1)]); b = 8 - len(old)
    pts = []
    for i, j, k in combinations(range(n), 3):
        A = 2 * np.array([Y[j] - Y[i], Y[k] - Y[i]])
        if abs(np.linalg.det(A)) > 1e-6:
            pts.append(np.linalg.solve(A, [Y[j] @ Y[j] - Y[i] @ Y[i], Y[k] @ Y[k] - Y[i] @ Y[i]]))
    R, S = np.meshgrid(old, old)
    for i, j in combinations(range(2 * b + 2), 2):
        e = Y[j] - Y[i]; L = e @ e; nv = np.array([-e[1], e[0]]); t = ((L + R - S) / (2 * L)).ravel(); h = R.ravel() / L - t * t
        doubt += int(((np.abs(h) > 1e-7) & (np.abs(h) < 1e-5)).sum()); h[np.abs(h) <= 1e-7] = 0   # tangent circles (the table has 10 digits)
        t, h = t[h >= 0], np.sqrt(h[h >= 0])
        for sg in (1, -1):
            pts += list(Y[i] + t[:, None] * e + sg * h[:, None] * nv)
    pts = np.array(pts); D = d2(pts, Y); keep = D.min(1) > 1e-6; pts, D = pts[keep], D[keep]
    C = []
    for p, row in zip(pts, D):
        new = np.sort(row[np.abs(row[:, None] - old).min(1) > HI])
        if (len(new) and 1 + (np.diff(new) > HI).sum() > b) or any(((p - q) ** 2).sum() < 1e-8 for q in C):
            continue
        C.append(p)
    if not C:
        return 0, n, 0, 0, doubt
    # exact classes of the new values, then a plain search for compatible sets with bit masks
    C = np.array(C); c = len(C); full = np.r_[d2(C, Y).ravel(), d2(C, C)[np.triu_indices(c, 1)], old]
    v = np.sort(full); g = np.diff(v); doubt += int(((g > LO) & (g < HI)).sum()); lab = v[np.r_[True, g > LO]]
    idx = lambda x: np.abs(np.asarray(x)[..., None] - lab).argmin(-1)
    oldset = set(idx(old).tolist()); bit = lambda ks: sum(1 << int(k) for k in set(ks) - oldset)
    own = [bit(r.tolist()) for r in idx(d2(C, Y))]; pair = [[0 if i == j else bit([int(k)]) for j, k in enumerate(r)] for i, r in enumerate(idx(d2(C, C) + np.eye(c)))]
    best, count, hexa = 0, 0, 0
    H = np.sort([1.0, 3, 4, 7, 9, 12, 13, 16])
    stack = [((), 0, 0)]
    while stack:
        S_, start, m = stack.pop()
        best = max(best, len(S_))
        if len(S_) == N - n:
            count += 1; X = np.r_[Y, C[list(S_)]]; q = distinct(d2(X, X)[np.triu_indices(N, 1)]); hexa += len(q) == 8 and np.abs(q / q[0] - H).max() < 1e-6
        for j in range(start, c):
            w = m | own[j]
            for i in S_:
                w |= pair[i][j]
            if w.bit_count() <= b:
                stack.append((S_ + (j,), j + 1, w))
    return c, n + best, count, hexa, doubt


if __name__ == '__main__':
    Y = load()
    with Pool() as p:
        res = p.map(run, Y, chunksize=8)
    print(f'{n}-point sets:', len(Y), ' largest set containing each:', sorted(Counter(r[1] for r in res).items()))
    print(f'completions to {N} points:', sum(r[2] for r in res), ' with the eight ratios of H2:', sum(r[3] for r in res), ' doubtful comparisons:', sum(r[4] for r in res))
    E = json.load(open(os.path.join(HERE, f'extend-{n}-{N}.json')))['sets']
    print('agrees with extend.py on (candidates, largest, completions), as multisets:',
          Counter((r['candidates'], r['largest'], r['completions']) for r in E) == Counter(r[:3] for r in res))
