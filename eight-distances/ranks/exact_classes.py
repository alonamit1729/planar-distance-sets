"""extend.py names a similarity class by the matrix of distance ranks and the ratios of squared distances rounded to six decimals.  This checks
exactly that sets with the same name have the same ratios, for every completion of an 11-point set to 15 points: the ratios are the integers
of the name, or the ratios of the regular 14-gon or 15-gon with centre.  Every distance of a completion Y + S to 16 or 17 points occurs in a completion of Y to 15 points,
so this covers 16 and 17 as well.      python3 exact_classes.py PROCESSES"""
import sys
from collections import Counter
from multiprocessing import Pool
from leaves import HERE
import extend as E

MINPOLY = {15: (1, 4, -4, -1, 1), 14: (1, -2, -1, 1)}      # of 2 cos(2 pi/n), constant term first


def polygon_ratios(r, rounded):
    """r: the exact ratios.  One of them must be 2 + c with c = 2 cos(2 pi/n), and all of them ratios of the n-gon with centre."""
    import math
    for n, f in MINPOLY.items():
        c0 = 2 * math.cos(2 * math.pi / n)
        for x, a in zip(r, rounded):
            if abs(a - 2 - c0) < 1e-5:
                c = x - 2; v = 0 * c
                for q in reversed(f): v = v * c + q
                if v: continue                             # exact: c is the root of f next to 2 cos(2 pi/n)
                t = [2 + 0 * c, c]
                while len(t) <= n // 2: t.append(c * t[-1] - t[-2])
                ok = [(2 - u) / (2 - c) for u in t[1:]] + [1 / (2 - c)]
                return n if all(any(x == y for y in ok) for x in r) else None
    return None


def job(a):
    name, conf = a; cand, hits, _ = E.extensions(conf, 8 - len(conf.distances()), 4); out = Counter(); seen = {}
    for h in hits:
        X = conf.with_points([cand[i] for i in h]); X.root = conf.root; key = frozenset(X.distances())
        if key not in seen:
            D, v = E.approx_sorted(X); r = [d / D[0] for d in D]; w = [round(x / v[0], 6) for x in v]
            seen[key] = 'integers' if all(x == int(y) for x, y in zip(r, w)) else polygon_ratios(r, w)
        out[seen[key]] += 1
    return out


if __name__ == '__main__':
    with Pool(int(sys.argv[1])) as p: print('completions to 15 points by exact ratios:', dict(sum(p.imap_unordered(job, E.cores(11), 4), Counter())))
