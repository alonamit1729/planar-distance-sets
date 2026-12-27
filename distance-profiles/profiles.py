"""Distance profiles: for every point p of a finite planar set X with distances r_1 < ... < r_d, the profile of p is
m_p = (m_p(r_1), ..., m_p(r_d)), where m_p(r) is the number of points of X at distance r from p (the degree of p in
the graph of the distance r). Each profile sums to n - 1 and has at most d nonzero entries.

Three families of sets, the same statistics for each:

  table   every rigid set of the Fixed Distances table with d = 3..8 and n >= 2d - 1 (as in ../shortest-distances)
  best    the largest subsets of the triangular lattice found by ../shortest-distances/lattice_best.py (d <= 48)
  discs   the discs {z in Z[w] : |z|^2 <= R2} of the triangular lattice, with exact integer norms

Statistics per set: number of distinct profiles against the number of orbits of the symmetry group of the set
(two points in one orbit always have the same profile; "coincidence" = two points in different orbits with the same
profile); how many profiles are unimodal as functions of the distance (all entries, and nonzero entries only);
d_p = number of distances seen from p, relative to d; the largest entry; the ratio of sum_r m_p(r)^2 to its
Cauchy-Schwarz minimum (n-1)^2/d_p. For the discs also the law d_p/d ~ ((1 + |p|/R)/2)^2 and the universal prefix
m_p(N) = r(N) for N <= (R - |p|)^2 (r(N) = number of Eisenstein integers of norm N).

Writes profiles.log (and profiles.json: the profiles of the sets with g(d) points, d <= 8, and the coincidences).
Run: python3 profiles.py > profiles.log    (pip install numpy scipy; a checkout of alonamit1729/affinemess-website
next to this repository, as for ../shortest-distances/graphs.py; about 2 minutes)
"""
import collections, json, math, os, sys
import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'shortest-distances'))
from graphs import sets, classes  # noqa: E402

G = {3: 7, 4: 9, 5: 12, 6: 13, 7: 16, 8: 19}
W = complex(0.5, 3 ** 0.5 / 2)


def symmetries(z, tol=1e-6):
    """All isometries of the plane mapping the set z onto itself, as permutations."""
    c = z.mean(); w = z - c; r = np.abs(w); a = int(np.argmax(r)); out = []
    for b in range(len(z)):
        if abs(r[b] - r[a]) > tol * max(1, r[a]):
            continue
        for conj in (False, True):
            src = np.conj(w) if conj else w
            im = src * (w[b] / src[a])
            D = np.abs(im[:, None] - w[None, :]); perm = D.argmin(1)
            if D.min(1).max() < tol and len(set(perm.tolist())) == len(z):
                out.append(perm)
    return out


def orbit_labels(z):
    n = len(z); lab = list(range(n))

    def f(x):
        while lab[x] != x:
            x = lab[x]
        return x
    syms = symmetries(z)
    for p in syms:
        for i in range(n):
            a, b = f(i), f(int(p[i]))
            if a != b:
                lab[a] = b
    return [f(i) for i in range(n)], len(syms)


def unimodal(v):
    v = list(v); i = 0
    while i + 1 < len(v) and v[i + 1] >= v[i]:
        i += 1
    while i + 1 < len(v) and v[i + 1] <= v[i]:
        i += 1
    return i == len(v) - 1


def stats(M, z):
    """Statistics of a profile matrix M (n x d, columns in increasing distance) of the set z."""
    n, d = M.shape
    lab, nsym = orbit_labels(z)
    prof = collections.defaultdict(set)
    for i in range(n):
        prof[M[i].tobytes()].add(lab[i])
    coinc = [sorted(i for i in range(n) if M[i].tobytes() == k) for k, v in prof.items() if len(v) > 1]
    dp = (M > 0).sum(1)
    return dict(n=n, d=d, sym=nsym, orbits=len(set(lab)), profiles=len(prof), coincidences=coinc,
                partitions=len({tuple(sorted(r[r > 0].tolist())) for r in M}),
                unimodal=sum(unimodal(r) for r in M), unimodal_nz=sum(unimodal(r[r > 0]) for r in M),
                dp_min=int(dp.min()), dp_mean=float(dp.mean() / d), maxmult=int(M.max()),
                cs=float(np.mean((M.astype(np.int64) ** 2).sum(1) * dp / (n - 1) ** 2)))


def table():
    print('== table: rigid sets of the Fixed Distances table, d = 3..8, n >= 2d - 1 ==')
    print('cell     sets  coinc.sets  rows  unimodal  unimodal(nonzero)  min d_p  mean d_p/d  max mult  mean sum m^2/CS')
    S = collections.defaultdict(list); keep = {}
    for n, d, dim, card, z, lab in sets():
        if dim or d not in G or n < 2 * d - 1:
            continue
        R, lo, hi = classes(z, d)
        M = np.array([[int(np.sum(R[i] == k)) for k in range(1, d + 1)] for i in range(n)])
        s = stats(M, z); S[(n, d)].append(s)
        if n == G[d] or s['coincidences']:
            keep.setdefault('%d,%d' % (n, d), []).append(dict(card=card, label=lab, profiles=M.tolist(),
                                                               orbits=s['orbits'], coincidences=s['coincidences'],
                                                               coords=[[round(c.real, 9), round(c.imag, 9)] for c in z]))
    for (n, d), L in sorted(S.items(), key=lambda t: (t[0][1], t[0][0])):
        rows = sum(s['n'] for s in L)
        print('(%2d,%d) %5d %8d %9d %7d %12d %13d %10.2f %9d %12.3f' % (
            n, d, len(L), sum(1 for s in L if s['coincidences']), rows, sum(s['unimodal'] for s in L),
            sum(s['unimodal_nz'] for s in L), min(s['dp_min'] for s in L),
            sum(s['dp_mean'] * s['n'] for s in L) / rows, max(s['maxmult'] for s in L),
            sum(s['cs'] * s['n'] for s in L) / rows))
    print('\nprofiles of the sets with g(d) points (one line per orbit class of equal profiles: profile x how many points)')
    for key in sorted(keep, key=lambda k: tuple(map(int, k.split(',')))[::-1]):
        n, d = map(int, key.split(','))
        if n != G[d]:
            continue
        for it in keep[key]:
            c = collections.Counter(tuple(r) for r in it['profiles'])
            print(' (%s) #%d %s' % (key, it['card'], it['label'][:90]))
            for r in sorted(c, reverse=True):
                print('     %s  x%d' % (' '.join('%2d' % x for x in r), c[r]))
    return keep


def eis(points):
    """lattice_best.json writes a point as (a, b) = a + b*w^2, of norm a^2 - ab + b^2."""
    return np.array([a + b * W * W for a, b in points])


def best():
    print('\n== best: largest lattice sets of ../shortest-distances/lattice_best.json ==')
    B = json.load(open(os.path.join(HERE, '..', 'shortest-distances', 'lattice_best.json')))
    print('  d    n  sym orbits profiles coinc.pts unimodal(nonzero) min d_p  mean d_p/d  max mult  mean sum m^2/CS')
    for k in sorted(B, key=int):
        P = np.array(B[k]['points']); a, b = P[:, 0], P[:, 1]
        da = a[:, None] - a[None, :]; db = b[:, None] - b[None, :]; N = da * da - da * db + db * db  # basis 1, w^2
        vals = np.unique(N[N > 0]); d = len(vals)
        M = np.array([[int(np.sum(N[i] == v)) for v in vals] for i in range(len(P))])
        s = stats(M, eis(B[k]['points']))
        print('%3d %4d %4d %6d %8d %9d %10d %12d %11.2f %9d %12.3f' % (
            d, s['n'], s['sym'], s['orbits'], s['profiles'], sum(len(c) for c in s['coincidences']),
            s['unimodal_nz'], s['dp_min'], s['dp_mean'], s['maxmult'], s['cs']))


def r_eis(x):
    """r(N) = #{z in Z[w]: |z|^2 = N} for 0 <= N <= x."""
    r = np.zeros(x + 1, np.int64); m = int(2 * math.sqrt(x)) + 2
    for b in range(-m, m + 1):
        a = np.arange(-m, m + 1); N = a * a + a * b + b * b; N = N[N <= x]
        np.add.at(r, N, 1)
    return r


def disc(R2):
    m = int(2 * math.sqrt(R2)) + 3
    a, b = np.meshgrid(np.arange(-m, m + 1), np.arange(-m, m + 1)); a = a.ravel(); b = b.ravel()
    k = a * a + a * b + b * b <= R2
    return a[k], b[k]


def discs(R2s):
    print('\n== discs {z in Z[w]: |z|^2 <= R2} ==')
    print('  R2      n     d   d/n  profiles  orbits partitions unimodal(nonzero)  mean d_p/d  mean|d_p/d - ((1+rho)/2)^2|'
          '  prefix law  mean max mult  mean mult  mean sum m^2/CS')
    for R2 in R2s:
        a, b = disc(R2); n = len(a); x = 4 * R2
        M = np.zeros((n, x + 1), np.int32)
        for i in range(n):
            da = a - a[i]; db = b - b[i]; M[i] = np.bincount(da * da + da * db + db * db, minlength=x + 1)
        M[:, 0] = 0
        r = r_eis(x); rho = np.sqrt(a * a + a * b + b * b) / math.sqrt(R2)
        # prefix law: m_p(N) = r(N) for every N <= (R - |p|)^2, and m_p(N) = 0 for N > (R + |p|)^2
        ok = all(np.array_equal(M[i, :int(math.floor((math.sqrt(R2) - rho[i] * math.sqrt(R2)) ** 2 + 1e-9)) + 1][1:],
                                r[1:int(math.floor((math.sqrt(R2) - rho[i] * math.sqrt(R2)) ** 2 + 1e-9)) + 1])
                 and not M[i, int(math.floor((math.sqrt(R2) * (1 + rho[i])) ** 2 + 1e-9)) + 1:].any() for i in range(n))
        supp = M.sum(0) > 0; d = int(supp.sum()); Ms = M[:, supp]
        s = stats(Ms, a + b * W)
        dp = (Ms > 0).sum(1)
        print('%5d %6d %5d %5.3f %8d %7d %9d %12d %15.3f %20.3f %14s %12.1f %10.2f %12.3f' % (
            R2, n, d, d / n, s['profiles'], s['orbits'], s['partitions'], s['unimodal_nz'], s['dp_mean'],
            float(np.mean(np.abs(dp / d - ((1 + rho) / 2) ** 2))), ok, float(Ms.max(1).mean()),
            (n - 1) / float(dp.mean()), s['cs']))


if __name__ == '__main__':
    keep = table()
    best()
    discs([7, 13, 31, 49, 100, 300, 1000, 3000])
    json.dump(keep, open(os.path.join(HERE, 'profiles.json'), 'w'), separators=(',', ':'))
