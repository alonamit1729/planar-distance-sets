"""The graph of shortest distances of every set in the Fixed Distances table.

For a finite planar set X let G(X) be the graph on X whose edges are the pairs at the smallest distance of X
(the "minimum distance graph", or "penny graph"). This script builds G(X) for every set of the table that has
coordinates and writes, per cell (n, d) and kind (rigid, or a family of dimension k):

  summary.json   counts: connected, has an isolated point, triangle-free, edges against Harborth's bound,
                 G infinitesimally rigid as a bar framework, one triangle patch covers X, degrees on and
                 inside the convex hull
  special.txt    the sets behind the statements of the note: disconnected or triangle-free sets with n >= 2d,
                 isolated interior points with n >= 2d - 1

Input: a checkout of alonamit1729/affinemess-website next to this repository (or $AFFINEMESS_WEBSITE):
data/applet_data.json with its catalogs (all cells except column d = 7 for 6 <= n <= 13), and the d = 7 lists
data/catalogs/d7/n<n>.txt.gz for 7 <= n <= 13. The cell (6,7) is left out (its list has 1.65 million sets; n <= d).

Distances are computed in floating point from the coordinates (12 or more significant digits) and split into d
classes at the d - 1 largest gaps of the sorted values; the script checks that every set has a clean split
(largest gap inside a class below 1e-7, smallest gap between classes above 1e-6 and 20 times the former),
so the graph G is exact. The rigidity rank of G is a floating-point rank (tolerance 1e-8).

Run: python3 graphs.py      (pip install numpy scipy; about a minute)
"""
import collections, gzip, json, math, os, re, sys
import numpy as np
from scipy.spatial import ConvexHull

HERE = os.path.dirname(os.path.abspath(__file__))
WEB = os.environ.get('AFFINEMESS_WEBSITE', os.path.join(HERE, '..', '..', 'affinemess-website'))
FD = os.path.join(WEB, 'tools', 'fixed-distances')
sys.path.insert(0, FD)
import datautil  # noqa: E402  (the website's loader: restores the items of the big cells from data/catalogs)

W = complex(0.5, 3 ** 0.5 / 2)


def num(s):
    """A coordinate: a decimal, or a closed form as the table writes it (e.g. '√3/2', 'cos(2π·2/9)')."""
    try:
        return float(s)
    except ValueError:
        pass
    t = s.replace('−', '-').replace('·', '*').replace('π', 'pi').replace('^', '**')
    t = re.sub(r'√(\d+)', r'sqrt(\1)', t).replace('√', 'sqrt')
    t = re.sub(r'(\d|\))(?=(pi|sqrt|cos|sin|\())', r'\1*', t)
    return float(eval(t, {'__builtins__': {}, 'pi': math.pi, 'sqrt': math.sqrt, 'cos': math.cos, 'sin': math.sin}))


def point(src, t):
    """A point of a d = 7 list line (format in the header of each list)."""
    if src == 'tri':
        a, b = map(int, t.split(',')); return a + b * W
    if src == 'sq':
        a, b = map(int, t.split(',')); return complex(a, b)
    if src.startswith('cyc'):
        M = int(src[3:])
        return 0j if t == 'o' else sum(np.exp(2j * np.pi * int(k) / M) for k in t.split('+'))
    a, b = map(num, t.split(',')); return complex(a, b)


def sets():
    """Yield (n, d, dim, card, z, label) for every set with coordinates."""
    D = datautil.load(os.path.join(FD, 'data', 'applet_data.json'))
    for key, cat in D['cats'].items():
        n, d = map(int, key.split(','))
        if n < 5 or (d == 7 and 6 <= n <= 13):
            continue
        for i, it in enumerate(cat['items']):
            z = np.array([complex(num(a), num(b)) for a, b in it['coords']])
            yield n, d, it['dim'], i + 1, z, it['label']
    for n in range(7, 14):
        lines = (l for l in gzip.open(os.path.join(FD, 'data', 'catalogs', 'd7', 'n%d.txt.gz' % n), 'rt') if l[0] != '#')
        for i, l in enumerate(lines):
            f = l.split(); src = f[1].split(':')[0]
            dim = 0 if f[0] in 'RS' else int(f[0][1])
            if src in ('fam', 'table', 'num'):
                src = 'dec'
            yield n, 7, dim, i + 1, np.array([point(src, t) for t in f[2:]]), f[1]


def classes(z, d):
    """Distance-class matrix R (0 on the diagonal, 1 = shortest, ..., d = diameter) and the split quality."""
    n = len(z); Dm = np.abs(z[:, None] - z[None, :]); iu = np.triu_indices(n, 1)
    v = np.sort(Dm[iu]); g = np.diff(v) / v[-1]
    cut = np.sort(np.argsort(g)[::-1][:d - 1])
    inside = np.delete(g, cut); lo = inside.max() if len(inside) else 0.0
    hi = g[cut].min() if len(cut) else 1.0
    R = np.searchsorted((v[cut] + v[cut + 1]) / 2, Dm) + 1
    np.fill_diagonal(R, 0)
    return R, lo, hi


def components(A):
    n = len(A); lab = [-1] * n; c = 0
    for s in range(n):
        if lab[s] < 0:
            st = [s]; lab[s] = c
            while st:
                x = st.pop()
                for y in np.nonzero(A[x])[0]:
                    if lab[y] < 0:
                        lab[y] = c; st.append(y)
            c += 1
    return sorted(collections.Counter(lab).values())


def harborth(n):
    """Harborth (1974): a penny graph on n vertices has at most floor(3n - sqrt(12n - 3)) edges."""
    return math.floor(3 * n - math.sqrt(12 * n - 3) + 1e-9)


def rigidity_rank(z, E):
    n = len(z); M = np.zeros((len(E), 2 * n))
    for r, (i, j) in enumerate(E):
        v = z[i] - z[j]
        M[r, 2 * i], M[r, 2 * i + 1], M[r, 2 * j], M[r, 2 * j + 1] = v.real, v.imag, -v.real, -v.imag
    return int(np.linalg.matrix_rank(M, tol=1e-8)) if E else 0


def triangle_patch(A):
    """Largest number of vertices covered by one edge-connected cluster of triangles of G; number of triangles."""
    n = len(A)
    T = [(i, j, k) for i in range(n) for j in range(i + 1, n) if A[i, j] for k in range(j + 1, n) if A[i, k] and A[j, k]]
    if not T:
        return 0, 0
    par = list(range(len(T)))

    def f(x):
        while par[x] != x:
            par[x] = par[par[x]]; x = par[x]
        return x
    seen = {}
    for t, (i, j, k) in enumerate(T):
        for e in ((i, j), (i, k), (j, k)):
            if e in seen:
                par[f(t)] = f(seen[e])
            else:
                seen[e] = t
    cl = collections.defaultdict(set)
    for t, tr in enumerate(T):
        cl[f(t)].update(tr)
    return max(map(len, cl.values())), len(T)


def boundary(z):
    """Indices of the points on the boundary of the convex hull (vertices and points on its edges)."""
    P = np.c_[z.real, z.imag]
    try:
        H = ConvexHull(P)
    except Exception:  # collinear
        return set(range(len(z)))
    return {k for k in range(len(z)) if any(abs(np.dot(q[:2], P[k]) + q[2]) < 1e-7 for q in H.equations)}


def main():
    S = collections.defaultdict(lambda: collections.defaultdict(float))
    special = []; worst = (0.0, float("inf"))
    for n, d, dim, card, z, lab in sets():
        R, lo, hi = classes(z, d)
        worst = (max(worst[0], lo), min(worst[1], hi / max(lo, 1e-300)))
        assert lo < 1e-7 and hi > 1e-6 and hi > 20 * lo, (n, d, card)
        A = R == 1; deg = A.sum(1); e = int(deg.sum()) // 2
        E = [(a, b) for a in range(n) for b in range(a + 1, n) if A[a, b]]
        comp = components(A); patch, ntri = triangle_patch(A); bd = boundary(z)
        rr = rigidity_rank(z, E)
        s = S['%d,%d,%d' % (n, d, dim)]
        s['sets'] += 1
        s['connected'] += len(comp) == 1
        s['isolated_point'] += bool((deg == 0).any())
        s['triangle_free'] += ntri == 0
        s['max_degree'] = max(s['max_degree'], int(deg.max()))
        s['max_edges'] = max(s['max_edges'], e); s['harborth'] = harborth(n)
        s['at_harborth'] += e == harborth(n)
        s['G_rigid'] += rr == 2 * n - 3
        s['patch_covers'] += patch == n
        s['interior_points'] += n - len(bd); s['points'] += n
        s['interior_degree_sum'] += sum(int(deg[k]) for k in range(n) if k not in bd)
        s['boundary_degree_sum'] += sum(int(deg[k]) for k in bd)
        for p in np.nonzero(deg == 0)[0]:
            if p not in bd and n >= 2 * d - 1:
                special.append('isolated interior point, n >= 2d-1: (%d,%d) card %d, %d distances from it: %s'
                               % (n, d, card, len(set(R[p]) - {0}), lab[:80]))
        if n >= 2 * d and len(comp) > 1:
            special.append('disconnected, n >= 2d: (%d,%d) card %d, components %s: %s' % (n, d, card, comp, lab[:80]))
        if n >= 2 * d and ntri == 0:
            special.append('triangle-free, n >= 2d: (%d,%d) card %d, components %s: %s' % (n, d, card, comp, lab[:80]))
        if dim > 0 and rr == 2 * n - 3:
            special.append('ERROR: family with rigid G: (%d,%d) card %d' % (n, d, card))
    out = {k: {a: (int(b) if float(b).is_integer() else b) for a, b in v.items()} for k, v in S.items()}
    json.dump(dict(sorted(out.items(), key=lambda kv: tuple(map(int, kv[0].split(','))))), open(os.path.join(HERE, 'summary.json'), 'w'), indent=1)
    open(os.path.join(HERE, 'special.txt'), 'w').write('\n'.join(sorted(special)) + '\n')
    print('sets:', sum(v['sets'] for v in S.values()), ' worst split: gap inside a class %.1e, ratio %.1e' % worst)


if __name__ == '__main__':
    main()
