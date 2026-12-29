"""Which congruences of a one-parameter family are persistent symmetries?

For every one-parameter family of the Fixed Distances table (cells/fam_n_d.json in a checkout of
affinemess-website next to this repo, or $AFFINEMESS_WEBSITE), trace the family a few steps and
classify each comparison (two pairs e, e' of the same colour):
  direct : u = (x'-y')/(x-y) constant along the flex   (a persistent rotation/translation)
  mirror : mu = (x'-y')/conj(x-y) constant in a common frame.  Changing the frame by z -> a z + b
           multiplies every mu by a/conj(a), so a set of comparisons is mirror in ONE frame iff their
           normalized functions mu(t)/mu(t0) coincide.  We take the largest such group (best frame).
  other  : the rest (neither).  Theorem 7 of the note: only these can be numerous (>> n^3).
A family is 'reflective' if other == 0."""
import json, glob, itertools, os, sys
import numpy as np

CELLS = os.path.join(os.environ.get('AFFINEMESS_WEBSITE',
        os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'affinemess-website')),
        'tools', 'fixed-distances', 'cells')

def normalize(P):
    z = P[:, 0] + 1j * P[:, 1]
    return (z - z[0]) / (z[1] - z[0])

def residual(x, n, classes):
    z = np.concatenate([[0, 1], x[:n - 2] + 1j * x[n - 2:]])
    r = []
    for cl in classes:
        (i, j) = cl[0]; s0 = abs(z[j] - z[i]) ** 2
        for (k, l) in cl[1:]:
            r.append(abs(z[l] - z[k]) ** 2 - s0)
    return np.array(r)

def jac(x, n, classes, h=1e-7):
    f0 = residual(x, n, classes)
    J = np.empty((len(f0), len(x)))
    for a in range(len(x)):
        e = np.zeros(len(x)); e[a] = h
        J[:, a] = (residual(x + e, n, classes) - residual(x - e, n, classes)) / (2 * h)
    return J

def newton(x, n, classes, tangent=None, x0=None):
    for _ in range(30):
        f = residual(x, n, classes); J = jac(x, n, classes)
        if tangent is not None:            # stay on the hyperplane (x - x0).tangent = const
            f = np.append(f, 0.0); J = np.vstack([J, tangent])
        dx = np.linalg.lstsq(J, -f, rcond=None)[0]
        x = x + dx
        if np.linalg.norm(dx) < 1e-14: break
    return x

def trace(z, n, classes, steps=5, h=0.03):
    x = np.concatenate([z[2:].real, z[2:].imag])
    x = newton(x, n, classes)
    out = [x.copy()]; tprev = None
    for _ in range(steps):
        J = jac(x, n, classes)
        t = np.linalg.svd(J)[2][-1]
        if tprev is not None and t @ tprev < 0: t = -t
        y = newton(x + h * t, n, classes, tangent=t)
        x, tprev = y, t; out.append(x.copy())
    zs = [np.concatenate([[0, 1], y[:n - 2] + 1j * y[n - 2:]]) for y in out]
    ok = max(np.abs(residual(y, n, classes)).max() for y in out) < 1e-9
    return zs, ok

def classify(zs, pairs, classes, tol=1e-6):
    comps = []
    for cl in classes:
        for e, f in itertools.combinations(cl, 2):
            d = [z[e[1]] - z[e[0]] for z in zs]; dp = [z[f[1]] - z[f[0]] for z in zs]
            u = np.array([b / a for a, b in zip(d, dp)])
            mu = np.array([b / np.conj(a) for a, b in zip(d, dp)])
            comps.append((e, f, u, mu))
    direct = [c for c in comps if np.abs(c[2] - c[2][0]).max() < tol]
    rest = [c for c in comps if np.abs(c[2] - c[2][0]).max() >= tol]
    groups = []                            # mirror groups by normalized mu(t)/mu(t0) up to sign
    for c in rest:
        m = c[3] / c[3][0]
        for g in groups:
            if np.abs(g[0] - m).max() < tol: g[1].append(c); break
        else: groups.append((m, [c]))
    best = max((len(g[1]) for g in groups), default=0)
    # a group whose m(t) is constant 1 means mu is constant in the gauge frame already
    return len(comps), len(direct), best, len(rest) - best, len(groups)

def main():
    rows = []
    for f in sorted(glob.glob(os.path.join(CELLS, 'fam_*.json'))):
        n, d = map(int, os.path.basename(f)[4:-5].split('_'))
        pairs = list(itertools.combinations(range(n), 2))
        for e in json.load(open(f)):
            if e['dim'] != 1: continue
            classes = [[p for p, c in zip(pairs, e['col']) if c == k] for k in sorted(set(e['col']))]
            classes = [c for c in classes if len(c) > 1]
            z = normalize(np.array(e['point']))
            zs, ok = trace(z, n, classes, steps=20, h=0.02)
            moved = max(abs(zs[-1] - zs[0]))
            if not ok or moved < 1e-3:
                rows.append((n, d, e['idx'], e['ranks'], None)); continue
            M = np.array(zs)                     # rows: samples; columns: p_j - p_0 in the gauge frame
            sv = np.linalg.svd(M, compute_uv=False)
            rank = int((sv > 1e-12 * sv[0]).sum())   # rank of the flex (draft, Section 'The rank of a flex')
            rows.append((n, d, e['idx'], rank, classify(zs[::4], pairs, classes)))
    return rows

def examples():
    """The families of Section 3 of the note (small members), classes read off at several times."""
    from families import nine, polygons, three_discs, disc_and_point
    for name, fn, t0 in [('9 points, T + t iT', nine, 0.3), ('two 9-gons', polygons(9), 0.3),
                         ('three discs, R^2 = 7', three_discs(7), 1.3), ('three discs, R^2 = 13', three_discs(13), 1.3),
                         ('disc + sliding point, R^2 = 7', disc_and_point(7), 3.3)]:
        Z = [np.array(fn(t0 + k * 0.05), dtype=complex) for k in range(5)]
        zs = [(z - z[0]) / (z[1] - z[0]) for z in Z]
        pairs = list(itertools.combinations(range(len(Z[0])), 2)); cls = {}
        for (i, j) in pairs: cls.setdefault(tuple(round(abs(z[j] - z[i]) ** 2, 7) for z in Z), []).append((i, j))
        c = classify(zs, pairs, [v for v in cls.values() if len(v) > 1])
        print(f'{name}: n = {len(Z[0])}, d = {len(cls)}, comparisons {c[0]}, direct {c[1]}, best mirror {c[2]}, other {c[3]}, frames {c[4]}')

if __name__ == '__main__':
    examples()
    rows = main()
    fail = [r for r in rows if r[4] is None]
    good = [r for r in rows if r[4] is not None]
    print(f'{len(rows)} one-parameter families, {len(good)} traced, {len(fail)} not traced')
    print('cell   fams  reflective  comparisons  direct  best-mirror  other  max other/comparisons')
    for (n, d) in sorted({(r[0], r[1]) for r in good}):
        R = [r for r in good if (r[0], r[1]) == (n, d)]
        C = sum(r[4][0] for r in R); D = sum(r[4][1] for r in R); M = sum(r[4][2] for r in R); O = sum(r[4][3] for r in R)
        refl = sum(1 for r in R if r[4][3] == 0)
        mx = max(r[4][3] / r[4][0] for r in R)
        print(f'({n},{d}) {len(R):5d} {refl:9d} {C:11d} {D:7d} {M:10d} {O:7d}   {mx:.3f}')
    ns = [r for r in good if r[4][3] > 0]
    from collections import Counter
    print('non-reflective families:', len(ns), '; flex ranks:', dict(Counter(r[3] for r in ns)),
          '; reflective flex ranks:', dict(Counter(r[3] for r in good if r[4][3] == 0)))
    print('frames needed (mirror groups) among non-direct comparisons, all families:',
          dict(sorted(Counter(r[4][4] for r in good).items())))
    print('min n/d over non-reflective families: %.3f' % min(r[0] / r[1] for r in ns) if ns else '',
          '; max n/d: %.3f' % max(r[0] / r[1] for r in ns) if ns else '')
    for r in sorted(ns, key=lambda r: -r[4][3] / r[4][0])[:15]:
        print('  ', r[:4], 'comparisons %d direct %d mirror %d other %d (%d mirror groups)' % r[4])
    if fail: print('not traced:', [r[:3] for r in fail])
