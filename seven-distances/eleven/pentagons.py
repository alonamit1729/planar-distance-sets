"""The one continuous family among the convex patterns (convex.py, m = 10): two congruent concentric regular pentagons, turned against
each other by an angle t.  They have seven distances for general t; which single point can be added without a new distance?

is_pentagons(c) recognises the rank patterns of the family.  Points p_0..p_9 in convex order, all p_i p_(i+2) of one length
and all p_i p_(i+4) of one length: the even points, and the odd ones, form congruent regular pentagons.  If moreover the distance
of p_i and p_(i+j) depends only on j and on the parity of i, then the sum of |p_i - q|^2 over the odd points q is the same for
all even i, so the even points are equally far from the centroid of the odd ones, and the pentagons are concentric.

The angle is parametrised over Q(sqrt 5): w = A v0 + B v1 on the unit circle, by the lines through w = v0 (s is the slope).  Only w = -v2,
which gives the regular decagon with five distances, corresponds to s = infinity.
python3 pentagons.py   writes pentagons.pkl          python3 pentagons.py check   numerical check of the result"""
import sys, os; sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'thirteen'))
from nf import *


def is_pentagons(c):
    at = dict(zip(combinations(range(10), 2), c)); d = lambda i, j: at[tuple(sorted((i % 10, j % 10)))]
    return all(d(i, i + j) == d(i % 2 if j % 2 else 0, (i % 2 if j % 2 else 0) + j) for i in range(10) for j in range(1, 10))


def check():
    """Independent numerical search: for 0 < t < 72 degrees put z at two of the seven distances from p_0 and p_1, and look for t where all
    ten distances from z are among the seven."""
    import numpy as np
    def worst(t, a, b, sg):
        th = np.concatenate([np.add.outer(t, 72 * np.arange(5))] + [72 * np.arange(5)[None, :].repeat(len(t), 0)], 1) * np.pi / 180
        P = np.exp(1j * th); V = np.concatenate([abs(P[:, 5:6] - P[:, 6:8]), abs(P[:, 5:6] - P[:, :5])], 1); u, v = P[:, 5], P[:, 6]; e = v - u; l = abs(e)
        x = (V[:, a]**2 - V[:, b]**2 + l**2) / (2 * l); h = V[:, a]**2 - x**2; z = u + e / l * (x + sg * 1j * np.sqrt(np.maximum(h, 0)))
        r = np.abs(np.abs(P - z[:, None])[:, :, None] - V[:, None, :]).min(2).max(1); return np.where(h < -1e-12, 9., r), z
    found = set(); g = np.arange(1, 14400) * .005
    for a in range(7):
        for b in range(7):
            for sg in (1, -1):
                r = worst(g, a, b, sg)[0]
                for k in np.nonzero((r < .05) & (r <= np.roll(r, 1)) & (r <= np.roll(r, -1)))[0]:
                    lo, w = g[k], .005
                    while w > 1e-13: t = lo + w * np.linspace(-1, 1, 41); q = worst(t, a, b, sg)[0]; lo = t[q.argmin()]; w /= 10
                    q, z = worst(np.array([lo]), a, b, sg)
                    if q[0] < 1e-9 and min(abs(np.exp(1j * np.pi / 180 * (72 * np.arange(5) + o)) - z[0]).min() for o in (0, lo)) > 1e-6: found.add((round(float(lo), 6), round(abs(z[0]), 6)))
    print('numerical search, (angle, distance of the added point from the centre):', sorted(found))


if __name__ == '__main__' and sys.argv[1:] == ['check']: check()
elif __name__ == '__main__':
    import pickle
    TT = 'y^2-5'; NF_.T = TT; m = pari(f'Mod(1,{TT})'); q = lambda a: NF_(pari(a) * m); s, c = q('x'), q('(y-1)/4')    # c = cos 72
    r = (q('-2') - 2 * c * s) / (q('1') + 2 * c * s + s * s); one_, zero = q('1'), q('0'); assert c * c * 4 + c * 2 - 1 == 0
    def pentagon(u, v):                                                                # v_(k+1) = 2c v_k - v_(k-1)
        P = [u, v]
        while len(P) < 5: P.append(tuple(2 * c * P[-1][k] - P[-2][k] for k in (0, 1)))
        return P
    v0, v1 = (one_, zero), (zero, one_); w = (one_ + r, s * r)                         # w turned by 72 degrees: v0 -> v1, v1 -> 2c v1 - v0
    pts = pentagon(v0, v1) + pentagon(w, (zero - w[1], w[0] + 2 * c * w[1]))
    K = fd.Configuration(pts, one_, one_, c); D = [K.d2(a, b) for a, b in combinations(pts, 2)]; vals = []
    for d in D:
        if d not in vals: vals.append(d)
    p = tuple(vals.index(d) for d in D); L = [v / vals[0] for v in vals]; assert len(vals) == 7; print('distances', len(vals), p)
    be = NBackend(TT); res = special_values(fd.place(p, L), 1, be); print(res, 'special values', len(be.fac), flush=True); assert not res['flexible']
    sh = set(); H = []; n = 0
    for f in sorted(be.fac):
        so = member(TT, L, f, p)
        if so is None: continue
        a, h, k = extend(so, 1); n += k; sh |= a; H += h
        if a or h: print(f, 'real', k, 'shapes', len(a), 'undecided', len(h), flush=True)
    for k in sh: print([str(x[1]) if x[0] == 'Q' else x for x in k[0]], k[1])
    print('realisations', n, 'shapes', len(sh), 'undecided', len(H)); pickle.dump((sh, H), open('pentagons.pkl', 'wb'))
