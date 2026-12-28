#!/usr/bin/env python3
"""Equilateral triangles in few-distance sets: constants and examples.

For a finite planar set X let T(X) = #{(z,x) in X^2 : z + w(x-z) in X}, w = exp(i pi/3)
(the pair (z,x) with x = z is counted).  Then T(X) = 3*(number of equilateral triangles) + |X|.

Prints
  1. rho_m = P(|U1+U2| <= 1) for U1, U2 independent uniform in the unit ball of R^m
     (the comparison constants of Shao's theorem for three sets of equal size);
  2. T(X)/|X|^2 for discs of the triangular lattice, for the best lattice sets found
     in ../../shortest-distances/lattice_best.json (3 <= d <= 48), for a 4-ball model
     set in Z[zeta,sqrt2] (the competitor showing that rho_4 is sharp), and the
     analogous count of right isosceles triangles in discs of the square lattice.

Run: python3 triangles.py > triangles.log
"""
import json, math, os
import numpy as np
from scipy import integrate, special

HERE = os.path.dirname(os.path.abspath(__file__))


def rho(m):
    """P(|U1+U2|<=1) in the unit m-ball: overlap of two unit balls at distance t, averaged."""
    f = lambda t: m * t ** (m - 1) * special.betainc((m + 1) / 2, 0.5, 1 - t * t / 4)
    return integrate.quad(f, 0, 1, epsabs=1e-13, epsrel=1e-13)[0]


def count(points, rot):
    """T = #{(z,x): z + rot(x-z) in X}, points an integer array (n,k), rot a linear map on rows."""
    P = np.asarray(points, dtype=np.int64)
    lo = P.min(axis=0)
    P = P - lo
    span = int(P.max()) * 4 + 8          # all coordinates of z+rot(x-z) fit after the shift below
    k = P.shape[1]
    def key(A):
        A = A + span // 2
        ok = ((A >= 0) & (A < span)).all(axis=1)
        v = np.zeros(len(A), dtype=np.int64)
        for j in range(k):
            v = v * span + np.where(ok, A[:, j], 0)
        return np.where(ok, v, -1)
    keys = np.sort(key(P))
    T = 0
    for z in P:
        Q = z + rot(P - z)
        q = key(Q)
        idx = np.searchsorted(keys, q)
        idx[idx == len(keys)] = 0
        T += int((keys[idx] == q).sum())
    return T


# coordinates (a,b) <-> a + b*zeta, zeta = exp(2 pi i/3), norm a^2 - ab + b^2;
# multiplication by exp(i pi/3) = 1 + zeta sends (a,b) to (a-b, a).
def rot60(A):
    return np.stack([A[:, 0] - A[:, 1], A[:, 0]], axis=1)


def rot60x2(A):   # on Z[zeta]^2 = Z[zeta, sqrt2], coordinates (p, q) for p + q*sqrt2
    return np.stack([A[:, 0] - A[:, 1], A[:, 0], A[:, 2] - A[:, 3], A[:, 2]], axis=1)


def rot90(A):
    return np.stack([-A[:, 1], A[:, 0]], axis=1)


def tri_disc(r2):
    m = int(math.isqrt(2 * r2)) + 2
    return [(a, b) for a in range(-m, m + 1) for b in range(-m, m + 1) if a * a - a * b + b * b <= r2]


def sq_disc(r2):
    m = int(math.isqrt(r2)) + 1
    return [(a, b) for a in range(-m, m + 1) for b in range(-m, m + 1) if a * a + b * b <= r2]


def four_ball(r2):
    """p + q*sqrt2, p, q in Z[zeta]; physical and internal images p +- q*sqrt2;
    window |p+q sqrt2|^2 + |p-q sqrt2|^2 = 2N(p) + 4N(q) <= r2: a ball in C^2."""
    m = int(math.isqrt(r2)) + 2
    P = [(a, b) for a in range(-m, m + 1) for b in range(-m, m + 1) if 2 * (a * a - a * b + b * b) <= r2]
    out = []
    for (a, b) in P:
        rest = r2 - 2 * (a * a - a * b + b * b)
        for (c, e) in P:
            if 4 * (c * c - c * e + e * e) <= rest:
                out.append((a, b, c, e))
    return out


if __name__ == '__main__':
    print('1. Comparison constants rho_m = P(|U1+U2| <= 1), unit ball of R^m')
    closed = {2: 1 - 3 * math.sqrt(3) / (4 * math.pi), 3: 15 / 32, 4: 1 - 9 * math.sqrt(3) / (8 * math.pi)}
    for m in range(1, 9):
        r = rho(m)
        extra = '   closed form %.12f' % closed[m] if m in closed else ''
        print('   m=%d  rho=%.12f  rho/3=%.12f%s' % (m, r, r / 3, extra))
    # right isosceles triangles in a disc: P(|sqrt2*U1 + U2| <= 1), planar
    def lens(t, r):   # area of (disc radius r, centre at distance t) cap unit disc
        if t + r <= 1:
            return math.pi * r * r
        a = (t * t + 1 - r * r) / (2 * t)
        b = t - a
        return math.acos(a) - a * math.sqrt(1 - a * a) + r * r * math.acos(b / r) - b * math.sqrt(r * r - b * b)
    r = 1 / math.sqrt(2)
    val = integrate.quad(lambda s: 2 * s * lens(s * r, r) / math.pi, 0, 1, epsabs=1e-12)[0]
    print('   right isosceles in a planar disc: P(|sqrt2 U1 + U2| <= 1) = %.12f' % val)
    r3 = 1 / math.sqrt(3)
    val120 = integrate.quad(lambda s: 2 * s * lens(s * r3, r3) / math.pi, 0, 1, epsabs=1e-12)[0]
    print('   apex angle 120 degrees in a planar disc: P(|sqrt3 U1 + U2| <= 1) = %.12f' % val120)
    print('   three-term progressions in a planar disc: P(|2 U1 - U2| <= 1) = 0.25')

    print()
    print('2a. Discs of the triangular lattice: n, T, T/n^2   (limit rho_2 = %.6f)' % closed[2])
    for r2 in (1, 4, 19, 100, 400, 1600, 6400):
        X = tri_disc(r2)
        T = count(X, rot60)
        assert (T - len(X)) % 3 == 0
        print('   r^2=%5d  n=%6d  triangles=%10d  T/n^2=%.6f' % (r2, len(X), (T - len(X)) // 3, T / len(X) ** 2))

    print()
    print('2b. Best lattice sets found for d distances (lattice_best.json): d, n, triangles, T/n^2')
    B = json.load(open(os.path.join(HERE, '..', '..', 'shortest-distances', 'lattice_best.json')))
    for d in sorted(B, key=int):
        X = B[d]['points']
        T = count(X, rot60)
        print('   d=%2s  n=%3d  triangles=%5d  T/n^2=%.4f' % (d, len(X), (T - len(X)) // 3, T / len(X) ** 2))

    print()
    print('2c. 4-ball model sets in Z[zeta,sqrt2]: n, T/n^2   (limit rho_4 = %.6f)' % closed[4])
    for r2 in (40, 80, 160):
        X = four_ball(r2)
        T = count(X, rot60x2)
        print('   r^2=%4d  n=%6d  T/n^2=%.6f' % (r2, len(X), T / len(X) ** 2))

    print()
    print('2d. Discs of the square lattice, right isosceles triangles (apex z, rotation by 90 degrees):')
    for r2 in (100, 400, 1600):
        X = sq_disc(r2)
        T = count(X, rot90)
        print('   r^2=%5d  n=%6d  T_90/n^2=%.6f   (limit %.6f)' % (r2, len(X), T / len(X) ** 2, val))
