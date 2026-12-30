#!/usr/bin/env python3
"""Equilateral triangles in few-distance sets: constants and examples.

For a finite planar set X let T(X) = #{(z,x) in X^2 : z + w(x-z) in X}, w = exp(i pi/3)
(the pair (z,x) with x = z is counted).  Then T(X) = 3*(number of equilateral triangles) + |X|.

Prints
  1. rho_m = P(|U1+U2| <= 1) for U1, U2 independent uniform in the unit ball of R^m
     (the comparison constants of Shao's theorem for three sets of equal size), by
     quadrature and exactly from the closed form (4) of the note; and the planar
     constants P(|(1-u)U1 + u U2| <= 1) for the four rotations u that preserve a lattice,
     by quadrature and by formula (5) of the note;
  2. T(X)/|X|^2 for discs of the triangular lattice, for the best lattice sets found
     in ../../shortest-distances/lattice_best.json (3 <= d <= 48), for 4-ball model
     sets in Z[zeta,sqrt2] (the competitor showing that rho_4 is sharp) together with
     their numbers of distinct distances and the constant c_K of their field, and the
     analogous count of right isosceles triangles in discs of the square lattice.

Run: python3 triangles.py > triangles.log   (numpy and scipy; about 11 minutes, of which
9 are for the largest 4-ball set)

Second version, 30 December 2026.  The closed forms, and the correction of the two planar
quadratures (the first version printed 0.431690113813 and 0.325835182324, wrong from the tenth
digit on), come from the reader's report of ChatGPT-Astra on the first version of the note.
"""
import json, math, os
from fractions import Fraction
import numpy as np
from scipy import integrate, special

HERE = os.path.dirname(os.path.abspath(__file__))


def rho(m):
    """P(|U1+U2|<=1) in the unit m-ball: overlap of two unit balls at distance t, averaged."""
    f = lambda t: m * t ** (m - 1) * special.betainc((m + 1) / 2, 0.5, 1 - t * t / 4)
    return integrate.quad(f, 0, 1, epsabs=1e-13, epsrel=1e-13)[0]


def rho_exact(m):
    """rho_m = 3 J_m(pi/3) / (2 J_m(pi/2)) with J_m(a) = integral of sin^m over [0, a]
    (formula (4) of the note), by the recursion J_m(a) = (m-1)/m J_{m-2}(a) - sin^{m-1}(a) cos(a) / m.
    Returns Fractions (r0, r1) with rho_m = r0 + r1 * sqrt(3)/pi; r1 = 0 for odd m, r0 = 1 for even m."""
    if m % 2 == 0:
        al, be, A = Fraction(1, 3), Fraction(0), Fraction(1, 2)   # J_0(pi/3) = al*pi + be*sqrt3, J_0(pi/2) = A*pi
        for k in range(2, m + 1, 2):
            al = Fraction(k - 1, k) * al
            be = Fraction(k - 1, k) * be - Fraction(3 ** ((k - 2) // 2), 2 ** k * k)
            A = Fraction(k - 1, k) * A
        return Fraction(3, 2) * al / A, Fraction(3, 2) * be / A
    ga, G = Fraction(1, 2), Fraction(1)                           # J_1(pi/3), J_1(pi/2)
    for k in range(3, m + 1, 2):
        ga = Fraction(k - 1, k) * ga - Fraction(3 ** ((k - 1) // 2), 2 ** k * k)
        G = Fraction(k - 1, k) * G
    return Fraction(3, 2) * ga / G, Fraction(0)


def planar(a):
    """P(|(1-u) U1 + u U2| <= 1) for U1, U2 uniform in the unit disc, |u| = 1, a = |1-u| in (0, 2]
    (formula (5) of the note)."""
    b = a / 2
    s = math.asin(b)
    return 2 / math.pi * (math.acos(b) - b * math.sqrt(1 - b * b)) + (s - math.sin(4 * s) / 4) / (2 * math.pi * b * b)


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


def four_ball_distances(X):
    """Number of distinct distances of {p + q sqrt2}: the squared distance of a difference
    (a + b zeta) + (c + e zeta) sqrt2 is A + B sqrt2 with A = N(a,b) + 2 N(c,e), B = 2ac + 2be - ae - bc."""
    P = np.asarray(X, dtype=np.int64)
    w = int(np.abs(P).max()) * 2 + 1                 # differences have coordinates in [-(w-1), w-1]
    side = 2 * w - 1
    seen = np.zeros(side ** 4, dtype=bool)
    base = P + (w - 1)
    for x in P:
        d = base - x
        seen[((d[:, 0] * side + d[:, 1]) * side + d[:, 2]) * side + d[:, 3]] = True
    idx = np.flatnonzero(seen)
    e = idx % side - (w - 1); idx //= side
    c = idx % side - (w - 1); idx //= side
    b = idx % side - (w - 1); idx //= side
    a = idx - (w - 1)
    A = a * a - a * b + b * b + 2 * (c * c - c * e + e * e)
    B = 2 * a * c + 2 * b * e - a * e - b * c
    keys = np.unique(A * (1 << 32) + B)
    return len(keys) - 1                              # (A, B) = (0, 0) is the zero difference


def c_K_four_ball(bound=10 ** 6):
    """The constant kappa_K of Hexagon 2612.04304, (1.1), for K = Q(sqrt(-3), sqrt 2):
    F = Q(sqrt 2), d_F = 8, relative discriminant (3) of norm 9, one ramified prime (r = 1), e = 2.
    L(1, chi) = L(1, chi_{-3}) L(1, chi_{-24}) = (pi / (3 sqrt 3)) (pi / sqrt 6), residue of zeta_F = log(1 + sqrt 2) / sqrt 2.
    Primes of F inert in K: the prime above 2 (norm 2) and the two primes above each p = 17, 23 mod 24."""
    sieve = np.ones(bound + 1, dtype=bool)
    sieve[:2] = False
    for i in range(2, int(bound ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i::i] = False
    p = np.flatnonzero(sieve).astype(np.float64)
    p = p[(p % 24 == 17) | (p % 24 == 23)]
    E = (1 - 1 / 9) ** -1 * (1 - 1 / 4) ** -1 * math.exp(-2 * np.log1p(-1 / (p * p)).sum())
    L1 = math.pi / (3 * math.sqrt(3)) * math.pi / math.sqrt(6)
    rhoF = math.log(1 + math.sqrt(2)) / math.sqrt(2)
    return (2 / math.pi) ** 2 * math.sqrt(8 * 9) * math.sqrt(L1 * E / (math.pi * rhoF))


if __name__ == '__main__':
    print('1. Comparison constants rho_m = P(|U1+U2| <= 1), unit ball of R^m')
    closed = {2: 1 - 3 * math.sqrt(3) / (4 * math.pi), 3: 15 / 32, 4: 1 - 9 * math.sqrt(3) / (8 * math.pi)}
    print('   by quadrature, and exactly from formula (4) of the note, rho_m = 3 J_m(pi/3) / (2 J_m(pi/2))')
    for m in range(1, 13):
        r = rho(m)
        r0, r1 = rho_exact(m)
        ex = float(r0) + float(r1) * math.sqrt(3) / math.pi
        form = '%s' % r0 if r1 == 0 else '1 - (%s) sqrt3/pi' % (-r1)
        assert r1 == 0 or r0 == 1
        assert abs(r - ex) < 1e-11, (m, r, ex)
        print('   m=%2d  rho=%.12f  rho/3=%.12f   exact %s = %.12f' % (m, r, r / 3, form, ex))
    for m in (20, 40, 80, 160):
        r0, r1 = rho_exact(m)
        ex = float(r0) + float(r1) * math.sqrt(3) / math.pi
        # computed from the integrals, because the exact fractions cancel in floating point for large m
        Jm = lambda a: integrate.quad(lambda t: math.sin(t) ** m, 0, a, epsabs=0, epsrel=1e-13)[0]
        val = 1.5 * Jm(math.pi / 3) / Jm(math.pi / 2)
        print('   m=%3d  rho=%.6e   rho * sqrt(m) * (2/sqrt3)^m = %.4f   (limit 3 sqrt6 / (2 sqrt pi) = %.4f)'
              % (m, val, val * math.sqrt(m) * (2 / math.sqrt(3)) ** m, 3 * math.sqrt(6) / (2 * math.sqrt(math.pi))))
    # right isosceles triangles in a disc: P(|sqrt2*U1 + U2| <= 1), planar
    def lens(t, r):   # area of (disc radius r, centre at distance t) cap unit disc
        if t + r <= 1:
            return math.pi * r * r
        a = (t * t + 1 - r * r) / (2 * t)
        b = t - a
        return math.acos(a) - a * math.sqrt(1 - a * a) + r * r * math.acos(b / r) - b * math.sqrt(r * r - b * b)
    # The integrand has a corner at s = 1/r - 1 (where the small disc first leaves the unit disc), so the
    # interval is split there and both tolerances are set.  (The first version of this script did neither,
    # and its last three printed digits were wrong; found by ChatGPT-Astra, 30 December 2026.)
    def by_quadrature(r):
        return integrate.quad(lambda s: 2 * s * lens(s * r, r) / math.pi, 0, 1, points=[1 / r - 1],
                              epsabs=1e-14, epsrel=1e-14)[0]
    print()
    print('   Other shapes in a planar disc: P(|(1-u) U1 + u U2| <= 1), by quadrature and by formula (5) of the note, a = |1-u|')
    r = 1 / math.sqrt(2)
    val = planar(math.sqrt(2))
    for name, a, exact, text in (
            ('equilateral, u = exp(i pi/3)', 1.0, closed[2], '1 - 3 sqrt3/(4 pi)'),
            ('right isosceles, u = i', math.sqrt(2), 0.75 - 1 / math.pi, '3/4 - 1/pi'),
            ('apex angle 120 degrees, u = exp(2 pi i/3)', math.sqrt(3), 5 / 9 - 5 * math.sqrt(3) / (12 * math.pi),
             '5/9 - 5 sqrt3/(12 pi)')):
        q = by_quadrature(1 / a)
        assert abs(q - planar(a)) < 1e-12 and abs(planar(a) - exact) < 1e-14, (name, q, planar(a), exact)
        print('   %-42s quadrature %.12f   formula %.12f   = %s' % (name, q, planar(a), text))
    assert abs(planar(2.0) - 0.25) < 1e-15
    print('   %-42s                            formula %.12f   = 1/4' % ('three points in progression, u = -1', planar(2.0)))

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
    cK = c_K_four_ball()
    print('    distances D, and D sqrt(log n)/n   (limit c_K = %.4f, from the formula for kappa_K)' % cK)
    for r2 in (40, 80, 160, 320):
        X = four_ball(r2)
        T = count(X, rot60x2)
        D = four_ball_distances(X)
        print('   r^2=%4d  n=%6d  T/n^2=%.6f   D=%7d  D sqrt(log n)/n=%.4f'
              % (r2, len(X), T / len(X) ** 2, D, D * math.sqrt(math.log(len(X))) / len(X)))

    print()
    print('2d. Discs of the square lattice, right isosceles triangles (apex z, rotation by 90 degrees):')
    for r2 in (100, 400, 1600):
        X = sq_disc(r2)
        T = count(X, rot90)
        print('   r^2=%5d  n=%6d  T_90/n^2=%.6f   (limit %.6f)' % (r2, len(X), T / len(X) ** 2, val))
