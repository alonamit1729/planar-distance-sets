"""One stray point: sets with almost as many points per distance as a disc of the triangular lattice, whose graph
of shortest distances has one, or three, edges.

Lattice L = Z[w], w = exp(2 pi i/3). f(nu) = sum over the divisors e of nu of chi(e), chi the character mod 3, so that
6 f(nu) is the number of lattice vectors of norm nu.

 (a) stray point p = 1/3. For z in L, nu = N(3z - 1) = 9 |z - p|^2 is 1 mod 3 and the circle about p through z holds
     exactly f(nu) lattice points. The shortest distance of X is |p - 0| = 1/3, once: G(X) is one edge.
 (b) stray point p = (2 + w)/3, the centre of the triangle 0, 1, 1 + w. For z in L, nu = N(3z - 2 - w)/3 = 3 |z - p|^2
     is 1 mod 3 and the circle holds exactly 3 f(nu) lattice points. G(X) is the star K_{1,3}.

X(R, T) = {p} + {the lattice points nearest to p} + {z in L : |z - p| <= R and f(nu) >= T}.
The distances from p are not distances of L; the others are norms of L.

Printed: n = |X|; d = number of distinct distances (exact: norms realised inside the lattice part, by an
autocorrelation, plus the circles about p); the share of the full disc that is kept; and n / n_disc(d), where
n_disc(d) is the number of lattice points in the disc about 0 whose squared diameter is the d-th Loeschian number
(the benchmark construction with at most d distances). The assertions check the two claims about the circles.

Run: python3 stray.py > stray.log   (about 1 minute)
"""
import numpy as np
from scipy.signal import fftconvolve


def fvals(x):
    f = np.zeros(x + 1, dtype=np.int32)
    for e in range(1, x + 1):
        c = 1 if e % 3 == 1 else -1 if e % 3 == 2 else 0
        if c:
            f[e::e] += c
    return f


def main():
    Rs = (100, 316, 1000)
    f = fvals(12 * max(Rs) ** 2)
    loesch = np.nonzero(f > 0)[0]                           # the positive Loeschian numbers (norms of L), increasing
    print('stray point  R     T        n        d   circles about p   share of the disc   n / n_disc(d)')
    for name, scale, mult in (('1/3', 9, 1), ('(2+w)/3', 3, 3)):
        for R in Rs:
            x = scale * R * R
            m = int(2 * R / np.sqrt(3)) + 3
            a, b = np.meshgrid(np.arange(-m, m + 1), np.arange(-m, m + 1), indexing='ij')
            if name == '1/3':
                A, B = 3 * a - 1, 3 * b
                nu = A * A - A * B + B * B
            else:
                A, B = 3 * a - 2, 3 * b - 1
                nu = (A * A - A * B + B * B) // 3
            inside = nu <= x
            cnt = np.bincount(nu[inside]); nz = np.nonzero(cnt)[0]
            assert (nz % 3 == 1).all() and (cnt[nz] == mult * f[nz]).all()      # every circle holds mult * f(nu) points
            fn = np.where(inside, f[np.where(inside, nu, 0)], 0)
            da, db = np.meshgrid(np.arange(-2 * m, 2 * m + 1), np.arange(-2 * m, 2 * m + 1), indexing='ij')
            norm = da * da - da * db + db * db
            full = int(inside.sum())
            for T in (1, 2, 4, 8):
                S = (fn >= T) | (nu == 1)
                n = int(S.sum()) + 1
                auto = fftconvolve(S.astype(np.float64), S[::-1, ::-1].astype(np.float64))
                real = np.unique(norm[auto > 0.5]); real = real[real > 0]
                circ = np.unique(nu[S])
                d = len(real) + len(circ)
                y = int(loesch[d - 1])
                nd = int((4 * norm <= y).sum())
                print('%-9s %5d %3d %8d %8d %12d %18.3f %15.3f' % (name, R, T, n, d, len(circ), (n - 1) / full, n / nd), flush=True)


if __name__ == '__main__':
    main()
