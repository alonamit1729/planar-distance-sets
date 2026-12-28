"""Exact numbers of distances of the families in the note (integer arithmetic), checked against floating point
at a random parameter for the smaller cases.  Run: python3 counts.py   (about 40 s)."""
import itertools, random, math
import numpy as np
from families import *
def float_count(P, tol=1e-9):
    L = sorted(abs(a-b) for a, b in itertools.combinations(P, 2))
    return 1 + sum(1 for a, b in zip(L, L[1:]) if b - a > tol*max(1, b))
def N(a, b): return a*a - a*b + b*b                       # norm of a+b*omega
def diffs(U):
    """U-U for a set of lattice points, via FFT correlation of indicator arrays"""
    m = max(max(abs(c) for c in p) for p in U)
    f = np.zeros((4*m+2, 4*m+2)); g = np.zeros_like(f)
    for a, b in U: f[a+m, b+m] = 1; g[m-a, m-b] = 1
    h = np.rint(np.fft.irfft2(np.fft.rfft2(f)*np.fft.rfft2(g), s=f.shape)) > 0
    i, j = np.nonzero(h); return i - 2*m, j - 2*m
def three_discs_exact(R2):
    """d(U_R + tT) for generic real t = #{N(a): a in D, a != 0} + #(D modulo conjugation), D = U-U (see the note)"""
    U = eis_disc(R2); a, b = diffs(U); n = 3*len(U)
    norms = set((a*a - a*b + b*b).tolist()) - {0}
    real = int(np.sum(b == 0))                                 # elements of D fixed by conjugation (a+b*omega real iff b=0)
    return n, len(norms) + (len(a) + real)//2
def disc_point_exact(R2):
    """d(U_R + {it}) for generic real t: distances inside U, plus one for each class of x under x -> -conj(x)"""
    U = eis_disc(R2); a, b = diffs(U)
    norms = set((a*a - a*b + b*b).tolist()) - {0}
    xs = {(round(abs(z(x).real), 9), round(z(x).imag, 9)) for x in U}    # (|Re x|, Im x) up to exact half-integers*sqrt3
    return len(U) + 1, len(norms) + len(xs)
if __name__ == '__main__':
    random.seed(1); t = random.uniform(0.2, 0.9)
    print('two regular m-gons on one circle (n = 2m), formula floor(3m/2)')
    for m in range(3, 13): print(f'  m={m:2d} n={2*m:2d} d={float_count(polygons(m)(t))}  floor(3m/2)={3*m//2}')
    print('T + t iT:', len(set(nine(t))), 'points', float_count(nine(t)), 'distances')
    print('three translating discs U_R + tT (exact; float check for small R)')
    for R2 in (3, 7, 12, 100, 1000, 10000, 100000):
        n, d = three_discs_exact(R2)
        chk = f'  float {float_count(three_discs(R2)(t))}' if n < 400 else ''
        print(f'  R^2={R2:6d} n={n:7d} d={d:7d} d/n={d/n:.4f}{chk}')
    print('disc plus one point on a mirror line (exact; float check for small R)')
    for R2 in (3, 7, 12, 100, 1000, 10000, 100000):
        n, d = disc_point_exact(R2)
        chk = f'  float {float_count(disc_and_point(R2)(t))}' if n < 400 else ''
        print(f'  R^2={R2:6d} n={n:7d} d={d:7d} d/n={d/n:.4f}{chk}')
