#!/usr/bin/env python3
"""Direct enumeration of D(S) for periodic sets S = {z in Z[i], |z| <= R, z mod m in A} (FFT autocorrelation),
compared with (i) the disc with the same number of points, (ii) the limit predicted by Theorem P: mu_m(A-A)/(|A|/m^2).
Ratio(R) := D(S)/D(disc with |S| points) must tend to mu/kappa >= 1; at finite R it is smaller than the limit
(slow convergence, exceptional set of Theorem LG) -- the point of the table is that it stays >= 1.
"""
import sys, math, numpy as np
from fractions import Fraction as Fr
from nk_local import Local, Glob

def D_of(mask):
    """mask: boolean array (2r+1)x(2r+1) of points; returns number of distinct nonzero squared distances"""
    n = mask.shape[0]
    L = 1
    while L < 2*n: L *= 2
    F = np.fft.rfft2(mask.astype(np.float64), s=(L, L))
    ac = np.fft.irfft2(F*np.conj(F), s=(L, L))
    sup = ac > 0.5
    idx = np.nonzero(sup)
    dx = np.where(idx[0] > L//2, idx[0]-L, idx[0]); dy = np.where(idx[1] > L//2, idx[1]-L, idx[1])
    d2 = np.unique(dx.astype(np.int64)**2 + dy.astype(np.int64)**2)
    return int((d2 > 0).sum())

def disc_curve(Rmax, step=4):
    out = []
    for R2 in [x*x for x in np.arange(6, Rmax+0.01, step)]:
        r = int(math.sqrt(R2))
        a = np.arange(-r, r+1)
        X, Y = np.meshgrid(a, a, indexing='ij')
        m = X*X + Y*Y <= R2
        out.append((int(m.sum()), D_of(m)))
    return out
def interp(curve, n):
    xs = [c[0] for c in curve]; ys = [c[1] for c in curve]
    return float(np.interp(n, xs, ys))

if __name__ == '__main__':
    m = 65
    locs = [Local('Zi', 5, 1), Local('Zi', 13, 1)]
    G = Glob(locs)
    def cls(a, b):  # global index of a+bi mod 65
        return G.index[(locs[0].index[(a % 5, b % 5)], locs[1].index[(a % 13, b % 13)])]
    allab = [(a, b) for a in range(m) for b in range(m)]
    # prime ideals: (2+i) | a+bi iff a = 2b mod 5 (i = 2... check: 2+i | a+bi iff a+bi = 0 with i = -2 mod 5, a - 2b = 0); (3+2i): i = -3/2 = 5 mod 13, a + 5b = 0
    P5 = lambda a, b: (a - 2*b) % 5 == 0
    P5b = lambda a, b: (a + 2*b) % 5 == 0
    P13 = lambda a, b: (a + 5*b) % 13 == 0
    P13b = lambda a, b: (a - 5*b) % 13 == 0
    assert P5(2, 1) and P13(3, 2) and P5b(2, -1) and P13b(3, -2)
    fams = {
      'ideal (2+i)': lambda a, b: P5(a, b),
      'ideal (2+i)(3+2i)': lambda a, b: P5(a, b) and P13(a, b),
      'union of ideals (2+i), (3+2i)': lambda a, b: P5(a, b) or P13(a, b),
      'union (2+i), (2-i)': lambda a, b: P5(a, b) or P5b(a, b),
      'union (2+i)(3+2i), (2-i)(3-2i)': lambda a, b: (P5(a, b) and P13(a, b)) or (P5b(a, b) and P13b(a, b)),
      'union (2+i)(3+2i), (2+i)(3-2i), (2-i)(3+2i)': lambda a, b: (P5(a, b) and P13(a, b)) or (P5(a, b) and P13b(a, b)) or (P5b(a, b) and P13(a, b)),
      '(2+i)(3+2i) + {0, 1}': lambda a, b: (P5(a, b) and P13(a, b)) or (P5(a-1, b) and P13(a-1, b)),
      'N(z) = 0 mod 65': lambda a, b: (a*a+b*b) % 65 == 0,
      'cross: (5)(3+2i) + {0,1} u (13)(2+i) + {0,1}': lambda a, b: ((a % 5 == 0 and b % 5 == 0 or (a-1) % 5 == 0 and b % 5 == 0) and P13(a, b)) or ((a % 13 == 0 and b % 13 == 0 or (a-1) % 13 == 0 and b % 13 == 0) and P5(a, b)),
    }
    Rs = [150, 300, 500]
    curve = disc_curve(max(Rs)+2, 3)
    print("Z[i], m = 65.  ratio = D(S)/D(disc with the same number of points);  limit = mu(A-A)/kappa (Theorem P)")
    for name, f in fams.items():
        A = [cls(a, b) for (a, b) in allab if f(a, b)]
        kappa = Fr(len(A), m*m); mu = G.mu(A)
        row = []
        for R in Rs:
            a = np.arange(-R, R+1)
            X, Y = np.meshgrid(a, a, indexing='ij')
            inA = np.zeros((m, m), dtype=bool)
            for (x, y) in allab:
                if f(x, y): inA[x, y] = True
            mask = (X*X + Y*Y <= R*R) & inA[X % m, Y % m]
            n = int(mask.sum()); D = D_of(mask)
            row.append(f"R={R}: n={n} D={D} ratio={D/interp(curve, n):.3f}")
        print(f"  {name:48s} kappa={float(kappa):.4f} mu={float(mu):.4f} limit={float(mu/kappa):7.3f} | " + " | ".join(row))
        sys.stdout.flush()
