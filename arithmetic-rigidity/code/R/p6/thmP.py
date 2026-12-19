"""Reviewer: Theorem P numerics (Z[i]).  S = {z in Z[i], |z|<=R, z mod m in A}.
D(S) exact via FFT autocorrelation; disc with (about) the same number of points; compare
D(S)/D(disc) with mu(A-A)/(|A|/N), and with the trivial upper count
U = #{norms <= 4R^2 with a representative in A-A}."""
import sys, random
import numpy as np
from mu import Mu

def disc(R2):
    R = int(R2 ** .5) + 1
    x = np.arange(-R, R + 1)
    return (x[:, None] ** 2 + x[None, :] ** 2 <= R2), R

def D_of(ind):
    n = ind.shape[0]
    L = 1
    while L < 2 * n: L *= 2
    f = np.fft.rfft2(ind.astype(np.float64), s=(L, L))
    ac = np.fft.irfft2(f * np.conj(f), s=(L, L))
    nz = ac > 0.5
    k = np.fft.fftfreq(L, 1 / L).astype(np.int64)
    nr = k[:, None] ** 2 + k[None, :] ** 2
    v = np.unique(nr[nz])
    return len(v) - 1   # drop 0

def run(m, A, Rs, M):
    A = sorted(A)
    B = M.diff(A)
    lim = float(M.mu(B)) / (len(A) / m / m)
    print(f'm={m} A={A if len(A)<=8 else str(len(A))+" classes"} |A|/N={len(A)/m/m:.4f} mu(A-A)={float(M.mu(B)):.4f} predicted limit ratio {lim:.4f}')
    Aset = np.zeros((m, m), dtype=bool)
    for c in A: Aset[c] = True
    Bset = np.zeros((m, m), dtype=bool)
    for c in B: Bset[c] = True
    for R in Rs:
        ind, r = disc(R * R)
        x = np.arange(-r, r + 1)
        cls = Aset[(x % m)[:, None], (x % m)[None, :]]
        S = ind & cls
        nS = int(S.sum())
        DS = D_of(S)
        # disc with the same number of points: choose radius^2 by bisection on point count
        lo, hi = 0, R * R
        while lo < hi:
            mid = (lo + hi) // 2
            if int(disc(mid)[0].sum()) >= nS: hi = mid
            else: lo = mid + 1
        d0, _ = disc(lo)
        Dd = D_of(d0)
        # upper count
        i2, r2 = disc(4 * R * R)
        y = np.arange(-r2, r2 + 1)
        ok = i2 & Bset[(y % m)[:, None], (y % m)[None, :]]
        U = len(np.unique((y[:, None] ** 2 + y[None, :] ** 2)[ok])) - 1
        print(f'   R={R}: |S|={nS} D(S)={DS} U={U} (D/U={DS/U:.5f}); disc r^2={lo} pts={int(d0.sum())} D={Dd}; ratio D(S)/D(disc)={DS/Dd:.4f};  D(S)*sqrt(log|S|)/|S|={DS*np.log(nS)**.5/nS:.4f}')
        sys.stdout.flush()

rng = random.Random(5)
Rs = [100, 200, 400, 800]
for m in (5, 3, 4, 6):
    M = Mu(1, m)
    run(m, [(0, 0)], Rs[:3], M)
    run(m, [(x, 0) for x in range(m)], Rs, M)
    run(m, [(0, 0), (1, 0)], Rs, M)
    run(m, rng.sample(M.classes, 3), Rs, M)
    run(m, rng.sample(M.classes, m * m // 4), Rs, M)
