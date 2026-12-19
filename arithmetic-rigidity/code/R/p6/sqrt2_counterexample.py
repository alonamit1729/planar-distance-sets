"""Reviewer: direct check that in Z[sqrt(-2)] the NON-ideal classes A={0,1} mod 2 (the order Z[2 sqrt(-2)])
and A={0,1+sqrt(-2)} mod 2 give asymptotic equality in NK / Theorem P.
(1) norm counts; (2) exact D(S) by FFT for S = disc cap classes, vs disc with the same number of points."""
import numpy as np, sys
X = 10 ** 7
def rep(f, X):
    flag = np.zeros(X + 1, dtype=bool)
    R = int(X ** .5) + 2
    ys = np.arange(-R, R + 1, dtype=np.int64)
    for x in range(-R, R + 1):
        n = f(x, ys)
        flag[n[(n <= X) & (n >= 0)]] = True
    flag[0] = False
    return flag
allf = rep(lambda x, y: x * x + 2 * y * y, X)
f8 = rep(lambda x, y: x * x + 8 * y * y, X)            # b even
f3 = rep(lambda x, y: 3 * x * x + 4 * x * y + 4 * y * y, X)  # a = b mod 2: (y'+..): a=x+2y,b=x -> (x+2y)^2+2x^2
fi = rep(lambda x, y: 2 * x * x + 4 * y * y, X)        # ideal (sqrt(-2)): a even
for Y in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7):
    t = allf[:Y + 1].sum()
    print(f'Y={Y}: norms {t}; x^2+8y^2: {f8[:Y+1].sum()/t:.5f}; 3x^2+4xy+4y^2: {f3[:Y+1].sum()/t:.5f}; ideal 2x^2+4y^2: {fi[:Y+1].sum()/t:.5f}   (|A|/N(m) = 0.5 for all three)')

def region(R2):
    R = int(R2 ** .5) + 1
    a = np.arange(-R, R + 1)
    return (a[:, None] ** 2 + 2 * a[None, :] ** 2 <= R2), a
def D_of(ind):
    n = ind.shape[0]; L = 1
    while L < 2 * n: L *= 2
    f = np.fft.rfft2(ind.astype(np.float64), s=(L, L))
    ac = np.fft.irfft2(f * np.conj(f), s=(L, L)) > 0.5
    k = np.fft.fftfreq(L, 1 / L).astype(np.int64)
    return len(np.unique((k[:, None] ** 2 + 2 * k[None, :] ** 2)[ac])) - 1
for R in (100, 200, 400, 800):
    ind, a = region(R * R)
    out = []
    for name, cls in (('order b even', (a[None, :] % 2 == 0) & (a[:, None] == a[:, None])),
                      ('a=b mod 2', (a[:, None] - a[None, :]) % 2 == 0),
                      ('ideal a even', (a[:, None] % 2 == 0) & (a[None, :] == a[None, :])),
                      ('{0} u {sqrt(-2)+... random pair: a even&b even or (a,b)=(1,0) mod 2}', ((a[:, None] % 2 == 0) & (a[None, :] % 2 == 0)) | ((a[:, None] % 2 == 1) & (a[None, :] % 2 == 0)))):
        S = ind & cls
        nS = int(S.sum()); DS = D_of(S)
        lo, hi = 0, R * R
        while lo < hi:
            mid = (lo + hi) // 2
            if int(region(mid)[0].sum()) >= nS: hi = mid
            else: lo = mid + 1
        Dd = D_of(region(lo)[0])
        out.append(f'{name}: |S|={nS} D(S)={DS} D(disc)={Dd} ratio {DS/Dd:.4f}')
    print(f'R={R}: ' + ' | '.join(out[:3])); sys.stdout.flush()
