#!/usr/bin/env python3
# R, phase 14b.  Search for W subset R^2 (union of unit grid cells, N x N) minimising
#   ratio(W) = Leb{(x-x')(y-y') : (x,y),(x',y') in W} / |W|       (Lemma two-set (b): >= 1/2; diamond: 1).
# Exact for unions of cells: the image is the union over difference vectors (di,dj) of the interval
# [min,max] of dx*dy over dx in [di-1,di+1], dy in [dj-1,dj+1].  Simulated annealing over subsets, several starts.
import numpy as np, sys, math
from scipy.signal import fftconvolve
def ratio(W):
    N = W.shape[0]
    ac = fftconvolve(W.astype(float), W[::-1, ::-1].astype(float))  # (2N-1)^2, index (di+N-1, dj+N-1)
    I, J = np.nonzero(ac > 0.5)
    di = I-(N-1); dj = J-(N-1)
    c = np.stack([(di+s)*(dj+t) for s in (-1, 1) for t in (-1, 1)])
    lo = c.min(0); hi = c.max(0)
    o = np.argsort(lo); lo = lo[o]; hi = hi[o]
    cm = np.maximum.accumulate(hi)
    # union length
    start_new = np.r_[True, lo[1:] > cm[:-1]]
    seg_lo = lo[start_new]; seg_hi = np.maximum.reduceat(hi, np.nonzero(start_new)[0])
    return float((seg_hi-seg_lo).sum())/W.sum()
def diamond(N):
    c = (N-1)/2; i = np.arange(N)
    return (np.abs(i[:, None]-c)+np.abs(i[None, :]-c) <= N/2-0.5)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 14
rs = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 1)
sq = np.ones((N, N), bool)
print(f"N={N}: discretised diamond ratio={ratio(diamond(N)):.4f} (cells {diamond(N).sum()}), square ratio={ratio(sq):.4f}")
best_all = 9
for start in range(6):
    if start == 0: W = diamond(N).copy()
    elif start == 1: W = sq.copy()
    else: W = rs.random((N, N)) < 0.5
    minarea = N*N//8
    cur = ratio(W); best = cur; bestW = W.copy()
    T0 = 0.05
    steps = 6000
    for it in range(steps):
        T = T0*(1-it/steps)+1e-4
        i, j = rs.integers(N), rs.integers(N)
        W2 = W.copy(); W2[i, j] ^= True
        if rs.random() < 0.3:
            i2, j2 = rs.integers(N), rs.integers(N); W2[i2, j2] ^= True
        if W2.sum() < minarea: continue
        r2 = ratio(W2)
        if r2 < cur or rs.random() < math.exp(-(r2-cur)/T):
            W, cur = W2, r2
            if cur < best: best, bestW = cur, W.copy()
    print(f" start {start}: best ratio {best:.4f}, cells {bestW.sum()}")
    if best < best_all:
        best_all = best; keep = bestW.copy()
print("best overall", round(best_all, 4))
print("\n".join("".join("#" if v else "." for v in row) for row in keep))
