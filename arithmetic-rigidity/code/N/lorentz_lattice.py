#!/usr/bin/env python3
# Investigator N, phase 8 (route R3).  Distinct "intervals" (x-x')(y-y') in the Lorentzian plane R^{1,1} (null coordinates):
# (a) the ring of integers of a real quadratic field embedded by its two real embeddings (interval = norm): c n/sqrt(log n);
# (b) the split lattice Z^2 (interval = product ab: the multiplication table problem, MORE than n/sqrt(log n)).
# D2 = number of distinct nonzero signed values of the form on lattice points of 2W; n = number of lattice points of W.
import numpy as np, math
def quad(d, R, shape):
    # O_k = Z[w], w = (1+sqrt d)/2 (d = 1 mod 4) or sqrt(d/4) (d = 0 mod 4)
    s = math.sqrt(d)
    if d % 4 == 1: w1, w2 = (1+s)/2, (1-s)/2; form = lambda a,b: a*a + a*b - ((d-1)//4)*b*b
    else: w1, w2 = s/2, -s/2; form = lambda a,b: a*a - (d//4)*b*b
    def pts(scale):
        L = int(4*scale*R) + 2
        a = np.arange(-L, L+1); A, B = np.meshgrid(a, a, indexing='ij'); A=A.ravel(); B=B.ravel()
        x = A + B*w1; y = A + B*w2
        ok = (np.abs(x) <= scale*R) & (np.abs(y) <= scale*R) if shape=='square' else (np.abs(x)+np.abs(y) <= scale*R*math.sqrt(2))
        return A[ok].astype(np.int64), B[ok].astype(np.int64)
    n = len(pts(1)[0]); A, B = pts(2); v = form(A, B); v = v[v != 0]
    return n, len(np.unique(v))
for d in [5, 8, 12, 13, 17, 21]:
    for shape in ['square', 'diamond']:
        for R in [200, 800]:
            n, D2 = quad(d, R, shape)
            print(f"O_k, d={d:3d} {shape:8s} R={R:4d} n={n:8d} D2={D2:8d} D2*sqrt(log n)/n={D2*math.sqrt(math.log(n))/n:.4f}", flush=True)
# split lattice Z^2 with form ab: square [-m,m]^2
for m in [200, 800, 2000]:
    a = np.arange(1, 2*m+1, dtype=np.int64)
    prod = np.unique(np.outer(a, a).ravel())
    D2 = 2*len(prod); n = (2*m+1)**2
    print(f"Z^2 split form  m={m:5d} n={n:9d} D2={D2:9d}  D2*sqrt(log n)/n={D2*math.sqrt(math.log(n))/n:.4f}  D2/n={D2/n:.4f}")
