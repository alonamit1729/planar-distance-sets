#!/usr/bin/env python3
# N, phase 12.  K = Q(u), u^4-u^3-u^2-u+1 (d_K=-507, e=l=1, s=0), O_K = Z[u].
# Exact number of distinct distances D(S) for subsets S of the box set M = O_K cap {|z|<=R, |x|<=R, |y|<=R}
# (z = Euclidean coordinate, (x,y) = the two real embeddings above the Lorentzian place of F=Q(sqrt13)).
# S-S by a 4-dimensional FFT autocorrelation; distances = distinct values of N_{K/F}(d) = A + B*(1+sqrt13)/2.
# Output: D, |S|, kappa(S) = D sqrt(log|S|)/|S|, and kappa(S)/kappa(M).
import numpy as np, math, sys
roots = np.roots([1,-1,-1,-1,1])
lam = max(r.real for r in roots if abs(r.imag) < 1e-9)
cu = [r for r in roots if r.imag > 1e-9][0]
P = np.array([[(cu**k).real for k in range(4)], [(cu**k).imag for k in range(4)], [lam**k for k in range(4)], [lam**(-k) for k in range(4)]])
Pinv = np.linalg.inv(P)
def points(R0, R1):
    b = np.array([R0, R0, R1, R1]); lim = np.floor(np.abs(Pinv) @ b).astype(int) + 1
    rng = [np.arange(-l, l+1) for l in lim]
    G = np.stack(np.meshgrid(*rng, indexing='ij')).reshape(4, -1)
    v = P @ G
    ok = (v[0]**2+v[1]**2 <= R0*R0) & (np.abs(v[2]) <= R1) & (np.abs(v[3]) <= R1)
    return G[:, ok].astype(np.int64), v[:, ok], lim
def D_of(pts, lim):
    shp = tuple(int(4*l+3) for l in lim)
    ind = np.zeros(shp, dtype=np.float32)
    ind[tuple(pts[i]+lim[i] for i in range(4))] = 1.0
    f = np.fft.rfftn(ind); ac = np.fft.irfftn(f*np.conj(f), s=shp)
    idx = np.nonzero(ac > 0.5)
    d = [np.where(idx[i] > shp[i]//2, idx[i]-shp[i], idx[i]).astype(np.int64) for i in range(4)]
    a,b,c,dd = d
    A = a*a+b*b+c*c+dd*dd+a*c+b*dd+3*a*dd; Bt = a*b+b*c+c*dd+a*c+b*dd+a*dd
    nz = (A != 0) | (Bt != 0)
    return len(np.unique(A[nz]*(1<<31)+Bt[nz]))
rs = np.random.default_rng(12)
print("limits if the per-place constants were sharp: full box 4 m_K = 5.512; lower bound of the note m_K = 1.378")
for R in [float(a) for a in sys.argv[1:]] or [6, 9, 13]:
    pts, v, lim = points(R, R)
    x, y = v[2], v[3]; n = pts.shape[1]
    a, b, c, d = pts
    fam = {
      "full box M": np.ones(n, bool),
      "half box x>=0 (rectangle)": x >= 0,
      "quarter box x,y>=0 (rectangle)": (x >= 0) & (y >= 0),
      "Eucl. half disc Re z>=0": v[0] >= 0,
      "Lorentz diamond |x|+|y|<=R": np.abs(x)+np.abs(y) <= R,
      "Lorentz disc x^2+y^2<=R^2": x*x+y*y <= R*R,
      "star |x|^.5+|y|^.5<=R^.5": np.sqrt(np.abs(x))+np.sqrt(np.abs(y)) <= math.sqrt(R),
      "hyperbolic cross |xy|<=R^2/4": np.abs(x*y) <= R*R/4,
      "random density 1/2": rs.random(n) < 0.5,
      "random density 1/4": rs.random(n) < 0.25,
      "periodic: a even (index 2, not an ideal)": a % 2 == 0,
      "periodic: a+b+c+d even (index 2)": (a+b+c+d) % 2 == 0,
      "periodic: 2 O_K (ideal)": (a%2==0)&(b%2==0)&(c%2==0)&(d%2==0),
      "periodic: {0,1} mod 2 O_K": (b%2==0)&(c%2==0)&(d%2==0),
      "diamond, a even": (np.abs(x)+np.abs(y) <= R) & (a % 2 == 0),
    }
    k0 = None
    print(f"R={R:g}  n=|M|={n}")
    for name, m in fam.items():
        s = int(m.sum())
        if s < 50: continue
        D = D_of(pts[:, m], lim); kap = D*math.sqrt(math.log(s))/s
        if k0 is None: k0 = kap
        print(f"   {name:42s} |S|={s:7d} dens={s/n:.3f} D={D:8d} kappa={kap:.4f} ratio to full={kap/k0:.4f}", flush=True)
