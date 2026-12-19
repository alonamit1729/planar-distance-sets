#!/usr/bin/env python3
# Investigator N, phase 8.  Brute-force distance counts for model sets of the quartic non-CM field of smallest m_K:
# K = Q(u), u^4 - u^3 - u^2 - u + 1 = 0 (d_K = -507, F = Q(sqrt 13), u = Salem number 1.7221).
# Embeddings: u -> e^{i theta} (physical plane), u -> lam, 1/lam (Lorentzian plane, null coordinates x, y).
# N_{K/F}(z) = z * tau(z), tau: u -> 1/u;  for z = a+bu+cu^2+du^3:
#   N = [a^2+b^2+c^2+d^2+ac+bd+3ad] + [ab+bc+cd+ac+bd+ad] t,   t = u+1/u = (1+sqrt13)/2.
# D2(W) = #{N(z): z in O_K cap 2W, z != 0} (upper bound for D(M), M = O_K cap W, asymptotically equal for convex symmetric W).
# Windows: physical disc |z| <= R0 times  (square) |x|,|y| <= R1   or  (diamond) |x|+|y| <= R1*sqrt2 (same area 4 R1^2... see code).
import numpy as np, sys, math, time
roots = np.roots([1,-1,-1,-1,1])
lam = max(r.real for r in roots if abs(r.imag) < 1e-9)
cu = [r for r in roots if r.imag > 1e-9][0]
P = np.array([[ (cu**k).real for k in range(4)], [(cu**k).imag for k in range(4)], [lam**k for k in range(4)], [lam**(-k) for k in range(4)]])
Pinv = np.linalg.inv(P)
def points(R0, R1, shape, scale):
    # lattice points with |z|<=scale*R0 and Lorentzian window scaled
    b = np.array([scale*R0, scale*R0, scale*R1*(math.sqrt(2) if shape=='diamond' else 1), scale*R1*(math.sqrt(2) if shape=='diamond' else 1)])
    lim = np.floor(np.abs(Pinv) @ b).astype(int) + 1
    out = []
    bb = np.arange(-lim[1], lim[1]+1); cc = np.arange(-lim[2], lim[2]+1); dd = np.arange(-lim[3], lim[3]+1)
    B, C, Dd = np.meshgrid(bb, cc, dd, indexing='ij'); B=B.ravel(); C=C.ravel(); Dd=Dd.ravel()
    base = P[:,1][:,None]*B + P[:,2][:,None]*C + P[:,3][:,None]*Dd
    for a in range(-lim[0], lim[0]+1):
        v = base + P[:,0][:,None]*a
        ok = (v[0]**2 + v[1]**2 <= (scale*R0)**2)
        if shape == 'square': ok &= (np.abs(v[2]) <= scale*R1) & (np.abs(v[3]) <= scale*R1)
        else: ok &= (np.abs(v[2]) + np.abs(v[3]) <= scale*R1*math.sqrt(2))   # area 4 R1^2 as the square
        idx = np.nonzero(ok)[0]
        if len(idx): out.append(np.stack([np.full(len(idx), a), B[idx], C[idx], Dd[idx]]))
    return np.concatenate(out, axis=1).astype(np.int64)
def norms(pts):
    a,b,c,d = pts
    A = a*a+b*b+c*c+d*d+a*c+b*d+3*a*d; Bt = a*b+b*c+c*d+a*c+b*d+a*d
    return A, Bt
print("lam =", lam, " window areas equal for square and diamond; predicted limits: square 4 m_K = 5.512, diamond 2 m_K = 2.756, m_K = 1.378")
for shape in ['square', 'diamond']:
    for R in [4, 6, 9, 13, 18, 24]:
        t0=time.time()
        n = points(R, R, shape, 1).shape[1]
        p2 = points(R, R, shape, 2)
        A, Bt = norms(p2)
        key = A*(1<<31) + Bt
        key = key[(A!=0)|(Bt!=0)]
        D2 = len(np.unique(key))
        # split by sign at the Lorentzian place: rho2(N) = A + Bt * t', t' = (1 - sqrt13)/2
        print(f"{shape:8s} R={R:3d} n={n:8d} |2W|={p2.shape[1]:9d} D2={D2:8d}  D2*sqrt(log n)/n={D2*math.sqrt(math.log(n))/n:.4f}  D2/n={D2/n:.4f}  ({time.time()-t0:.1f}s)", flush=True)
