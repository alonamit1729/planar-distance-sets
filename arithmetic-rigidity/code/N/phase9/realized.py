#!/usr/bin/env python3
# N, phase 9.  K = Q(u), u^4-u^3-u^2-u+1 (d_K=-507), window disc(R) x square(R) as in ../brute_quartic.py.
# For every relative norm nu of O_K with rho_1(nu) <= 4R^2, |rho_2(nu)| <= 4R^2 ("all norms in N(2B)"), decide whether
# it is realised by a point of 2B, and compute r_*(nu) = number of U^1-orbits (U^1 = +-<u>).
# Every such nu has a representative with |x| in [s/sqrt(lam), s*sqrt(lam)), s = sqrt|rho_2 nu|, so the window
# disc(2R) x square(2R sqrt(lam)) contains a full fundamental domain of every fibre.
import numpy as np, math, sys, time
roots = np.roots([1,-1,-1,-1,1])
lam = max(r.real for r in roots if abs(r.imag) < 1e-9)
cu = [r for r in roots if r.imag > 1e-9][0]
P = np.array([[(cu**k).real for k in range(4)], [(cu**k).imag for k in range(4)], [lam**k for k in range(4)], [lam**(-k) for k in range(4)]])
Pinv = np.linalg.inv(P)
tp = (1+math.sqrt(13))/2   # rho_2(t) = lam + 1/lam (Lorentzian place); at the Euclidean place t = 2cos(theta) = (1-sqrt13)/2
def points(R0, R1):
    b = np.array([R0, R0, R1, R1]); lim = np.floor(np.abs(Pinv) @ b).astype(int) + 1
    bb = np.arange(-lim[1], lim[1]+1); cc = np.arange(-lim[2], lim[2]+1); dd = np.arange(-lim[3], lim[3]+1)
    B, C, Dd = np.meshgrid(bb, cc, dd, indexing='ij'); B=B.ravel(); C=C.ravel(); Dd=Dd.ravel()
    base = P[:,1][:,None]*B + P[:,2][:,None]*C + P[:,3][:,None]*Dd
    out=[]; xs=[]; ys=[]
    for a in range(-lim[0], lim[0]+1):
        v = base + P[:,0][:,None]*a
        ok = (v[0]**2+v[1]**2 <= R0*R0) & (np.abs(v[2]) <= R1) & (np.abs(v[3]) <= R1)
        idx = np.nonzero(ok)[0]
        if len(idx):
            out.append(np.stack([np.full(len(idx), a), B[idx], C[idx], Dd[idx]])); xs.append(v[2][idx]); ys.append(v[3][idx])
    return np.concatenate(out, axis=1).astype(np.int64), np.concatenate(xs), np.concatenate(ys)
def key(pts):
    a,b,c,d = pts
    A = a*a+b*b+c*c+d*d+a*c+b*d+3*a*d; Bt = a*b+b*c+c*d+a*c+b*d+a*d
    return A*(1<<31)+Bt, A, Bt
print(f"lam={lam:.6f} log lam={math.log(lam):.4f}; one-orbit model fraction (1-1/lam)/log lam = {(1-1/lam)/math.log(lam):.4f}; 4 m_K = 5.512")
for R in [int(a) for a in sys.argv[1:]] or [6, 9, 13, 18, 24]:
    t0=time.time()
    n = points(R, R)[0].shape[1]
    pts, x, y = points(2*R, 2*R*math.sqrt(lam))
    k, A, Bt = key(pts)
    nz = (A!=0)|(Bt!=0)
    k=k[nz]; x=x[nz]; y=y[nz]; A=A[nz]; Bt=Bt[nz]
    r2 = A + Bt*tp                      # rho_2(nu) = x*y
    inimg = np.abs(r2) <= 4.0*R*R
    inbox = (np.abs(x) <= 2*R) & (np.abs(y) <= 2*R)
    s = np.sqrt(np.abs(r2)); fund = (np.abs(x) >= s/math.sqrt(lam)*(1-1e-12)) & (np.abs(x) < s*math.sqrt(lam)*(1-1e-12))
    uk, inv = np.unique(k[inimg], return_inverse=True)
    rstar = np.bincount(inv, weights=fund[inimg].astype(float))/2.0
    rbox = np.bincount(inv, weights=inbox[inimg].astype(float))
    t = np.zeros(len(uk)); t[inv] = np.abs(r2[inimg])/(4.0*R*R)
    Nall = len(uk); real = rbox > 0; D2 = int(real.sum())
    L = math.sqrt(math.log(n))
    print(f"R={R} n={n} N_all={Nall} D2={D2}  N_all*sqrt(log n)/n={Nall*L/n:.4f}  D2*sqrt(log n)/n={D2*L/n:.4f}  realised fraction={D2/Nall:.4f}  ({time.time()-t0:.0f}s)")
    lo = t < 1/lam
    print(f"   t<1/lam: {int(lo.sum())} norms, realised {int(real[lo].sum())} (proved: all);  t>=1/lam: {int((~lo).sum())} norms, realised fraction {real[~lo].mean():.4f}")
    print(f"   mean r_* = {rstar.mean():.3f}; non-integer or zero r_*: {int(((rstar<0.75)|(np.abs(rstar-np.round(rstar))>1e-9)).sum())}")
    p = np.minimum(1.0, np.log(1/np.maximum(t,1e-300))/math.log(lam))
    for a,b in [(1,1),(2,2),(3,4),(5,8),(9,16),(17,10**9)]:
        m = (~lo) & (rstar>=a) & (rstar<=b)
        if m.sum(): print(f"   t>=1/lam, r_* in [{a},{b}]: {int(m.sum()):8d} norms, realised {real[m].mean():.4f}; model 1-(1-p)^r_*: {(1-(1-p[m])**rstar[m]).mean():.4f}; one orbit p: {p[m].mean():.4f}")
    # multiplicities inside the box 2B: energy
    rb = rbox[real]
    print(f"   sum r_2B = {int(rb.sum())}, sum r_2B^2 = {int((rb*rb).sum())}, energy/(|2B| log|2B|) = {(rb*rb).sum()/(rb.sum()*math.log(rb.sum())):.4f}, max r_2B = {int(rb.max())}", flush=True)
