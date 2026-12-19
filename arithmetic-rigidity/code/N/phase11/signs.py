#!/usr/bin/env python3
# N, phase 11.  K = Q(u), u^4-u^3-u^2-u+1 (d_K=-507).  Check of Theorem NC-A (sign independence) and of
# Theorem NC-B's mechanism: norms in the image box E(2B) by the sign of rho_2(nu), and realised fraction by
# t = |rho_2 nu|/(4R^2) in bins.  Point enumeration copied from ../phase9/realized.py.
import numpy as np, math, sys, time
roots = np.roots([1,-1,-1,-1,1])
lam = max(r.real for r in roots if abs(r.imag) < 1e-9)
cu = [r for r in roots if r.imag > 1e-9][0]
P = np.array([[(cu**k).real for k in range(4)], [(cu**k).imag for k in range(4)], [lam**k for k in range(4)], [lam**(-k) for k in range(4)]])
Pinv = np.linalg.inv(P)
tp = (1+math.sqrt(13))/2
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
print("4 m_K = 5.512; prediction of NC-A: each sign of rho_2 carries 2 m_K = 2.756")
for R in [int(a) for a in sys.argv[1:]] or [6, 9, 13, 18, 24]:
    n = points(R, R)[0].shape[1]
    pts, x, y = points(2*R, 2*R*math.sqrt(lam))
    k, A, Bt = key(pts)
    nz = (A!=0)|(Bt!=0); k=k[nz]; x=x[nz]; y=y[nz]; A=A[nz]; Bt=Bt[nz]
    r2 = A + Bt*tp
    inimg = np.abs(r2) <= 4.0*R*R
    inbox = (np.abs(x) <= 2*R) & (np.abs(y) <= 2*R)
    uk, idx, inv = np.unique(k[inimg], return_index=True, return_inverse=True)
    rv = r2[inimg][idx]; t = np.abs(rv)/(4.0*R*R)
    real = np.bincount(inv, weights=inbox[inimg].astype(float)) > 0
    L = math.sqrt(math.log(n))
    print(f"R={R} n={n}: norms with rho_2>0: {int((rv>0).sum())} ({(rv>0).sum()*L/n:.4f}), rho_2<0: {int((rv<0).sum())} ({(rv<0).sum()*L/n:.4f})")
    edges=[0,0.25,0.5,1/lam,0.7,0.8,0.9,1.0]
    print("   realised fraction by t: " + "  ".join(f"[{edges[i]:.2f},{edges[i+1]:.2f}): {real[(t>=edges[i])&(t<edges[i+1])].mean():.3f}" for i in range(len(edges)-1)), flush=True)
