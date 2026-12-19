#!/usr/bin/env python3
"""Reviewer's independent brute force of D(M) sqrt(log n)/n for model sets in Z[zeta_m], m = 12 or 5.
M = { z in Z[zeta] : |z| <= R, |sigma z| <= r }.  Squared distances are exact elements of O_F,
stored as integer pairs.  Two counts:
  exact : distinct |z-w|^2 over all pairs (only for small n)
  box   : distinct N(u), u in Z[zeta], 0<|u|<=2R, |sigma u|<=2r  (upper bound; equals
          #{a in O_F totally positive in the box, a a relative norm of an integer})
"""
import sys, math, numpy as np

def setup(m):
    z = np.exp(2j*np.pi/m)
    s = {12: 5, 5: 2}[m]
    phys = np.array([z**k for k in range(4)])
    intl = np.array([z**(s*k) for k in range(4)])
    return phys, intl

def norm_pair(m, V):
    V = V.astype(np.int64)
    s0 = (V*V).sum(1)
    s1 = V[:,0]*V[:,1]+V[:,1]*V[:,2]+V[:,2]*V[:,3]
    s2 = V[:,0]*V[:,2]+V[:,1]*V[:,3]
    s3 = V[:,0]*V[:,3]
    if m == 12:   # zeta+1/zeta = sqrt3, zeta^2+zeta^-2 = 1, zeta^3+zeta^-3 = 0
        return s0+s2, s1
    else:         # t1 = zeta+1/zeta, t2 = zeta^2+zeta^-2 = zeta^3+zeta^-3 = -1-t1 ; zeta^4+.. no: i-j<=3
        # s0 + s1 t1 + s2 t2 + s3 t2  = (s0 - s2 - s3) + (s1 - s2 - s3) t1
        return s0-s2-s3, s1-s2-s3

def enum(m, R, r):
    phys, intl = setup(m)
    # real 4x4 matrix A: v -> (Re z, Im z, Re z', Im z')
    A = np.array([phys.real, phys.imag, intl.real, intl.imag])
    Ai = np.linalg.inv(A)
    # bound on |v1|,|v2|
    bnd = [int(math.ceil(np.linalg.norm(Ai[k,:2])*R + np.linalg.norm(Ai[k,2:])*r))+1 for k in range(4)]
    # for given v0,v1 solve internal part for v2,v3: intl[2] v2 + intl[3] v3 = z' - intl[0]v0 - intl[1]v1
    B = np.array([[intl[2].real, intl[3].real],[intl[2].imag, intl[3].imag]])
    Bi = np.linalg.inv(B)
    k = int(math.ceil(np.abs(Bi).sum(1).max()*r))+1
    out = []
    v1 = np.arange(-bnd[1], bnd[1]+1)
    offs = [(a,b) for a in range(-k,k+1) for b in range(-k,k+1)]
    for v0 in range(-bnd[0], bnd[0]+1):
        t = -(intl[0]*v0 + intl[1]*v1)
        c2 = Bi[0,0]*t.real + Bi[0,1]*t.imag
        c3 = Bi[1,0]*t.real + Bi[1,1]*t.imag
        b2 = np.rint(c2).astype(np.int64); b3 = np.rint(c3).astype(np.int64)
        for (a,b) in offs:
            w2 = b2+a; w3 = b3+b
            zi = intl[0]*v0 + intl[1]*v1 + intl[2]*w2 + intl[3]*w3
            zp = phys[0]*v0 + phys[1]*v1 + phys[2]*w2 + phys[3]*w3
            ok = (zi.real**2+zi.imag**2 <= r*r+1e-9) & (zp.real**2+zp.imag**2 <= R*R+1e-9)
            if ok.any():
                out.append(np.stack([np.full(ok.sum(), v0), v1[ok], w2[ok], w3[ok]], 1))
    V = np.concatenate(out) if out else np.zeros((0,4), np.int64)
    V = np.unique(V, axis=0)
    return V

def ndistinct(a, b):
    key = a.astype(np.int64)*(1<<31) + b.astype(np.int64)   # |b| << 2^30
    return np.unique(key)

def exact_D(m, V):
    n = len(V); keys = []
    V = V.astype(np.int64)
    ch = max(1, 4_000_000//n)
    acc = np.zeros(0, np.int64)
    for i in range(0, n, ch):
        d = (V[i:i+ch, None, :] - V[None, :, :]).reshape(-1, 4)
        a, b = norm_pair(m, d)
        acc = np.union1d(acc, ndistinct(a, b))
    return len(acc) - 1   # remove 0

if __name__ == "__main__":
    m = int(sys.argv[1]); r = float(sys.argv[2]); Rs = [float(x) for x in sys.argv[3:]]
    print(f"# m={m} r={r}  columns: R n D_exact D_box  D_exact*sqrt(log n)/n  D_box*sqrt(log n)/n", flush=True)
    for R in Rs:
        V = enum(m, R, r); n = len(V)
        U = enum(m, 2*R, 2*r)
        a, b = norm_pair(m, U)
        Db = len(ndistinct(a, b)) - 1
        De = exact_D(m, V) if n <= 30000 else -1
        sl = math.sqrt(math.log(n))/n
        print(R, n, De, Db, (f"{De*sl:.4f}" if De>0 else "-"), f"{Db*sl:.4f}", flush=True)
