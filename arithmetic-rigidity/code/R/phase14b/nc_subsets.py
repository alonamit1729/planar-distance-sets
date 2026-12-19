#!/usr/bin/env python3
# R, phase 14b (referee B).  K = Q(u), u^4-u^3-u^2-u+1 (d_K=-507, F=Q(sqrt13), (e,l,s)=(1,1,0), m_K=1.3780).
# Attempt to find dense subsets S of the box set M(O_K,R) with few distances.  D(S) exact (FFT autocorrelation
# on Z^4, distances = distinct relative norms).  Each S is compared with the balanced DIAMOND and the FULL BOX
# of (nearly) the same cardinality, because convergence to the limits (2 m_K, 4 m_K) is slow.
# Theorem MS_nc claims liminf kappa >= m_K = (limit of the diamond)/2:  alarm if kappa(S)/kappa(diamond,same n) < 0.5.
import numpy as np, math, sys
import scipy.fft as sf
roots = np.roots([1,-1,-1,-1,1])
re = sorted(r.real for r in roots if abs(r.imag) < 1e-9)
lam, lam2 = re[1], re[0]            # two real embeddings (lam*lam2 = 1 ? checked below)
cu = [r for r in roots if r.imag > 1e-9][0]
P = np.array([[(cu**k).real for k in range(4)], [(cu**k).imag for k in range(4)], [lam**k for k in range(4)], [lam2**k for k in range(4)]])
Pinv = np.linalg.inv(P)
def lattice(R0, Rx, Ry):
    b = np.array([R0, R0, Rx, Ry]); lim = np.floor(np.abs(Pinv) @ b).astype(int) + 1
    rng = [np.arange(-l, l+1) for l in lim]
    G = np.stack(np.meshgrid(*rng, indexing='ij')).reshape(4, -1)
    v = P @ G
    ok = (v[0]**2+v[1]**2 <= R0*R0) & (np.abs(v[2]) <= Rx) & (np.abs(v[3]) <= Ry)
    return G[:, ok].astype(np.int64), v[:, ok], lim
def normAB(a, b, c, dd):
    # N_{K/F}(a+bu+cu^2+du^3) = A + B*w,  verified against embeddings in selftest()
    A = a*a+b*b+c*c+dd*dd+a*c+b*dd+3*a*dd; Bt = a*b+b*c+c*dd+a*c+b*dd+a*dd
    return A, Bt
def D_of(pts, lim):
    shp = tuple(int(4*l+3) for l in lim)
    ind = np.zeros(shp, dtype=np.float64)
    ind[tuple(pts[i]+lim[i] for i in range(4))] = 1.0
    f = sf.rfftn(ind, workers=2); ac = sf.irfftn(f*np.conj(f), s=shp, workers=2); del f, ind
    idx = np.nonzero(ac > 0.5); del ac
    d = [np.where(idx[i] > shp[i]//2, idx[i]-shp[i], idx[i]).astype(np.int64) for i in range(4)]
    A, Bt = normAB(*d)
    nz = (A != 0) | (Bt != 0)
    return len(np.unique(A[nz]*(1<<31)+Bt[nz]))
def selftest():
    pts, v, lim = lattice(3.2, 3.2, 3.2)
    n = pts.shape[1]
    z = v[0]+1j*v[1]
    d2 = np.abs(z[:, None]-z[None, :])**2
    # exact distinct distances via high-precision rounding of |z-z'|^2 (injective on F; spacing checked)
    vals = np.unique(np.round(d2[d2 > 1e-9], 7))
    brute = len(vals)
    fftD = D_of(pts, lim)
    # check formula: A + B*w at the Euclidean place equals |z|^2, for both conjugates of w
    A, Bt = normAB(*pts)
    best = None
    for w in [(1+math.sqrt(13))/2, (1-math.sqrt(13))/2]:
        err = np.max(np.abs(A+Bt*w-np.abs(z)**2)); errL = np.max(np.abs(A+Bt*w-v[2]*v[3]))
        print(f"selftest: w={w:.4f}: max|A+Bw-|z|^2|={err:.2e}, max|A+Bw-xy|={errL:.2e}")
    print(f"selftest: n={n}, brute-force distinct distances={brute}, FFT/norm count={fftD}, lam*lam2={lam*lam2:.6f}")
    return brute == fftD
def kappa(D, s): return D*math.sqrt(math.log(s))/s
_cache = {}
def ref(kind, s_target, Rtop):
    """balanced diamond / full box with about s_target points (radius chosen by bisection on the count)."""
    lo, hi = 2.0, Rtop*1.3
    for _ in range(30):
        mid = (lo+hi)/2
        pts, v, lim = lattice(mid, mid, mid)
        m = (np.abs(v[2])+np.abs(v[3]) <= mid) if kind == 'd' else np.ones(pts.shape[1], bool)
        if m.sum() < s_target: lo = mid
        else: hi = mid
        if abs(m.sum()-s_target) <= 0.004*s_target: break
    key = (kind, round(mid, 4))
    if key not in _cache:
        _cache[key] = (int(m.sum()), D_of(pts[:, m], lim))
    s, D = _cache[key]
    return s, kappa(D, s)
if __name__ == "__main__":
    assert selftest()
    rs = np.random.default_rng(14)
    for R in [float(a) for a in sys.argv[1:]] or [9, 13]:
        E = 4.0  # eccentricity for the eccentric windows; the ambient box is |x|<=E R, |y|<=R (still a box set)
        pts, v, lim = lattice(R, E*R, R)
        zr = np.sqrt(v[0]**2+v[1]**2)/R; x, y = v[2]/R, v[3]/R; n = pts.shape[1]
        a, b, c, d = pts
        ax, ay = np.abs(x), np.abs(y)
        inbox = (ax <= 1)
        dia = ax+ay <= 1
        fam = {
          "full balanced box |x|,|y|<=R": inbox,
          "full eccentric box |x|<=4R,|y|<=R": np.ones(n, bool),
          "diamond |x|+|y|<=R": dia,
          "eccentric diamond |x|/4+|y|<=R": ax/4+ay <= 1,
          "eccentric diamond |x|/4+4|y|<=R": ax/4+4*ay <= 1,
          "thin box |x|<=R,|y|<=R/8": inbox & (ay <= 1/8),
          "L^1.5 ball": inbox & (ax**1.5+ay**1.5 <= 1),
          "L^0.8 ball": inbox & (ax**0.8+ay**0.8 <= 1),
          "coupled |z|^2+(|x|+|y|)^2<=R^2": zr**2+(ax+ay)**2 <= 1,
          "coupled cone |z|+|x|+|y|<=R": zr+ax+ay <= 1,
          "coupled |z|^2+|x|+|y|<=R..": zr**2+ax+ay <= 1,
          "hyperbola window |xy|<=R^2/4 in bal. box": inbox & (ax*ay <= 0.25),
          "hyperbola window |xy|<=R^2/16 in bal. box": inbox & (ax*ay <= 1/16),
          "hyperbola window |xy|<=R^2/4 in ecc. box": ax*ay <= 0.25,
          "hyperbola window |xy|<=R^2/16 in ecc. box": ax*ay <= 1/16,
          "one-sign hyperbola 0<=xy<=R^2/4, bal.": inbox & (x*y >= 0) & (x*y <= 0.25),
          "U^1-like union: diamonds c=1,2,1/2": (dia | (ax/2+2*ay <= 1) | (2*ax+ay/2 <= 1)) & inbox,
          "U^1-like union: diamonds c=1,4": dia | (ax/4+4*ay <= 1),
          "diamond cap |xy|<=R^2/8 (octagon-like)": dia & (ax*ay <= 1/8),
          "diamond + arms |xy|<=R^2/64": dia | (inbox & (ax*ay <= 1/64)),
          "rot. rectangle |x-y|<=R/2,|x+y|<=R": (np.abs(x-y) <= 0.5) & (np.abs(x+y) <= 1),
          "diamond x disc |z|<=R/2 vs same-n diamond": dia & (zr <= 0.5),
          "quarter diamond x,y>=0": dia & (x >= 0) & (y >= 0),
          "half diamond x>=0": dia & (x >= 0),
          "diamond, Eucl. half disc": dia & (v[0] >= 0),
          "diamond, Eucl. annulus |z|>=R/2": dia & (zr >= 0.5),
          "diamond ∩ 2O_K (ideal)": dia & (a%2==0)&(b%2==0)&(c%2==0)&(d%2==0),
          "diamond ∩ {a even} (index 2)": dia & (a%2==0),
          "diamond ∩ {a+b+c+d even}": dia & ((a+b+c+d)%2==0),
          "diamond ∩ {a = 0 mod 3}": dia & (a%3==0),
          "diamond ∩ (2 cosets of 2O_K)": dia & (b%2==0)&(c%2==0)&(d%2==0),
          "diamond ∩ {N(z) even-ish: A+B even}": dia & ((normAB(a,b,c,d)[0]+normAB(a,b,c,d)[1])%2==0),
          "diamond ∩ {3 | A and 3 | B}": dia & (normAB(a,b,c,d)[0]%3==0) & (normAB(a,b,c,d)[1]%3==0),
          "diamond, random density 1/2": dia & (rs.random(n) < 0.5),
        }
        print(f"\nR={R:g}: ambient eccentric box n={n}, balanced box n={int(inbox.sum())}")
        print(f"{'set':44s} {'|S|':>7s} {'dens(bal.box)':>8s} {'D':>8s} {'kappa':>7s} {'k/k_diam(n)':>11s} {'k/k_box(n)':>10s}")
        for name, m in fam.items():
            s = int(m.sum())
            if s < 300: continue
            D = D_of(pts[:, m], lim); kap = kappa(D, s)
            sd, kd = ref('d', s, R); sb, kb = ref('b', s, R)
            flag = "  <-- ALARM (< 0.5)" if kap/kd < 0.5 else ("  < diamond" if kap/kd < 0.985 else "")
            print(f"{name:44s} {s:7d} {s/int(inbox.sum()):8.3f} {D:8d} {kap:7.4f} {kap/kd:11.4f} {kap/kb:10.4f}{flag}", flush=True)
