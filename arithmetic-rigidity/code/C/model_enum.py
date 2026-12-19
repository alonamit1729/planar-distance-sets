"""Investigator C, phase 2. [COMPUTED] Direct enumeration of model sets M = {z in O_K : z in W}, W = product of
discs |tau z| <= R_j (CM-type places, including the physical one) and squares |tau' z|,|tau'' z| <= R_j
(Lorentzian places).  Reports n = |M| and
  D2 = #{ N_{K/F}(z) : 0 != z in O_K ∩ 2W }   (>= D(M); equal up to boundary effects, see --brute)
  Din = same with (2-eps)W  (a lower bound for D(M) once R is large; printed for eps = 0.1)
and y = D2*sqrt(log n)/n.   Usage: python3 model_enum.py NAME 'POLY' n1,n2,...  [--brute] [--radii a,b,..] [--diamond]
N_{K/F}(z) is identified exactly: its coordinates in the integral basis are recovered from the 2g complex
embeddings by a linear solve and rounding (residual checked < 1e-4), then hashed with random 64-bit weights."""
import sys, math, numpy as np, cypari2, time
DIAMOND = '--diamond' in sys.argv   # Lorentzian window |u|+|v| <= sqrt2*R (same area 4R^2 as the square)
S2 = math.sqrt(2.0)
def lor_in(u, v, R):
    return (np.abs(u) + np.abs(v) <= S2 * R) if DIAMOND else ((np.abs(u) <= R) & (np.abs(v) <= R))
pari = cypari2.Pari(); pari.allocatemem(10**9)

def field(pol):
    K = pari(f"nfinit({pol})"); deg = int(pari(f"poldegree({pol})")); g = deg // 2
    rts = [complex(r) for r in pari(f"polroots({pol})")]
    zk = pari(f"nfinit({pol}).zk")
    Emb = np.array([[complex(pari(f"subst(lift({zk[j]}),x,{r.real}+I*({r.imag}))")) for j in range(deg)] for r in rts])
    auts = pari(f"nfgaloisconj(nfinit({pol}))")
    c = None
    for i, r in enumerate(rts):
        if abs(r.imag) < 1e-9: continue
        for a in auts:
            v = complex(pari(f"subst(lift({a}),x,{r.real}+I*({r.imag}))"))
            if abs(v - r.conjugate()) < 1e-8: c = a; break
        if c is not None: break
    perm = []
    for r in rts:
        v = complex(pari(f"subst(lift({c}),x,{r.real}+I*({r.imag}))"))
        perm.append(int(np.argmin([abs(v - s) for s in rts])))
    places = []; seen = set()
    for i in range(deg):
        if i in seen: continue
        j = perm[i]; seen.update((i, j))
        if abs(rts[i].imag) > 1e-9 and abs(rts[j] - rts[i].conjugate()) < 1e-8: places.append(('cm', i, j))
        elif abs(rts[i].imag) < 1e-9 and abs(rts[j].imag) < 1e-9: places.append(('lor', i, j))
        else: raise SystemExit("complex place of F: not supported")
    dK = int(pari(f"nfinit({pol}).disc"))
    return deg, g, Emb, perm, places, dK

def enum(Emb, perm, places, radii, want_points=False):
    """all v in Z^deg with z=sum v_j w_j in the window given by radii (per place). Returns embeddings Z (N x deg)."""
    deg = Emb.shape[0]
    rows = []
    for (kind, i, j), R in zip(places, radii):
        if kind == 'cm': rows += [Emb[i].real / R, Emb[i].imag / R]
        else: rows += [Emb[i].real / (R * (S2 if DIAMOND else 1)), Emb[j].real / (R * (S2 if DIAMOND else 1))]
    B = np.array(rows)                      # y = B v, window: each block has norm/sup <= 1
    G = B.T @ B
    U = np.array(pari.matrix(deg, deg, [float(x) for x in G.ravel()]).qflllgram().sage() if False else
                 [[int(t) for t in row] for row in pari.matrix(deg, deg, [float(x) for x in G.ravel()]).qflllgram().mattranspose()]).T
    Br = B @ U; Binv = np.linalg.inv(Br)
    bound = [int(math.floor(sum(np.linalg.norm(Binv[i, 2*k:2*k+2]) * (1.0 if places[k][0] == 'cm' else math.sqrt(2))
                                for k in range(len(places))) + 1e-9)) for i in range(deg)]
    EU = Emb @ U                             # embeddings of the reduced basis
    rng = [np.arange(-b, b + 1) for b in bound]
    # chunk over the first two coordinates
    rest = (np.stack(np.meshgrid(*rng[2:], indexing='ij'), -1).reshape(-1, deg - 2) if deg > 2
            else np.zeros((1, 0), dtype=np.int64))
    Zrest = rest @ EU[:, 2:].T               # (M, deg) complex
    outZ = []; outV = []
    idx = [p[1] for p in places]; idx2 = [p[2] for p in places]
    for a in rng[0]:
        for b in rng[1]:
            Z = Zrest + a * EU[:, 0] + b * EU[:, 1]
            keep = np.ones(len(Z), bool)
            for (kind, i, j), R in zip(places, radii):
                if kind == 'cm': keep &= (Z[:, i].real**2 + Z[:, i].imag**2 <= R*R)
                else: keep &= lor_in(Z[:, i].real, Z[:, j].real, R)
            if keep.any():
                outZ.append(Z[keep])
                if want_points:
                    V = np.concatenate([np.full((keep.sum(), 1), a), np.full((keep.sum(), 1), b), rest[keep]], 1)
                    outV.append(V @ U.T)
    Z = np.concatenate(outZ) if outZ else np.zeros((0, deg), complex)
    return (Z, np.concatenate(outV)) if want_points else Z

rs = np.random.RandomState(12345); H = rs.randint(-2**62, 2**62, size=16, dtype=np.int64) | 1
def norm_keys(Z, Emb, perm, Einv):
    d = Z * Z[:, perm]                       # embeddings of delta = z * c(z)
    co = d @ Einv.T
    ci = np.rint(co.real)
    assert np.abs(co.real - ci).max() < 1e-4 and np.abs(co.imag).max() < 1e-4, "rounding failed"
    ci = ci.astype(np.int64)
    with np.errstate(over='ignore'):
        return (ci * H[:ci.shape[1]]).sum(1)

def run(name, pol, targets, radii_shape=None, brute=False):
    deg, g, Emb, perm, places, dK = field(pol); Einv = np.linalg.inv(Emb)
    ncm = sum(1 for p in places if p[0] == 'cm'); nl = len(places) - ncm
    shape = radii_shape or [1.0] * len(places)
    for nt in targets:
        # n ~ prod(vol)/covol, covol = 2^-ncm sqrt|dK|, vol = prod pi R^2 (cm) * prod 4R^2 (lor)
        s2g = nt * math.sqrt(abs(dK)) / ((2 * math.pi)**ncm * 4**nl * np.prod(np.array(shape)**2))
        s = s2g ** (1.0 / deg); R = [s * t for t in shape]
        t0 = time.time()
        Z = enum(Emb, perm, places, [2 * r for r in R])
        inW = np.ones(len(Z), bool); inIn = np.ones(len(Z), bool)
        for (kind, i, j), r in zip(places, R):
            for m, f in ((inW, 1.0), (inIn, 1.9)):
                if kind == 'cm': m &= (np.abs(Z[:, i]) <= f * r)
                else: m &= lor_in(Z[:, i].real, Z[:, j].real, f * r)
        n = int(inW.sum())
        nz = np.abs(Z[:, places[0][1]]) > 1e-9
        keys = norm_keys(Z[nz], Emb, perm, Einv)
        D2 = len(np.unique(keys)); Din = len(np.unique(keys[inIn[nz]]))
        L = math.sqrt(math.log(n))
        line = f"{name:16s} n={n:8d} |O∩2W|={len(Z):9d} D2={D2:8d} Din={Din:8d} y=D2*sqrt(ln n)/n={D2*L/n:7.4f} 1/ln n={1/math.log(n):.4f}"
        if brute and n <= 6000:
            Zm = Z[inW]; ks = set()
            for i in range(len(Zm) - 1):
                ks.update(np.unique(norm_keys(Zm[i+1:] - Zm[i], Emb, perm, Einv)).tolist())
            line += f"  BRUTE D(M)={len(ks)}"
        print(line + f"  [{time.time()-t0:.0f}s]", flush=True)

if __name__ == '__main__':
    name, pol = sys.argv[1], sys.argv[2]
    targets = [float(t) for t in sys.argv[3].split(',')]
    shape = None; brute = '--brute' in sys.argv
    if '--radii' in sys.argv: shape = [float(t) for t in sys.argv[sys.argv.index('--radii') + 1].split(',')]
    run(name, pol, targets, shape, brute)
