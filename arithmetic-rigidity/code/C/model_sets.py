"""Exact counts n, D for cut-and-project ("model") sets, to compare D*sqrt(log n)/n.
[COMPUTED]  Investigator C, phase 1.  Run: python3 model_sets.py
 tri   : disc in Z[w]                      (K = Q(sqrt-3), d = 1)
 zeta8 : z = x + i y, x,y in Z[sqrt2]      (K = Q(zeta_8), CM, F = Q(sqrt2), q = 1)
 nonCM : z = x + i 2^(1/4) y, x,y in Z[r2] (K = Q(sqrt(-sqrt2)), F = Q(sqrt2), q = sqrt2,
         tau(q) < 0: the conjugate place is LORENTZIAN; window there = diamond |u|+|v|<=2S
         in null coordinates u,v = x' +- 2^(1/4) y')
Squared distances are exact elements A + B*sqrt2 of Z[sqrt2] (integers for tri)."""
import numpy as np, math, sys
r2 = math.sqrt(2.0); r4 = 2 ** 0.25

def count_D(codes_fn, pts):
    n = len(pts); vals = set(); B = 1 << 30
    for i in range(n - 1):
        d = pts[i + 1:] - pts[i]
        A, Bc = codes_fn(d)
        vals.update(np.unique(A * B + Bc).tolist())
    return len(vals)

def tri(R2):
    m = int(math.isqrt(R2)) * 2 + 2
    a, b = np.meshgrid(np.arange(-m, m + 1), np.arange(-m, m + 1))
    a = a.ravel(); b = b.ravel(); keep = a * a + a * b + b * b <= R2
    pts = np.stack([a[keep], b[keep]], 1).astype(np.int64)
    f = lambda d: (d[:, 0] ** 2 + d[:, 0] * d[:, 1] + d[:, 1] ** 2, 0 * d[:, 0])
    return pts, f

def quartic(kind, T, S):
    """Euclid window |z|^2 <= T at the identity place; second place window size S."""
    m = int(math.sqrt(T) + S) + 2
    rng = np.arange(-m, m + 1)
    a, b, c, d = np.meshgrid(rng, rng, rng, rng, indexing='ij')
    a, b, c, d = [t.ravel() for t in (a, b, c, d)]
    x = a + b * r2; y = c + d * r2; xc = a - b * r2; yc = c - d * r2
    if kind == 'zeta8':
        keep = (x * x + y * y <= T) & (xc * xc + yc * yc <= S * S)
        f = lambda D: (D[:, 0] ** 2 + 2 * D[:, 1] ** 2 + D[:, 2] ** 2 + 2 * D[:, 3] ** 2,
                       2 * D[:, 0] * D[:, 1] + 2 * D[:, 2] * D[:, 3])
    else:  # nonCM: delta = x^2 + sqrt2*y^2
        keep = (x * x + r2 * y * y <= T) & (np.maximum(np.abs(xc), r4 * np.abs(yc)) <= S)
        f = lambda D: (D[:, 0] ** 2 + 2 * D[:, 1] ** 2 + 4 * D[:, 2] * D[:, 3],
                       2 * D[:, 0] * D[:, 1] + D[:, 2] ** 2 + 2 * D[:, 3] ** 2)
    pts = np.stack([a[keep], b[keep], c[keep], d[keep]], 1).astype(np.int64)
    return pts, f

def report(name, pts, f):
    n = len(pts)
    if n < 3: return
    D = count_D(f, pts)
    print(f"{name:28s} n={n:6d} D={D:7d}  D/n={D/n:7.4f}  D*sqrt(log n)/n={D*math.sqrt(math.log(n))/n:7.4f}", flush=True)

if __name__ == '__main__':
    for R2 in (100, 300, 900, 1600):
        report(f"tri R^2={R2}", *tri(R2))
    for kind in ('zeta8', 'nonCM'):
        for T, S in ((9, 3), (16, 4), (25, 5), (36, 6), (49, 7), (36, 3), (16, 8)):
            report(f"{kind} T={T} S={S}", *quartic(kind, T, S))
