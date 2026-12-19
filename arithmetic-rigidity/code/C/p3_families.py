#!/usr/bin/env python3
"""Phase 3, Task 1(a): D(S) sqrt(log|S|)/|S| for families of subsets S of a lattice disc.
Lattices: Z[i] (form a^2+b^2) and Z[w] (form a^2+ab+b^2).  S-S is computed exactly by FFT
autocorrelation of the indicator of S; D(S) = number of distinct nonzero norms on S-S.
Run:  python3 p3_families.py > p3_families.log     (about 2-4 minutes)
"""
import numpy as np, math, sys
rng = np.random.default_rng(20261219)

def norm_form(lat, a, b):
    return a*a + b*b if lat == 'Zi' else a*a + a*b + b*b

def coords(lat, R):
    """all lattice points (a,b) with norm <= R^2, as integer arrays, plus planar coordinates"""
    m = int(R*1.16) + 2
    a, b = np.meshgrid(np.arange(-m, m+1), np.arange(-m, m+1), indexing='ij')
    a = a.ravel(); b = b.ravel()
    k = norm_form(lat, a, b) <= R*R
    return a[k], b[k]

def planar(lat, a, b):
    if lat == 'Zi': return a.astype(float), b.astype(float)
    return a + 0.5*b, (math.sqrt(3)/2)*b

def D_of(lat, a, b):
    """number of distinct nonzero norms of differences of the set {(a_i,b_i)}"""
    a0, b0 = a.min(), b.min()
    A = a - a0; B = b - b0
    La = int(A.max())+1; Lb = int(B.max())+1
    na = 1 << (2*La).bit_length(); nb = 1 << (2*Lb).bit_length()
    ind = np.zeros((na, nb), dtype=np.float32)
    ind[A, B] = 1.0
    f = np.fft.rfft2(ind)
    ac = np.fft.irfft2(f*np.conj(f), s=(na, nb))
    ia, ib = np.nonzero(ac > 0.5)
    ia = np.where(ia > na//2, ia - na, ia).astype(np.int64)
    ib = np.where(ib > nb//2, ib - nb, ib).astype(np.int64)
    nm = np.unique(norm_form(lat, ia, ib))
    return int((nm > 0).sum())

def report(name, lat, a, b, base=None):
    n = len(a)
    if n < 3:
        print(f"  {name:58s} n={n}"); return None
    D = D_of(lat, a, b)
    y = D*math.sqrt(math.log(n))/n
    extra = ''
    if base is not None:
        # disc of the same lattice with (about) n points, same finite-size regime
        extra = f"  ratio to disc of same n: {y/base(n):.3f}"
    print(f"  {name:58s} n={n:7d} D={D:7d}  D sqrt(log n)/n = {y:.4f}{extra}")
    sys.stdout.flush()
    return y

def disc_curve(lat, radii):
    pts = []
    for R in radii:
        a, b = coords(lat, R)
        n = len(a); D = D_of(lat, a, b)
        pts.append((math.log(n), D*math.sqrt(math.log(n))/n))
    xs = np.array([p[0] for p in pts]); ys = np.array([p[1] for p in pts])
    return lambda n: float(np.interp(math.log(n), xs, ys))

def families(lat, R):
    print(f"\n=== lattice {lat}, ambient disc radius R = {R} ===")
    base = disc_curve(lat, [4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384][: (10 if R <= 100 else 14)])
    a, b = coords(lat, R); x, y = planar(lat, a, b)
    N = len(a)
    rep = lambda name, k: report(name, lat, a[k], b[k], base)
    rep("disc (the model set M itself)", np.ones(N, bool))
    rep("sub-disc radius R/2", x*x+y*y <= R*R/4)
    rep("off-centre sub-disc radius R/2", (x-R/3)**2+(y-R/4)**2 <= R*R/4)
    # ideals / sublattices
    if lat == 'Zi':
        rep("ideal (1+i): a+b even", (a+b) % 2 == 0)
        rep("ideal (2+i): a+2b = 0 mod 5", (a+2*b) % 5 == 0)
        rep("ideal (3): a=b=0 mod 3", (a % 3 == 0) & (b % 3 == 0))
        rep("ideal (5): a=b=0 mod 5", (a % 5 == 0) & (b % 5 == 0))
        rep("ideal (2+i)(3+2i): norm 65", ((a+2*b) % 5 == 0) & ((a+8*b) % 13 == 0))
        rep("non-ideal sublattice Z+2iZ (order of conductor 2)", b % 2 == 0)
        rep("non-ideal sublattice Z+3iZ", b % 3 == 0)
        rep("non-ideal sublattice Z+5iZ", b % 5 == 0)
        rep("union of two cosets of (2+i): a+2b in {0,1} mod 5", ((a+2*b) % 5 <= 1))
        rep("union of ideals (2+i) and (2-i)", ((a+2*b) % 5 == 0) | ((a-2*b) % 5 == 0))
        rep("N(z) = 0 mod 5", (a*a+b*b) % 5 == 0)
        rep("N(z) = 1 mod 4 or 0 mod 4 (a+b odd or both even)", ((a*a+b*b) % 4 <= 1))
        rep("N(z) a nonzero square mod 5", np.isin((a*a+b*b) % 5, [1, 4]))
        rep("N(z) a square mod 13", np.isin((a*a+b*b) % 13, [0, 1, 3, 4, 9, 10, 12]))
        rep("a = b mod 5 (line through 0 in F_5^2, not an ideal)", (a-b) % 5 == 0)
        rep("a in {0,1} mod 4, b in {0,1} mod 4 (2x2 blocks)", (a % 4 <= 1) & (b % 4 <= 1))
        rep("a in {0,1,2} mod 6 (stripes)", (a % 6 <= 2))
    else:
        rep("ideal (sqrt-3): a-b = 0 mod 3", (a-b) % 3 == 0)
        rep("ideal (2): a=b=0 mod 2", (a % 2 == 0) & (b % 2 == 0))
        rep("ideal of norm 7: a+3b... (a-2b) = 0 mod 7", (a-2*b) % 7 == 0)
        rep("ideal of norm 91", ((a-2*b) % 7 == 0) & ((a-3*b) % 13 == 0))
        rep("non-ideal sublattice Z+2wZ", b % 2 == 0)
        rep("non-ideal sublattice Z+3wZ", b % 3 == 0)
        rep("Z[sqrt-3] (index 2): b even... a+b*w with b even", b % 2 == 0)
        rep("union of two cosets mod (sqrt-3)", (a-b) % 3 <= 1)
        rep("union of two ideals of norm 7", ((a-2*b) % 7 == 0) | ((a-4*b) % 7 == 0))
        rep("N(z) = 0 mod 7", (a*a+a*b+b*b) % 7 == 0)
        rep("N(z) = 1 mod 3", (a*a+a*b+b*b) % 3 == 1)
        rep("N(z) in {0,1} mod 3 ... all; N(z) a nonzero square mod 7", np.isin((a*a+a*b+b*b) % 7, [1, 2, 4]))
        rep("honeycomb: a-b != 0 mod 3", (a-b) % 3 != 0)
        rep("kagome: not (a,b both odd)", ~((a % 2 == 1) & (b % 2 == 1)))
        rep("stripes a in {0,1,2} mod 6", (a % 6 <= 2))
    # shapes (windows that are not discs)
    r2 = x*x + y*y
    rep("square window |x|,|y| <= R/sqrt2", (np.abs(x) <= R/math.sqrt(2)) & (np.abs(y) <= R/math.sqrt(2)))
    rep("regular hexagon window (inradius 0.9R/1.04)", (np.abs(y) <= 0.866*R) & (np.abs(0.5*y+0.866*x) <= 0.866*R) & (np.abs(0.5*y-0.866*x) <= 0.866*R))
    rep("ellipse semi-axes R, R/2", x*x + 4*y*y <= R*R)
    rep("half disc y >= 0", y >= 0)
    rep("strip |y| <= R/10", np.abs(y) <= R/10)
    rep("strip |y| <= 2", np.abs(y) <= 2)
    rep("annulus 0.7R <= |z| <= R", r2 >= 0.49*R*R)
    rep("annulus 0.95R <= |z| <= R", r2 >= 0.9025*R*R)
    rep("thin annulus R-1 <= |z| <= R (points near a circle)", r2 >= (R-1)**2)
    rep("two discs radius R/3 centred at +-(2R/3,0)", ((x-2*R/3)**2+y*y <= R*R/9) | ((x+2*R/3)**2+y*y <= R*R/9))
    rep("sector 0 <= arg <= pi/3", (y >= 0) & (y <= math.sqrt(3)*x))
    # random and Bohr-type sets
    rep("random subset, density 1/2", rng.random(N) < 0.5)
    rep("random subset, density 1/10", rng.random(N) < 0.1)
    al, be = math.sqrt(2), math.sqrt(5)
    fr = (al*a + be*b) % 1.0
    rep("Bohr set ||sqrt2 a + sqrt5 b|| < 1/8 (density 1/4)", (fr < 0.125) | (fr > 0.875))
    fr2 = (a/ (R*0.37)) % 1.0
    rep("periodic stripes of width 0.185R (period 0.37R)", fr2 < 0.5)
    # sumsets: (ideal disc) + small set
    if lat == 'Zi':
        k = (a % 5 == 0) & (b % 5 == 0)
        base_a, base_b = a[k], b[k]
        for name, sh in [("5Z[i] + {0,1}", [(0,0),(1,0)]), ("5Z[i] + {0,1,2}", [(0,0),(1,0),(2,0)]),
                         ("5Z[i] + {0,1,i,1+i}", [(0,0),(1,0),(0,1),(1,1)]),
                         ("5Z[i] + {0, 2+i} (inside the ideal (2+i))", [(0,0),(2,1)])]:
            aa = np.concatenate([base_a+s for s, t in sh]); bb = np.concatenate([base_b+t for s, t in sh])
            report("sumset " + name, lat, aa, bb, base)
    # multiplicatively defined sets
    nm = norm_form(lat, a, b)
    X = int(nm.max())
    spf = np.arange(X+1)
    for p in range(2, int(X**0.5)+1):
        if spf[p] == p: spf[p*p::p] = np.minimum(spf[p*p::p], p)
    om = np.zeros(X+1, dtype=np.int16); sq = np.ones(X+1, dtype=bool)
    for n_ in range(2, X+1):
        p = spf[n_]; m_ = n_//p
        om[n_] = om[m_] + (0 if m_ % p == 0 else 1)
    rep("z with omega(N z) >= 3 (many prime factors)", om[nm] >= 3)
    rep("z with omega(N z) <= 1 (prime powers: 'lattice primes')", (om[nm] <= 1) & (nm > 0))

for lat in ['Zi', 'Zw']:
    for R in [60, 240]:
        families(lat, R)
