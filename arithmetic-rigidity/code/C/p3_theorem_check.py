#!/usr/bin/env python3
"""Phase 3, Task 1(b): numerical checks of the ingredients of Theorem S (journal/C-phase3-subsets.md, section 3).
 (1) sieve factor V(G) for Z[i] and Z[w] and V(G) sqrt(log G);
 (2) Q_G(X) = #{n <= X : n a norm, all prime factors > G} against b V(G) X / sqrt(log X);
 (3) the pigeonhole lemma on explicit sets S in Z[i]: for every z0 with |z0| <= lam R the least N(beta),
     beta z0 in S-S, is <= G = 4 J^2;  and the resulting lower bound against the true D(S).
Run: python3 p3_theorem_check.py > p3_theorem_check.log   (about 1 minute)
"""
import numpy as np, math
rng = np.random.default_rng(1)

def primes_upto(n):
    s = np.ones(n+1, bool); s[:2] = False
    for p in range(2, int(n**0.5)+1):
        if s[p]: s[p*p::p] = False
    return np.nonzero(s)[0]

def V(G, lat):
    """local density of 'no prime factor <= G' among norms: split (1-1/p), inert (1-1/p^2), ramified (1-1/p)"""
    v = 1.0
    for p in primes_upto(int(G)):
        if lat == 'Zi':
            v *= (1-1/p) if (p == 2 or p % 4 == 1) else (1-1/p**2)
        else:
            v *= (1-1/p) if (p == 3 or p % 3 == 1) else (1-1/p**2)
    return v

print("(1) V(G) and V(G) sqrt(log G)")
for lat, b in [('Zi', 0.764223654), ('Zw', 0.638909405)]:
    row = []
    for G in [2, 3, 5, 10, 30, 100, 1000, 10**4, 10**5, 10**6, 10**7]:
        v = V(G, lat); row.append(f"G={G}: {v:.4f} ({v*math.sqrt(math.log(G)):.4f})")
    print(f"  {lat}: " + "; ".join(row))
print("  Mertens limit of V(G) sqrt(log G) for Z[i]: 0.5*sqrt(8 e^-gamma/pi)*sqrt(prod_{p=3(4)}(1-p^-2)) =",
      0.5*math.sqrt(8*math.exp(-0.5772156649)/math.pi)*math.sqrt(1/(2*0.764223654**2)))

print("\n(2) Q_G(X) against b V(G) X/sqrt(log X)   (Z[i]; b = 0.7642; slow convergence as for Landau's theorem)")
X = 10**7
spf = np.zeros(X+1, dtype=np.int32)
for p in primes_upto(X):
    v = spf[p::p]; v[v == 0] = p
isnorm = np.ones(X+1, bool); isnorm[0] = False
rough_min = np.full(X+1, 2**31-1, dtype=np.int64)   # least prime factor
rough_min[2:] = spf[2:]
# norm test: every prime = 3 mod 4 to an even power
for p in primes_upto(X):
    if p % 4 == 3:
        pk = p
        while pk <= X:
            # numbers with p^k || n, k odd: multiples of pk not of pk*p, for odd k
            idx = np.arange(pk, X+1, pk)
            idx = idx[(idx // pk) % p != 0]
            isnorm[idx] = False
            pk *= p*p
for G in [1, 5, 13, 50, 200]:
    for Xc in [10**5, 10**6, 10**7]:
        cnt = int((isnorm[1:Xc+1] & (rough_min[1:Xc+1] > G)).sum())
        pred = 0.764223654*V(G, 'Zi')*Xc/math.sqrt(math.log(Xc))
        print(f"  G={G:4d} X={Xc:9d}: Q_G(X) = {cnt:8d}   b V(G) X/sqrt(log X) = {pred:10.0f}   ratio {cnt/pred:.3f}")

print("\n(3) pigeonhole lemma and the lower bound on explicit subsets of the Z[i] disc of radius R = 60")
R = 60
m = R+1
a, b = np.meshgrid(np.arange(-m, m+1), np.arange(-m, m+1), indexing='ij'); a = a.ravel(); b = b.ravel()
k = a*a+b*b <= R*R; a = a[k]; b = b[k]; N = len(a)
def diffset(mask):
    L = 4*m+8
    ind = np.zeros((L, L), np.float32); ind[a[mask]+m, b[mask]+m] = 1
    f = np.fft.rfft2(ind); ac = np.fft.irfft2(f*np.conj(f), s=(L, L)) > 0.5
    return ac, L
tests = {'random density 0.3': rng.random(N) < 0.3,
         'random density 0.05': rng.random(N) < 0.05,
         'ideal (2+i)(3+2i), density 1/65': ((a+2*b) % 5 == 0) & ((a+8*b) % 13 == 0),
         'union of 5 random cosets mod 8 (density 5/64)': np.isin((a % 8)*8 + (b % 8), rng.choice(64, 5, replace=False)),
         'annulus 0.9R..R': a*a+b*b >= 0.81*R*R}
t = 0.5
for name, mask in tests.items():
    n = int(mask.sum()); delta = n/(math.pi*R*R)
    lam = t*math.sqrt(math.pi*delta)
    J = (1 + (1/math.sqrt(2))*(math.sqrt(math.pi*delta) + 1/R))/((1-t)*math.sqrt(math.pi*delta)) + 1e-9
    G = 4*J*J
    ac, L = diffset(mask)
    # all beta with |beta| <= 2J
    Jm = int(2*J)+1
    ba, bb = np.meshgrid(np.arange(-Jm, Jm+1), np.arange(-Jm, Jm+1), indexing='ij'); ba = ba.ravel(); bb = bb.ravel()
    kb = (ba*ba+bb*bb <= 4*J*J) & (ba*ba+bb*bb > 0); ba = ba[kb]; bb = bb[kb]; nb = ba*ba+bb*bb
    worst = 0; fails = 0; cnt = 0; norms_found = set()
    zr = int(lam*R)+1
    for x in range(-zr, zr+1):
        for y in range(-zr, zr+1):
            nz = x*x+y*y
            if nz == 0 or nz > lam*lam*R*R: continue
            cnt += 1
            pa = ba*x - bb*y; pb = ba*y + bb*x            # beta * z0
            ok = (np.abs(pa) < L//2) & (np.abs(pb) < L//2)
            hit = np.zeros(len(ba), bool)
            hit[ok] = ac[pa[ok] % L, pb[ok] % L]
            if not hit.any(): fails += 1; continue
            worst = max(worst, int(nb[hit].min()))
    # true D
    ia, ib = np.nonzero(ac); ia = np.where(ia > L//2, ia-L, ia); ib = np.where(ib > L//2, ib-L, ib)
    Dtrue = len(np.unique(ia*ia+ib*ib)) - 1
    # lower bound of the theorem at this finite size: G-rough norms <= lam^2 R^2
    Xb = int(lam*lam*R*R)
    Q = int((isnorm[1:Xb+1] & (rough_min[1:Xb+1] > G)).sum())
    print(f"  {name:48s} n={n:5d} delta={delta:.3f} lam R={lam*R:5.1f} G={G:7.1f}: z0 tested {cnt:5d}, failures {fails}, "
          f"max over z0 of least N(beta) = {worst:4d};  bound Q_G(lam^2R^2) = {Q:4d} <= D(S) = {Dtrue}")
