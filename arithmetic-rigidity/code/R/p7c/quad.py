#!/usr/bin/env python3
"""Reviewer, phase 7: independent test of LG_CM for imaginary quadratic fields, any ideal class.

usage: quad.py a b c m X [pari]
 form f = a x^2 + b x y + c y^2 = N(z)/N(ideal) for z = x*alpha1 + y*alpha2 in the ideal (so the residue classes
 of the ideal mod m*ideal are (x mod m, y mod m)).
 Global: R(n) = {(x,y) mod m : f(x,y) = n}, all n <= X.
 Local:  R_p(n) = {(x,y) mod p^k : exists p-adic (x',y') = (x,y) mod p^k, f(x',y') = n}, by Hensel-certified
         lifting mod p^L (a solution mod p^L with gradient valuation g, 2g+1 <= L, lifts).
 With 'pari': the classes gamma_p = [Pbar/P] in the ray class group mod m, the subset-sum (box) image, and the
 comparison 'box image = G_m  ==>  R(n) = prod R_p(n)'.
"""
import sys, math, itertools, collections
import numpy as np

a, b, c, m, X = [int(t) for t in sys.argv[1:6]]
use_pari = len(sys.argv) > 6
D = b * b - 4 * a * c
assert D < 0
print(f"form ({a},{b},{c}) disc {D}  m={m}  X={X}")

def factor(n):
    f = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            f[p] = f.get(p, 0) + 1; n //= p
        p += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

mf = factor(m)
LL = {2: 12, 3: 7, 5: 5, 7: 4, 11: 3, 13: 3}

# ---------- global ----------
ymax = int(math.sqrt(4 * a * X / (-D))) + 1
Rg = np.zeros(X + 1, dtype=object) if m * m > 62 else np.zeros(X + 1, dtype=np.int64)
big = m * m > 62
assert not big, "m too large for bitmask"
for y in range(-ymax, ymax + 1):
    # a x^2 + b y x + c y^2 <= X
    disc = b * b * y * y - 4 * a * (c * y * y - X)
    if disc < 0: continue
    s = math.isqrt(disc)
    x0 = math.ceil((-b * y - s) / (2 * a)) - 1
    x1 = math.floor((-b * y + s) / (2 * a)) + 1
    xs = np.arange(x0, x1 + 1, dtype=np.int64)
    v = a * xs * xs + b * y * xs + c * y * y
    ok = (v >= 1) & (v <= X)
    xs = xs[ok]; v = v[ok]
    cls = (xs % m) * m + (y % m)
    np.bitwise_or.at(Rg, v, np.int64(1) << cls)
norms = np.nonzero(Rg)[0]
print(f"number of n <= X represented: {len(norms)}")

# ---------- local ----------
def local_table(p, k):
    L = LL[p]
    q = p ** L
    xs = np.arange(q, dtype=np.int64)
    tab = np.zeros(q, dtype=np.int64)       # residue n mod p^L -> bitmask of classes mod p^k (certified)
    unc = np.zeros(q, dtype=bool)           # residues having an uncertified solution
    pk = p ** k
    for y in range(q):
        v = (a * xs * xs + b * y * xs + c * y * y) % q
        g1 = (2 * a * xs + b * y) % q
        g2 = (b * xs + 2 * c * y) % q
        # gradient valuation g = min(v(g1), v(g2)); certified iff 2g+1 <= L, i.e. g <= (L-1)//2
        gmax = (L - 1) // 2
        pg = p ** (gmax + 1)
        cert = (g1 % pg != 0) | (g2 % pg != 0)
        cls = (xs % pk) * pk + (y % pk)
        np.bitwise_or.at(tab, v[cert], np.int64(1) << cls[cert])
        unc[v[~cert]] = True
    return tab, unc, q

loc = {p: local_table(p, k) for p, k in mf.items()}
# classes mod m <-> tuples of classes mod p^k
plist = sorted(mf)
def combine(masks):
    """product set: bitmask over classes mod m"""
    out = 0
    for x in range(m):
        for y in range(m):
            ok = True
            for p, mk in zip(plist, masks):
                pk = p ** mf[p]
                if not (mk >> ((x % pk) * pk + (y % pk))) & 1: ok = False; break
            if ok: out |= 1 << (x * m + y)
    return out
cache = {}
def prodmask(n):
    key = tuple(int(loc[p][0][n % loc[p][2]]) for p in plist)
    if key not in cache: cache[key] = combine(key)
    return cache[key]

viol = 0; complete = 0; used = 0; aside = 0
Pm = np.zeros(X + 1, dtype=np.int64)
keep = np.zeros(X + 1, dtype=bool)
for n in norms:
    n = int(n)
    if any(loc[p][1][n % loc[p][2]] for p in plist):
        aside += 1; continue
    pmk = prodmask(n)
    Pm[n] = pmk; keep[n] = True
    used += 1
    g = int(Rg[n])
    if g & ~pmk: viol += 1
    if g == pmk: complete += 1
print(f"set aside (valuation too high for the lifting depth): {aside} = {aside/len(norms):.4f}")
print(f"(a) inclusion R(n) in prod R_p(n): violations {viol} of {used}")
print(f"    equality: {complete} of {used} = {complete/used:.4f}")
for Y in [10**4, 10**5, 10**6, 10**7]:
    if Y <= X:
        sel = keep[:Y + 1]
        eq = np.count_nonzero((Rg[:Y + 1] == Pm[:Y + 1]) & sel)
        print(f"    X={Y}: equality share {eq/np.count_nonzero(sel):.4f}")

# ---------- nu: valuation distribution of the norms, against d_e ----------
print("(c) valuation of n at p | m among represented n, against d_e (Lemma 2.1):")
def chi(p):   # splitting of p in the field
    if D % p == 0: return 0
    if p == 2: return 1 if D % 8 == 1 else -1
    return 1 if pow(D % p, (p - 1) // 2, p) == 1 else -1
for p in plist:
    t = chi(p)
    cnt = collections.Counter()
    nn = norms.copy(); e = np.zeros(len(nn), dtype=np.int64)
    while True:
        dv = nn % p == 0
        if not dv.any(): break
        e[dv] += 1; nn[dv] //= p
    for ee in range(0, 5):
        emp = np.count_nonzero(e == ee) / len(norms)
        if t >= 0: pr = p ** (-ee) * (1 - 1 / p)
        else: pr = p ** (-ee) * (1 - 1 / p ** 2) if ee % 2 == 0 else 0.0
        print(f"    p={p} ({'split' if t==1 else 'inert' if t==-1 else 'ramified'}) e={ee}: empirical {emp:.4f}  d_e {pr:.4f}")
    # unit part mod p (mod 8 for p=2) among e=0
    md = 8 if p == 2 else p
    u = norms[e == 0] % md
    cu = collections.Counter(u.tolist())
    tot = sum(cu.values())
    print(f"    p={p} unit part of n mod {md} (e=0): " + " ".join(f"{r}:{cu[r]/tot:.4f}" for r in sorted(cu)))

# ---------- (d): counts for B = A - A ----------
def nu_weights():
    """nu-measure of each combined mask: residues mod p^L that are local norms have equal nu-weight"""
    res = {}
    per = []
    for p in plist:
        tab, unc, q = loc[p]
        isn = (tab != 0) | unc
        cnt = collections.Counter(tab[isn & ~unc].tolist())
        tot = int(np.count_nonzero(isn))
        per.append(({k: v / tot for k, v in cnt.items()}, np.count_nonzero(unc) / tot))
    return per
per = nu_weights()
def mu(Bmask):
    tot = 0.0; tail = 1.0
    for combo in itertools.product(*[list(d.items()) for d, _ in per]):
        w = 1.0
        for _, ww in combo: w *= ww
        key = tuple(k for k, _ in combo)
        if key not in cache: cache[key] = combine(key)
        if cache[key] & Bmask: tot += w
    for _, u in per: tail *= (1 - u)
    return tot, 1 - tail
def diffset(A):
    B = 0
    for (x, y) in A:
        for (x2, y2) in A:
            B |= 1 << (((x - x2) % m) * m + ((y - y2) % m))
    return B
tests = {"{0,e1}": [(0, 0), (1, 0)], "{0,e2}": [(0, 0), (0, 1)], "{0,e1,e2}": [(0, 0), (1, 0), (0, 1)],
         "{0}": [(0, 0)], "{0,e1+e2}": [(0, 0), (1, 1)]}
print("(d) B = A-A: act = share of represented n with R(n) meeting B; pred = same with prod R_p; mu = nu(Omega_B) (+- tail)")
tot = np.count_nonzero(keep)
for name, A in tests.items():
    B = diffset(A)
    act = np.count_nonzero((Rg & B != 0) & keep) / tot
    prd = np.count_nonzero((Pm & B != 0) & keep) / tot
    mm, tail = mu(B)
    print(f"    A={name:10s} |A|/m^2={len(A)/m/m:.4f}  act {act:.4f}  pred {prd:.4f}  mu {mm:.4f} (+{tail:.4f})  NK: mu >= kappa {mm + 1e-12 >= len(A)/m/m - tail}")

# ---------- PARI: the box criterion ----------
if use_pari:
    import cypari2
    pari = cypari2.Pari(); pari.allocatemem(2 * 10**9)
    Xp = min(X, 10**6)
    pari(f"K = bnfinit(y^2 - ({D}), 1); bnr = bnrinit(K, {m}, 1); cyc = bnr.cyc;")
    cyc = [int(t) for t in pari("cyc")]
    print(f"PARI: h={int(pari('K.no'))}  Cl_m cyc={cyc}")
    pari("gam(p) = { my(P = idealprimedec(K,p)[1], v = bnrisprincipal(bnr, P, 0), w = bnrisprincipal(bnr, p, 0)); "
         "vector(#cyc, i, lift(Mod(w[i] - 2*v[i], cyc[i]))) }")
    # smallest prime factor sieve
    spf = np.zeros(Xp + 1, dtype=np.int32)
    for i in range(2, Xp + 1):
        if spf[i] == 0:
            spf[i::i][spf[i::i] == 0] = i
    gam = {}
    def gamma(p):
        if p not in gam: gam[p] = tuple(int(t) for t in pari(f"gam({p})"))
        return gam[p]
    add = lambda u, v: tuple((x + y) % cc for x, y, cc in zip(u, v, cyc))
    zero = tuple(0 for _ in cyc)
    # G_m = subgroup generated by all gamma_p
    G = {zero}
    for p in range(2, 3000):
        if spf[p] == p and m % p and chi(p) == 1:
            g = gamma(p)
            if g not in G:
                G = {add(x, tuple((j * t) % cc for t, cc in zip(g, cyc))) for x in G for j in range(max(cyc) if cyc else 1)}
    print(f"|G_m| = {len(G)} (generated by gamma_p, p < 3000)")
    st = collections.Counter(); typ = collections.Counter()
    for n in norms:
        n = int(n)
        if n > Xp or not keep[n]: continue
        img = {zero}; nn = n; omg = collections.Counter()
        while nn > 1:
            p = int(spf[nn]); e = 0
            while nn % p == 0: nn //= p; e += 1
            if m % p == 0 or chi(p) != 1: continue
            g = gamma(p)
            omg[g] += 1;
            ginv = tuple((-t) % cc for t, cc in zip(g, cyc))
            if ginv != g: omg[ginv] += 1
            cur = img
            for j in range(e):
                cur = {add(x, g) for x in cur}
                img = img | cur
            if len(img) == len(G): pass
        full = len(img) == len(G)
        comp = int(Rg[n]) == int(Pm[n])
        st[(full, comp)] += 1
        typical = all(omg[g] >= 2 * len(G) for g in G if g != zero)
        typ[(typical, comp)] += 1
    print(f"n <= {Xp}: (box image = G_m, complete): {dict(st)}")
    print(f"   counterexamples to 'box image full ==> complete': {st[(True, False)]}")
    print(f"   (m-typical, complete): {dict(typ)};  counterexamples to (a): {typ[(True, False)]}")
