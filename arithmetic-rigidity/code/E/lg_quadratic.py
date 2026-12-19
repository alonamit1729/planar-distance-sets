#!/usr/bin/env python3
"""Investigator E, Task 1(a): local-global description of residue classes of elements of given norm,
imaginary quadratic fields with class number > 1.

Field: norm form N(x + y w) = x^2 + b x y + c y^2  ((b,c) = (0,5): Q(sqrt-5), h = 2; (1,6): Q(sqrt-23), h = 3).
For a modulus m the class of z = x + y w is (x mod m, y mod m), index x%m*m + y%m.

For every n <= X:   R(n)    = set of classes mod m containing an element of norm n          (bitmask, exact)
                    Rloc(n) = prod_{p | m} R_p(n),  R_p(n) = {d mod p^k : n in N(d + p^k O_p)}  (brute-force lifting)
Checks:  R(n) subset Rloc(n) always;  equality for "typical" n (Theorem LG_CM (a));
         #{n <= X : R(n) meets B} / #norms  ->  mu_m(B)  (Theorem LG_CM (d));
         finite-X ratio  act(X) / #norms(kappa X)  for B = A - A, kappa = |A|/m^2  (Theorem P: limit mu/kappa >= 1).
Usage: python3 lg_quadratic.py b c m X
"""
import sys, math, itertools, random
import numpy as np

def factor(m):
    f = {}; p = 2
    while m > 1:
        while m % p == 0: f[p] = f.get(p, 0) + 1; m //= p
        p += 1
    return f

def global_masks(b, c, m, X):
    """mask[n] = bitmask of classes (x mod m, y mod m) with x^2+bxy+cy^2 = n, 1 <= n <= X."""
    mask = np.zeros(X + 1, dtype=np.uint64)
    disc = 4 * c - b * b
    ymax = int(math.isqrt(4 * X // disc)) + 1
    for y in range(-ymax, ymax + 1):
        # x^2 + b x y + c y^2 <= X
        D = b * b * y * y - 4 * (c * y * y - X)
        if D < 0: continue
        s = math.sqrt(D)
        lo = math.ceil((-b * y - s) / 2); hi = math.floor((-b * y + s) / 2)
        x = np.arange(lo - 1, hi + 2, dtype=np.int64)
        n = x * x + b * x * y + c * y * y
        ok = (n <= X) & (n >= 1)
        x = x[ok]; n = n[ok]
        xr = x % m; yr = y % m
        for r in range(m):
            sel = n[xr == r]
            if len(sel):
                bit = np.uint64(1) << np.uint64(r * m + yr)
                mask[sel] |= bit
    return mask

def local_table(b, c, p, k, L):
    """tab[n mod p^L] = bitmask over classes d = (x mod p^k, y mod p^k) (index x*p^k + y) such that
    N(z) = n mod p^L for some z = d mod p^k."""
    q = p ** L; pk = p ** k
    x = np.arange(q, dtype=np.int64)[:, None]; y = np.arange(q, dtype=np.int64)[None, :]
    n = (x * x + b * x * y + c * y * y) % q
    cls = (x % pk) * pk + (y % pk) + 0 * n
    tab = np.zeros(q, dtype=np.uint64)
    n = n.ravel(); cls = cls.ravel()
    for d in range(pk * pk):
        sel = np.unique(n[cls == d])
        tab[sel] |= np.uint64(1) << np.uint64(d)
    return tab

def popcount(a):
    a = a.copy(); cnt = np.zeros(a.shape, dtype=np.int64)
    while True:
        nz = a != 0
        if not nz.any(): break
        cnt += (a & np.uint64(1)).astype(np.int64); a >>= np.uint64(1)
    return cnt

def main():
    b, c, m, X = (int(v) for v in sys.argv[1:5])
    seed = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    random.seed(seed)
    fm = factor(m)
    Lp = {}
    for p in fm:
        L = fm[p]
        while p ** (L + 1) <= 1100: L += 1
        Lp[p] = L
    print(f"# form x^2+{b}xy+{c}y^2 (disc {b*b-4*c}), m = {m}, X = {X}, local levels p^L: " +
          ", ".join(f"{p}^{Lp[p]}" for p in fm), flush=True)
    mask = global_masks(b, c, m, X)
    isnorm = mask != 0
    # local prediction as a bitmask over classes mod m
    loc = {p: local_table(b, c, p, fm[p], Lp[p]) for p in fm}
    # expand each local class set to a mask over classes mod m
    def expand(p):
        pk = p ** fm[p]
        e = []
        for d in range(pk * pk):
            dx, dy = divmod(d, pk); bits = 0
            for xx in range(dx, m, pk):
                for yy in range(dy, m, pk):
                    bits |= 1 << (xx * m + yy)
            e.append(bits)
        t = loc[p]; out = np.zeros(len(t), dtype=np.uint64)
        for i, v in enumerate(t):
            v = int(v); bits = 0; d = 0
            while v:
                if v & 1: bits |= e[d]
                v >>= 1; d += 1
            out[i] = bits
        return out
    locm = {p: expand(p) for p in fm}
    n = np.arange(X + 1, dtype=np.int64)
    pred = np.full(X + 1, np.uint64(2 ** 64 - 1) if m * m == 64 else np.uint64((1 << (m * m)) - 1), dtype=np.uint64)
    deep = np.zeros(X + 1, dtype=bool)
    for p in fm:
        q = p ** Lp[p]
        pred &= locm[p][n % q]
        deep |= (n % (p ** (Lp[p] - 2 - (2 if p == 2 else 0)))) == 0   # valuation too high for the level-L table
    deep[0] = True
    pred[deep] = mask[deep]          # deep n: no prediction, counted as if complete
    good = isnorm & ~deep
    viol = int(np.count_nonzero(good & ((mask & ~pred) != 0)))
    print(f"# norms <= X: {int(isnorm.sum())}; deep (excluded): {int((isnorm & deep).sum())}; "
          f"violations of R(n) subset Rloc(n): {viol}", flush=True)
    # local measure nu on residues mod prod p^L (uniform on locally represented classes)
    M = 1
    for p in fm: M *= p ** Lp[p]
    r = np.arange(M, dtype=np.int64)
    predM = np.full(M, np.uint64((1 << (m * m)) - 1) if m * m < 64 else np.uint64(2 ** 64 - 1), dtype=np.uint64)
    for p in fm: predM &= locm[p][r % (p ** Lp[p])]
    locnorm = np.ones(M, dtype=bool)
    for p in fm: locnorm &= (loc[p][r % (p ** Lp[p])] != 0)
    def mu(Bbits):
        Bb = np.uint64(Bbits)
        return np.count_nonzero(locnorm & ((predM & Bb) != 0)) / np.count_nonzero(locnorm)
    cum = np.cumsum(isnorm.astype(np.int64))
    Xs = [x for x in (10 ** 4, 10 ** 5, 10 ** 6, 10 ** 7, 10 ** 8, 3 * 10 ** 8) if x <= X]
    if X not in Xs: Xs.append(X)
    print("# LG(a): share of (non-deep) norms n <= x with R(n) = Rloc(n); and mean |R(n)|/|Rloc(n)|")
    eq = good & (mask == pred)
    pc_m = popcount(mask[good]); pc_p = popcount(pred[good])
    ratio = np.zeros(X + 1); ratio[good] = pc_m / np.maximum(pc_p, 1)
    cg = np.cumsum(good.astype(np.int64)); ce = np.cumsum(eq.astype(np.int64)); cr = np.cumsum(ratio)
    for x in Xs:
        print(f"  x = {x:>10}: norms {cum[x]:>9}  complete {ce[x]/cg[x]:.4f}  mean coverage {cr[x]/cg[x]:.4f}", flush=True)
    # test sets
    def cl(xx, yy): return (xx % m) * m + (yy % m)
    def bits_of(S):
        v = 0
        for (xx, yy) in S: v |= 1 << cl(xx, yy)
        return v
    def diffset(A): return {((a[0] - a2[0]) % m, (a[1] - a2[1]) % m) for a in A for a2 in A}
    allc = [(xx, yy) for xx in range(m) for yy in range(m)]
    tests = []
    tests.append(("one class", [(0, 0)]))
    tests.append(("{0,1}", [(0, 0), (1, 0)]))
    tests.append(("{0,w}", [(0, 0), (0, 1)]))
    tests.append(("{0,1,w}", [(0, 0), (1, 0), (0, 1)]))
    # ideals containing m: sublattices x = t y (mod p) for prime p | m, t a root of t^2 - b t + c  (z = x + y w in P iff x + y w_p = 0)
    for p in fm:
        for t in range(p):
            if (t * t - b * t + c) % p == 0:   # w = t mod P  ->  P = {x + y t = 0 mod p}
                A = [(xx, yy) for (xx, yy) in allc if (xx + yy * t) % p == 0]
                tests.append((f"prime ideal (p={p}, w={t})", A))
    for trial in range(3):
        k = random.choice([2, 3, 4, 6])
        tests.append((f"random {k} classes", random.sample(allc, min(k, len(allc)))))
    tests.append(("all classes", allc))
    print("# sets A, B = A - A: kappa = |A|/m^2; mu = mu_m(B); act = #{n<=x: R(n) meets B}/#norms; pred = same with Rloc;")
    print("#   fin = act(x)/#norms(kappa x)  (finite-size ratio D(S)/D(disc of the same size); limit mu/kappa >= 1)")
    for name, A in tests:
        A = list(dict.fromkeys(A))
        Bb = bits_of(diffset(A)); kappa = len(A) / m ** 2; muB = mu(Bb)
        hit = np.cumsum((isnorm & ((mask & np.uint64(Bb)) != 0)).astype(np.int64))
        hp = np.cumsum((isnorm & ((pred & np.uint64(Bb)) != 0)).astype(np.int64))
        line = f"  {name:<28} |A|={len(A):>3} kappa={kappa:.4f} mu={muB:.4f} mu/kappa={muB/kappa:6.3f} |"
        for x in Xs[-3:]:
            ref = cum[int(kappa * x)]
            line += f" x={x:.0e}: act={hit[x]/cum[x]:.4f} pred={hp[x]/cum[x]:.4f} fin={hit[x]/max(ref,1):.3f} |"
        print(line, flush=True)

if __name__ == "__main__":
    main()
