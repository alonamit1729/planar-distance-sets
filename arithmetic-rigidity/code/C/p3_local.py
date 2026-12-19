#!/usr/bin/env python3
"""Phase 3, Task 1(a): the 'local' (congruence) version of MS(K,1).
S = {z in lattice disc : z mod m in C}, C a subset of (Z/m)^2.  Then |S| ~ kappa |M|, kappa = |C|/m^2, and
N(S-S) is contained in the set of norms represented by the classes of C-C, so D(S) <~ f(C) D(M) with
f(C) = (norms <= X0 represented by some z = c-c' mod m) / (norms <= X0).   MS(K,1) for such S says f >= kappa.
We minimise rho(C) = f(C)/kappa(C): exhaustively for small m, by multi-start local search otherwise.
A value rho < 1 (beyond the finite-X0 bias, which only makes rho larger) would be a counterexample.
Run: python3 p3_local.py > p3_local.log   (about 6 minutes)
"""
import itertools, math, random, sys
random.seed(20261219)

def setup(lat, m, X0):
    form = (lambda a, b: a*a+b*b) if lat == 'Zi' else (lambda a, b: a*a+a*b+b*b)
    B = int(math.isqrt(X0))*2 + 2
    norms = sorted({form(a, b) for a in range(-B, B+1) for b in range(-B, B+1) if 0 < form(a, b) <= X0})
    idx = {n: i for i, n in enumerate(norms)}
    bits = [0]*(m*m)
    for a in range(-B, B+1):
        for b in range(-B, B+1):
            n = form(a, b)
            if 0 < n <= X0:
                bits[(a % m)*m + (b % m)] |= 1 << idx[n]
    return bits, len(norms)

def rho(C, m, bits, tot):
    acc = 0
    Cl = list(C)
    for i in Cl:
        ai, bi = divmod(i, m)
        for j in Cl:
            aj, bj = divmod(j, m)
            acc |= bits[((ai-aj) % m)*m + ((bi-bj) % m)]
    f = bin(acc).count('1')/tot
    return f/(len(Cl)/(m*m)), f

def describe(C, m):
    return sorted(divmod(i, m) for i in C)

def exhaustive(lat, m, X0):
    bits, tot = setup(lat, m, X0)
    best = []
    cls = list(range(1, m*m))
    for mask in range(1, 1 << (m*m-1)):   # subsets containing class 0, at least 2 elements
        C = [0] + [cls[i] for i in range(m*m-1) if mask >> i & 1]
        r, f = rho(C, m, bits, tot)
        best.append((r, len(C), C))
    best.sort()
    return best, tot

def local_search(lat, m, X0, starts=24, steps=1500):
    bits, tot = setup(lat, m, X0)
    M = m*m
    found = {}
    for s in range(starts):
        k = random.choice([2, 3, m, m+1, 2*m, M//4, M//3])
        C = set([0] + random.sample(range(1, M), max(1, min(M-1, k)-1)))
        r, f = rho(C, m, bits, tot)
        T = 0.05
        for it in range(steps):
            c2 = set(C)
            mv = random.random()
            if mv < 0.4 and len(c2) < M//2:
                c2.add(random.randrange(M))
            elif mv < 0.8 and len(c2) > 2:
                c2.discard(random.choice([x for x in c2 if x != 0]))
            else:
                if len(c2) > 2:
                    c2.discard(random.choice([x for x in c2 if x != 0])); c2.add(random.randrange(M))
            if len(c2) < 2: continue
            r2, f2 = rho(c2, m, bits, tot)
            if r2 <= r or random.random() < math.exp(-(r2-r)/T):
                C, r, f = c2, r2, f2
            T = max(0.002, T*0.999)
        found[frozenset(C)] = (r, f)
    out = sorted((v[0], len(k), v[1], k) for k, v in found.items())
    return out, tot

def ideal_like(C, m, lat):
    """is C (containing 0) closed under addition and under multiplication by the generator i resp. w ?"""
    S = set(C)
    for i in S:
        a, b = divmod(i, m)
        for j in S:
            c, d = divmod(j, m)
            if ((a+c) % m)*m + (b+d) % m not in S: return False
        # multiply by i: (a+bi) i = -b + a i ; by w = e^{i pi/3} (w^2 = w - 1, N(a+bw) = a^2+ab+b^2): (a+bw) w = -b + (a+b) w
        if lat == 'Zi': t = ((-b) % m)*m + (a % m)
        else: t = ((-b) % m)*m + ((a+b) % m)
        if t not in S: return False
    return True

X0 = 30000
for lat in ['Zi', 'Zw']:
    print(f"\n##### lattice {lat}: exhaustive search over subsets C of (Z/m)^2 containing 0, X0 = {X0}")
    for m in [2, 3, 4]:
        best, tot = exhaustive(lat, m, X0)
        print(f" m = {m}: {len(best)} subsets, {tot} norms <= X0. Ten smallest rho = f/kappa:")
        for r, k, C in best[:10]:
            print(f"   rho = {r:.4f}  |C| = {k:2d}  ideal(coset)? {ideal_like(C, m, lat)}  C = {describe(C, m)}")
        nonideal = [t for t in best if not ideal_like(t[2], m, lat)]
        print(f"   smallest rho over subsets that are NOT ideals: {nonideal[0][0]:.4f}  C = {describe(nonideal[0][2], m)}")
        sys.stdout.flush()
    print(f"##### lattice {lat}: simulated annealing over C with |C| <= m^2/2 (24 starts, X0 = 8000)")
    for m in ([5, 6, 7, 10, 13] if lat == 'Zi' else [5, 6, 7]):
        out, tot = local_search(lat, m, 8000)
        print(f" m = {m}: best local minima found:")
        seen = 0
        for r, k, f, C in out[:6]:
            print(f"   rho = {r:.4f}  |C| = {k:3d}  f = {f:.4f}  ideal? {ideal_like(C, m, lat)}  C = {describe(C, m) if k <= 14 else '(%d classes)' % k}")
        nonideal = [t for t in out if not ideal_like(t[3], m, lat)]
        if nonideal:
            r, k, f, C = nonideal[0]
            print(f"   best NON-ideal: rho = {r:.4f} |C| = {k} C = {describe(C, m) if k <= 20 else '(%d classes)' % k}")
        sys.stdout.flush()
