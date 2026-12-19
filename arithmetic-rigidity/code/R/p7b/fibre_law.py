# Check of Proposition F's limit law at the finite places: distribution of d mod M over Phi_n = {d: N(d)=n}
# for n = n_M * (product of the first J split primes not dividing M), against prod_p sigma_{p,n}:
# sigma_{p,n} = average over the O_p^1-orbits in N^{-1}(n) of the invariant measure (split p: v_p(n)+1 orbits).
# The prediction is computed independently of the global structure: by brute force p-adically, as the law of
# x mod p^k for x uniform in {x in O/p^L : N(x) = n mod p^L, "orbit-weighted"}: we build orbits as classes under
# multiplication by norm-one units mod p^L and weight each orbit equally.
import sys, itertools
from collections import Counter
from fractions import Fraction
from sympy import primerange

def gmul(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
def two_sq(p):
    for x in range(1, int(p**0.5)+2):
        y2 = p-x*x
        y = int(round(y2**0.5))
        if y >= 0 and y*y == y2: return (x, y)
def fibre(nfac):
    """all Gaussian integers of norm prod p^e, nfac = dict p->e (p=2 or p=1 mod 4)."""
    els = [(1, 0)]
    for p, e in nfac.items():
        if p == 2:
            f = (1, 0)
            for _ in range(e): f = gmul(f, (1, 1))
            els = [gmul(z, f) for z in els]
        elif p % 4 == 3:
            assert e % 2 == 0
            els = [(z[0]*p**(e//2), z[1]*p**(e//2)) for z in els]
        else:
            w = two_sq(p); wb = (w[0], -w[1]); opts = []
            for a in range(e+1):
                f = (1, 0)
                for _ in range(a): f = gmul(f, w)
                for _ in range(e-a): f = gmul(f, wb)
                opts.append(f)
            els = [gmul(z, f) for z in els for f in opts]
    out = set()
    for z in els:
        for u in [(1, 0), (0, 1), (-1, 0), (0, -1)]: out.add(gmul(z, u))
    return out

def local_pred_split(p, k, n):
    """sigma_{p,n} mod p^k for split p, in the coordinates O_p = Z_p x Z_p, z -> (x+iota*y, x-iota*y), iota^2=-1:
    patterns (a, e-a), a=0..e, equally weighted; on each, (p^a u, n/(p^a u)) with u a uniform unit."""
    v = 0; m = n
    while m % p == 0: m //= p; v += 1
    L = k + v + 1; q = p**L; pk = p**k
    iota = next(t for t in range(q) if (t*t+1) % q == 0)
    inv2 = pow(2, -1, q); inviota = pow(iota, -1, q)
    law = Counter(); units = [u for u in range(q) if u % p]
    for a in range(v+1):
        for u in units:
            A = (p**a*u) % q; B = (p**(v-a)*m*pow(u, -1, q)) % q      # A*B = n mod p^L, exact valuations
            x = ((A+B)*inv2) % q; y = ((A-B)*inv2*inviota) % q
            law[(x % pk, y % pk)] += Fraction(1, (v+1)*len(units))
    return law, v+1

def local_pred(p, k, n):
    if p % 4 == 1: return local_pred_split(p, k, n)
    return local_pred_ns(p, k, n)

def local_pred_ns(p, k, n):
    """law of x mod p^k under sigma_{p,n}, by brute force at precision p^L."""
    v = 0; m = n
    while m % p == 0: m //= p; v += 1
    L = max(k, v) + 2 + (2 if p == 2 else 0); q = p**L
    sols = [(x, y) for x in range(q) for y in range(q) if (x*x+y*y-n) % q == 0]
    # the image mod p^(L-?) of the true fibre: solutions mod q that lift; lifting is automatic at this precision for
    # the classes mod p^k (checked by rerunning with L+1). Orbits under norm-one units mod q:
    units1 = [(x, y) for x in range(q) for y in range(q) if (x*x+y*y-1) % q == 0]
    seen = set(); orbits = []
    for s in sols:
        if s in seen: continue
        orb = set(((s[0]*u[0]-s[1]*u[1]) % q, (s[0]*u[1]+s[1]*u[0]) % q) for u in units1)
        seen |= orb; orbits.append(orb)
    law = Counter(); pk = p**k
    for orb in orbits:
        for s in orb: law[(s[0] % pk, s[1] % pk)] += Fraction(1, len(orb)*len(orbits))
    return law, len(orbits)

def run(M_fac, nM_fac, J):
    M = 1
    for p, k in M_fac.items(): M *= p**k
    spl = [p for p in primerange(5, 400) if p % 4 == 1 and p not in M_fac][:J]
    nfac = dict(nM_fac); 
    for p in spl: nfac[p] = 1
    n = 1
    for p, e in nfac.items(): n *= p**e
    F = fibre(nfac)
    emp = Counter(((x % M), (y % M)) for x, y in F)
    # prediction: product over p | M via CRT
    preds = [local_pred(p, k, n) for p, k in M_fac.items()]
    mods = [p**k for p, k in M_fac.items()]
    pred = Counter()
    for combo in itertools.product(*[list(l[0].items()) for l in preds]):
        w = Fraction(1); res = []
        for (c, pr) in combo: w *= pr; res.append(c)
        # CRT
        x = [0, 0]
        for i in range(2):
            for cx in range(M):
                if all(cx % mods[j] == res[j][i] for j in range(len(mods))): x[i] = cx; break
        pred[tuple(x)] += w
    tv = sum(abs(Fraction(emp.get(c, 0), len(F)) - pred.get(c, 0)) for c in set(emp) | set(pred))/2
    print(f"M={M} n_M={nM_fac} J={J} r(n)={len(F)} orbits={[l[1] for l in preds]} support emp/pred={len(emp)}/{len(pred)} total-variation={float(tv):.4f}", flush=True)

if __name__ == "__main__":
    for J in (2, 6, 10, 13):
        run({5: 1}, {}, J); run({5: 1}, {5: 1}, J); run({5: 1}, {5: 2}, J); run({5: 2}, {5: 3}, J)
        run({2: 2}, {2: 1}, J); run({2: 2}, {2: 3}, J); run({2: 3}, {}, J); run({3: 1}, {3: 2}, J)
        run({2: 1, 5: 1}, {2: 1, 5: 2}, J); run({13: 1}, {13: 1}, J); run({5: 1, 13: 1}, {5: 1}, J)
        print()
