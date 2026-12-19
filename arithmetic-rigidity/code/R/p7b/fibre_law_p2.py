# Proposition F at p = 2 and p = 3 (one O_p^1-orbit): law of d mod p^k on Phi_n versus the uniform law on
# {x mod p^L : N(x) = n mod p^L} reduced mod p^k (L = k+v+3 and L+1 must agree: stability check).
from collections import Counter
from fractions import Fraction
from fibre_law import fibre
from sympy import primerange
def pred(p, k, n, L):
    q = p**L; pk = p**k
    c = Counter((x % pk, y % pk) for x in range(q) for y in range(q) if (x*x+y*y-n) % q == 0)
    tot = sum(c.values()); return {a: Fraction(b, tot) for a, b in c.items()}
for p, k, e in [(2, 2, 0), (2, 2, 1), (2, 2, 2), (2, 3, 0), (2, 3, 1), (2, 3, 2), (2, 3, 3), (2, 3, 5), (2, 4, 1), (2, 4, 4), (3, 1, 0), (3, 2, 0), (3, 2, 2), (3, 2, 4)]:
    for J in (3, 11):
        spl = [q for q in primerange(5, 400) if q % 4 == 1][:J]
        nfac = {p: e} if e else {}
        for q in spl: nfac[q] = 1
        n = 1
        for a, b in nfac.items(): n *= a**b
        F = fibre(nfac); pk = p**k
        emp = Counter((x % pk, y % pk) for x, y in F)
        L = k+e+3
        P1, P2 = pred(p, k, n, L), pred(p, k, n, L+1)
        tv = sum(abs(Fraction(emp.get(c, 0), len(F))-P1.get(c, 0)) for c in set(emp) | set(P1))/2
        print(f"p={p} k={k} v_p(n)={e} J={J} r(n)={len(F)} classes emp/pred={len(emp)}/{len(P1)} stable={P1==P2} TV={float(tv):.4f}")
