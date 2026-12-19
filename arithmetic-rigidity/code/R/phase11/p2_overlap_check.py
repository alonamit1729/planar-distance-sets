#!/usr/bin/env python3
"""P2 audit, Section 22.2 (eq:rotation-model-4) and Section 20.3 of 89-proof.tex.

(a) For grids V in Z[i], Z[omega], Z[sqrt(-2)] and rotations u = w/conj(w) in K,
    compute max_t |V cap (uV+t)| exactly and compare with m*exp(-c*min(log N,h(u))/d).
    We report  s(u) = log(m/overlap) / min(log N, h(u));  the claim needs
    s(u) >= c/d - C*b/min(...)  for absolute c, C.  Small s with large h would be a warning.
(b) GAPs V = { sum a_i u^i } with geometric side lengths (attempted counterexample):
    overlap with uV.
(c) Section 20.3: count |t|<=B with an integer root of monic irreducible F(t,Y), vs sqrt(B).
"""
import itertools, math
from fractions import Fraction
from collections import Counter

def field(Dq):
    """imaginary quadratic field as pairs (a,b) = a + b*theta, theta^2 = tr*theta - nm"""
    if Dq == -1:  tr, nm = 0, 1      # i
    elif Dq == -3: tr, nm = -1, 1    # omega
    elif Dq == -2: tr, nm = 0, 2     # sqrt(-2)
    def mul(p, q):
        a, b = p; c, d = q
        # (a+b th)(c+d th) = ac + (ad+bc) th + bd th^2 = ac - bd nm + (ad+bc+bd tr) th
        return (a*c - b*d*nm, a*d + b*c + b*d*tr)
    def conj(p):
        a, b = p   # conj(th) = tr - th
        return (a + b*tr, -b)
    def norm(p):
        return mul(p, conj(p))[0]
    return mul, conj, norm

def overlap(Dq, w, N):
    mul, conj, norm = field(Dq)
    nw = norm(w)
    V = [(Fraction(a), Fraction(b)) for a in range(N) for b in range(N)]
    # u = w/conj(w) = w^2/norm(w)
    w2 = mul(w, w)
    u = (Fraction(w2[0], nw), Fraction(w2[1], nw))
    uV = [mul(u, v) for v in V]
    cnt = Counter()
    Vs = set(V)
    for p in uV:
        for q in V:
            cnt[(q[0]-p[0], q[1]-p[1])] += 1
    best = max(cnt.values())
    # height: log N(den) + sum log^+|sigma u| ; |u|=1 so archimedean part 0.
    # den ideal norm: smallest positive integer q with q*u integral has q | nw; N_K(den) computed
    # as index [Z[theta] + u Z[theta] : Z[theta]] = lcm-denominator lattice index
    g = math.gcd(math.gcd(w2[0], w2[1]), nw)
    den = nw // g      # u = (w2/g)/den with primitive numerator => N_K den_K(u) = den for split primes
    return best, len(V), math.log(den) if den > 1 else 0.0

print("(a) grids: field, w, N, m, max overlap, h(u)~log den, s = log(m/ov)/min(logN,h)")
for Dq in (-1, -3, -2):
    for w in [(1, 0), (2, 1), (3, 2), (4, 1), (5, 2), (7, 3), (11, 4)]:
        for N in (8, 14):
            ov, m, h = overlap(Dq, w, N)
            mn = min(math.log(N), h)
            s = (math.log(m/ov)/mn) if mn > 0 else float('nan')
            print(f"   Q(sqrt({Dq})) w={w} N={N} m={m} ov={ov} h={h:.2f} s={s:.2f}")

print("(b) GAP V={sum a_i u^i}, u=(3+4i)/5, sides Q^i: overlap ratio vs 1/Q^(j-1)")
def gap_overlap(j, Q):
    u = complex(3, 4)/5
    # exact arithmetic in Q(i): represent as Fractions pair
    def mulc(p, q): return (p[0]*q[0]-p[1]*q[1], p[0]*q[1]+p[1]*q[0])
    uu = (Fraction(3, 5), Fraction(4, 5))
    pw = [(Fraction(1), Fraction(0))]
    for _ in range(j): pw.append(mulc(pw[-1], uu))
    V = set()
    for a in itertools.product(*[range(Q**i if i else 2) for i in range(j)]):
        V.add((sum(a[i]*pw[i][0] for i in range(j)), sum(a[i]*pw[i][1] for i in range(j))))
    uV = set(mulc(uu, v) for v in V)
    return len(V), len(V & uV)
for j, Q in ((2, 6), (2, 20), (2, 60)):
    m, ov = gap_overlap(j, Q)
    print(f"   j={j} Q={Q}: |V|={m} |V cap uV|={ov}  (degree 2, so a rank-2 GAP is not proper in general)")

print("(c) integral roots: F, B, #t, #t/sqrt(B)")
def count(Ffun, B, yr):
    c = 0
    for t in range(-B, B+1):
        if any(Ffun(t, y) == 0 for y in range(-yr(B), yr(B)+1)): c += 1
    return c
tests = [("Y^2-T", lambda t, y: y*y - t, lambda B: int(B**0.5)+2),
         ("Y^2-T^3-1", lambda t, y: y*y - t**3 - 1, lambda B: int((B**3+1)**0.5)+2),
         ("Y^3-T", lambda t, y: y**3 - t, lambda B: int(round(B**(1/3)))+2),
         ("Y^2-2T^2-1 (Pell)", lambda t, y: y*y - 2*t*t - 1, lambda B: int(1.5*B)+2)]
for name, Ffun, yr in tests:
    for B in (100, 400, 1600):
        if name.startswith("Y^2-T^3") and B > 400: continue
        c = count(Ffun, B, yr)
        print(f"   {name:18s} B={B:5d} count={c:4d} count/sqrt(B)={c/B**0.5:.2f}")
