# R phase 14c: rigorous re-certification of the auxiliary-function certificates of N phase 13b.
# Interval arithmetic (mpmath.iv, 80 bits) + adaptive bisection.  For a certificate (P_k, c_k, m, M):
#   proves  arcosh(x/2) - f(x) >= m - DELTA  for all x > 2   (f = sum c_k log|P_k|),
#           f(y) <= M + DELTA                 for all y in [-2,2],
# and checks exactly (sympy, Sturm) that every P_k is admissible.
import json, sys, math, sympy
from mpmath import iv, mpf
iv.prec = 80
X = sympy.symbols('x')

def admissible_exact(coef, e, l):
    p = sympy.Poly(coef, X)
    d = p.degree(); g = e + l
    if coef in ([1, 0, -4],): return True, "x^2-4 (reducible, t!=+-2)"
    if not p.is_irreducible: return False, "reducible"
    ins = sympy.polys.polytools.count_roots(p, -2, 2)       # closed interval; +-2 are not roots of irreducible P except x-+2
    tot = sympy.polys.polytools.count_roots(p)
    if coef in ([1, -2], [1, 2]): return True, "x-+2"
    outs = tot - ins
    for k in range(1, math.gcd(e, l) + 1):
        if e % k or l % k: continue
        if d == g // k and ins == e // k and outs == l // k and tot == d: return False, "can be minpoly of t"
    return True, ""

class F:
    def __init__(self, P, cs):
        self.P = [[iv.mpf(int(a)) for a in p] for p in P]
        self.dP = [[iv.mpf(int(a) * (len(p) - 1 - i)) for i, a in enumerate(p[:-1])] for p in P]
        self.cs = [iv.mpf(str(c)) if False else iv.mpf(c) for c in cs]   # floats are exact dyadics; they ARE the certificate
        self.evals = 0
    @staticmethod
    def horner(p, x):
        r = iv.mpf(0)
        for a in p: r = r * x + a
        return r
    def fub(self, a, b):
        """rigorous upper bound of f on [a,b] (mean value form)"""
        self.evals += 1
        I = iv.mpf([a, b]); mid = iv.mpf((a + b) / 2); dx = I - mid
        tot = iv.mpf(0)
        for p, dp, c in zip(self.P, self.dP, self.cs):
            v = self.horner(p, mid) + self.horner(dp, I) * dx
            v2 = self.horner(p, I)
            ub = min(max(abs(v.a), abs(v.b)), max(abs(v2.a), abs(v2.b)))
            if ub == 0: return mpf('-inf')
            tot += c * iv.log(iv.mpf(ub))
        return tot.b

def arcosh_low(a):
    A = iv.mpf(a) / 2
    return iv.log(A + iv.sqrt(A * A - 1)).a

def prove_lorentz(f, mt, X0=400.0, sign=1):
    """prove arcosh(|x|/2) - f(x) >= mt on 2 < |x| <= X0 (x>0 if sign=1, x<0 if sign=-1); returns (ok, ncells, worst slack)"""
    stack = [(2.0, 2.0 + 2.0 ** k) for k in range(-1, -40, -1)]
    stack = []; a = 2.0
    edges = [2.0, 2.0 + 2 ** -30] + [2 + 2.0 ** k for k in range(-29, 9)]
    edges = [x for x in edges if x < X0] + [X0]
    stack = list(zip(edges[:-1], edges[1:]))
    n = 0; worst = mpf('inf')
    while stack:
        a, b = stack.pop()
        low = arcosh_low(a) - (f.fub(a, b) if sign == 1 else f.fub(-b, -a))
        if low >= mt:
            n += 1; worst = min(worst, low - mt)
        else:
            if b - a < 1e-13: return False, n, (a, b, low)
            mid = (a + b) / 2; stack.append((a, mid)); stack.append((mid, b))
    return True, n, worst

def tail(P, cs, X0=400.0):
    degsum = sum(iv.mpf(c) * (len(p) - 1) for p, c in zip(P, cs))
    assert degsum.b < 1
    rootb = max(1 + max(abs(a) for a in p[1:]) for p in P)
    x = iv.mpf(X0)
    t = (1 - degsum) * iv.log(x) + iv.log(1 - 2 / x ** 2) - degsum * iv.log(1 + iv.mpf(rootb) / x)
    return t.a

def prove_eucl(f, Mt, y0=-2.0, y1=2.0):
    stack = [(y0 + (y1 - y0) * k / 64, y0 + (y1 - y0) * (k + 1) / 64) for k in range(64)]
    n = 0
    while stack:
        a, b = stack.pop()
        if f.fub(a, b) <= Mt: n += 1
        else:
            if b - a < 1e-13: return False, n
            mid = (a + b) / 2; stack.append((a, mid)); stack.append((mid, b))
    return True, n

def recert(fn, e, l, plus, D, special, DELTA):
    certs = json.load(open(fn))
    assert len(certs) == 1
    c = certs[0]; P = c["P"]; cs = c["c"]
    assert c["cell"] == [[-2.0, 2.0]] * e and all(x >= 0 for x in cs)
    sp = {"b": [1, 0, -4], "m": [1, -2], "p": [1, 2]}[special]
    assert P[-1] == sp
    bad = []
    for p in P[:-1] + ([P[-1]] if special == "b" else []):
        ok, why = admissible_exact(p, e, l)
        if not ok: bad.append((p, why))
    # P[-1] for variants m, p: t-2 or t+2, nonzero since u != +-1
    f = F(P, cs)
    mt = c["m"] - DELTA
    ok1, n1, w = prove_lorentz(f, mt)
    ok1b = True
    if not plus:
        ok1b, n1b, w2 = prove_lorentz(f, mt, sign=-1)
    tl = tail(P, cs); ok2 = tl >= mt
    Ms = [M + DELTA for M in c["M"]]
    ok3, n3 = prove_eucl(f, Ms[0])
    bonus = iv.mpf(cs[-1]) * iv.log(iv.mpf(D))
    S = (l * iv.mpf(mt) - sum(iv.mpf(M) for M in Ms) + bonus).a if D > 1 else (l * iv.mpf(mt) - sum(iv.mpf(M) for M in Ms)).a
    return dict(ok=bool(ok1 and ok1b and ok2 and ok3 and not bad), lor=ok1, tail=bool(ok2), eucl=ok3, bad=bad, S=float(S), S_claimed=c["S"],
                cells=(n1, n3), evals=f.evals, npoly=len(P), m=c["m"], M=c["M"])

if __name__ == "__main__":
    N = "/home/user/planar-distance-sets/arithmetic-rigidity/code/N/phase13b/"
    DELTA = float(sys.argv[1]) if len(sys.argv) > 1 else 1e-4
    jobs = []
    for l in range(1, 9): jobs.append((2, l, "D1b", 1, "b"))
    for l in range(3, 7): jobs.append((1, l, "D3", 3, "b"))
    for l in [1, 2] + list(range(7, 14)): jobs.append((1, l, "D1b", 1, "b"))
    for (l, D) in [(4, 3), (4, 5), (4, 7), (5, 3), (5, 5)]: jobs.append((1, l, f"D{D}m", D, "m"))
    sel = sys.argv[2].split(",") if len(sys.argv) > 2 else None
    for (e, l, tag, D, sp) in jobs:
        key = f"{e}_{l}_{tag}"
        if sel and key not in sel: continue
        r = recert(N + f"cert_{e}_{l}_plus_N1_{tag}.json", e, l, True, D, sp, DELTA)
        print(key, json.dumps(r), flush=True)
