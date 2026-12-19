# R phase 14c: independent search for small sum_j arcosh(t_j/2) over monic integer polynomials of degree g=e+l, irreducible,
# with all roots in [-2,R], exactly e roots in (-2,2) and l roots in (2,R]  (t = u+1/u, u in U^1_+ of K=Q(u), signature (e,l)).
# Robinson-type recursion on derivatives (floating point with tolerance; this is a TEST of the certified bound S_+, not a proof).
import numpy as np, math, sys, sympy
e, l, R = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3]); n = e + l; A, B = -2.0, R
SP = float(sys.argv[4]); TOL = 1e-7
f = math.factorial
best = []; cnt = 0
def q(c, k):   # monic degree-k normalised derivative from c[0..k]
    return [c[j] * f(n - j) * f(k) / (f(k - j) * f(n)) for j in range(k + 1)]
def rec(c):
    global cnt
    k = len(c)
    base = q(c + [0], k); sc = f(n - k) * f(k) / f(n)          # q_k = base + sc*c_k
    if k == 1: crit = np.array([])
    else:
        crit = np.roots(q(c, k - 1))
        if np.max(np.abs(crit.imag)) > 1e-5: return
        crit = np.sort(crit.real)
    lo, hi = -1e300, 1e300
    pts = [(B, +1)] + [(crit[i], (-1) ** (k - 1 - i)) for i in range(k - 1)] + [(A, (-1) ** k)]
    for (x, s) in pts:       # need s*q_k(x) >= 0
        v = np.polyval(base, x)
        if s > 0: lo = max(lo, -v)
        else: hi = min(hi, -v)
    a = math.ceil(lo / sc - TOL); b = math.floor(hi / sc + TOL)
    for ck in range(a, b + 1):
        if k == n:
            cnt += 1
            r = np.roots(c + [ck])
            if np.max(np.abs(r.imag)) > 1e-6: continue
            r = np.sort(r.real)
            if sum(1 for x in r if -2 < x < 2) != e or sum(1 for x in r if x > 2) != l: continue
            S = sum(math.acosh(x / 2) for x in r if x > 2)
            if S < 1.6 * SP: best.append((S, c + [ck]))
        else: rec(c + [ck])
rec([1])
best.sort(); out = []
x = sympy.symbols('x')
for S, c in best:
    if sympy.Poly(c, x).is_irreducible: out.append((S, c))
    if len(out) >= 6: break
print(f"({e},{l}) R={R}: leaves {cnt}; smallest sums (irreducible): ", [(round(S, 4), c) for S, c in out], " certified S_+ =", SP, " ratio min/S_+ = %.4f" % (out[0][0] / SP if out else float('nan')), flush=True)
# Lemma D test: the proof gives sum >= S_1(D) whenever |N(t-2)| = |P(2)| >= D
if len(sys.argv) > 5:
    for tok in sys.argv[5].split(","):
        D, S1 = tok.split(":"); D = int(D); S1 = float(S1)
        for S, c in best:
            if abs(sum(ci * 2 ** (n - i) for i, ci in enumerate(c))) >= D and sympy.Poly(c, x).is_irreducible:
                print(f"   |P(2)| >= {D}: smallest sum {S:.4f} {c}  (|P(2)| = {abs(sum(ci * 2 ** (n - i) for i, ci in enumerate(c)))}) vs certified S_1 = {S1}: ratio {S / S1:.4f}", flush=True); break
