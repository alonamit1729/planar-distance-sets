# R phase 14c: final bounds from rigorously certified S values (recert_1e-6.log), interval arithmetic for the constants.
import json, math
from mpmath import iv, mp
iv.prec = 100
S = {}
for line in open("recert_1e-6.log"):
    k, js = line.split(" ", 1); r = json.loads(js); assert r["ok"]; S[k] = r["S"]
pi = iv.pi
def F(v): return float(iv.mpf(v).a)
def B3(e, l, s):   # (1/2pi)(48/pi^2)^e (3/pi)^l * 2 (S/2)^l / l!
    return float(1) * F(1 / (2 * pi) * (48 / pi ** 2) ** e * (3 / pi) ** l * 2 * (iv.mpf(s) / 2) ** l / math.factorial(l)) * (1 - 1e-15)
def gam(s): return pi ** (-s / 2) * iv.gamma(s / 2)
def tail(g, d, sig):   # mp at 30 digits (zeta, Gamma are not available in iv), value lowered by a relative 1e-12
    import mpmath; mpmath.mp.dps = 30; s = mpmath.mpf(sig)
    v = mpmath.mpf(d) ** (1 - s / 2) / (s * (s - 1) * (mpmath.pi ** (-s / 2) * mpmath.gamma(s / 2)) ** g * mpmath.zeta(s) ** g)
    return float(v) * (1 - 1e-12)
def tp(N): return float((iv.sqrt(N) / (2 * (1 - iv.mpf(1) / N))).a) * (1 - 1e-15)
T = 0.9467
print("t'(3,5,7,9) =", [float(tp(N)) for N in (3, 5, 7, 9)])
psi4 = max(tail(4, 3e6, s) for s in ("1.4", "1.5", "1.65", "1.8")); psi5 = max(tail(5, 8e6, s) for s in ("1.6", "1.7", "1.8")); psi6 = max(tail(6, 1.5e7, s) for s in ("1.8", "1.845", "1.85", "1.9"))
L4, L5, L6 = [float((iv.mpf(1) / 2 * (6 / pi) ** g).b) * (1 + 1e-15) for g in (4, 5, 6)]
print("tail bounds: quartic d>=3e6:", float(psi4), " quintic d>=8e6:", float(psi5), " sextic d>=1.5e7:", float(psi6), "| Lemma 9.5:", float(L4), float(L5), float(L6))
rows = []
for l in range(1, 9): rows.append(((2, l), B3(2, l, S[f"2_{l}_D1b"]), "13b.2 only"))
for l in range(7, 14): rows.append(((1, l), B3(1, l, S[f"1_{l}_D1b"]), "13b.2 only"))
rows.append(((1, 6), tp(3) * B3(1, 6, S["1_6_D3"]), "13b.2 + Lemma C"))
rows.append(((1, 4), tp(3) * B3(1, 4, S["1_4_D3"]) * psi5 / L5, "13b.2 + C + quintic Psi"))
rows.append(((1, 3), tp(3) * B3(1, 3, S["1_3_D3"]) * psi4 / L4, "13b.2 + C + quartic Psi"))
b = B3(1, 5, S["1_5_D3"]); S2 = S["1_5_D3"]
def gain(S1, S2, l): r = S1 / S2; assert 1 <= r <= 2; return 0.5 * (r ** l + (2 - r) ** l)
g3 = gain(S["1_5_D3m"], S2, 5); g5 = gain(S["1_5_D5m"], S2, 5)
c = {"r=1,Np=3 (C+D+sextic Psi)": tp(3) * b * g3 * psi6 / L6, "r=1,Np=3 without sextic list": tp(3) * b * g3, "r=1,Np=5 (C+D)": tp(5) * b * g5, "r=1,Np=5 (+Psi)": tp(5) * b * g5 * psi6 / L6,
     "r=1,Np>=7 odd (C only)": tp(7) * b, "r=1,Np>=7 odd (+Psi)": tp(7) * b * psi6 / L6, "r>=2": tp(3) ** 2 * b, "Np even": 2 * b}
print("(1,5): B3 = %.5f gains %.4f %.4f" % (b, g3, g5))
for k, v in c.items(): print("   (1,5) %-32s m^2 >= %.4f  margin %+.2f%%" % (k, v, 100 * (float(v) / T - 1)))
print("(1,4) weak-threshold / sub-case values: C only %.4f; " % (tp(3) * B3(1, 4, S["1_4_D3"])), "gains", [round(gain(S[f"1_4_D{D}m"], S["1_4_D3"], 4), 4) for D in (3, 5, 7)])
for (sig, v, how) in rows: print("(%d,%2d)  m^2 >= %.4f  margin over 0.9467: %+.2f%%   %s" % (sig[0], sig[1], v, 100 * (float(v) / T - 1), how))
# Theorem 13b.1 constants
mp.dps = 20
from mpmath import findroot, cosh, tanh, asinh, mpf
c0 = findroot(lambda c: c * tanh(c / 2) - 1, 1.5); val = 72 / mp.pi ** 4 * c0 / (2 * cosh(c0 / 2)) ** 2
print("13b.1: max_c (72/pi^4) c/(2cosh(c/2))^2 =", val, "at c =", c0, "; asinh(.5)/.5 =", asinh(0.5) / 0.5, "; min_l (0.4595 l)^l/l! =", min((3 / mp.pi * asinh(mpf(1)/2)) ** l * l ** l / mp.factorial(l) for l in range(1, 30)), "; 24/pi^2 =", 24 / mp.pi ** 2, "; prefactor", 2 / (2 * mp.pi) * min((3 / mp.pi * asinh(mpf(1)/2)) ** l * l ** l / mp.factorial(l) for l in range(1, 30)))
