# Theorem 16.2: exact B(e,s) = (1/pi)(24/pi^2)^e (1296 r^2/pi^4)^s, r = asinh(2^(-1-e/(2s))), and the closed form.
from mpmath import mp, mpf, pi, asinh, sqrt
mp.dps = 30
def B(e, s):
    r = asinh(mpf(2)**(-1 - mpf(e)/(2*s))); return (24/pi**2)**e*(1296*r*r/pi**4)**s/pi
def closed(e, s): return mpf('1.2159')**e*mpf('3.0808')**s/pi
print("24/pi^2 =", 24/pi**2, " 1296/pi^4 =", 1296/pi**4, " asinh(.5)/.5 =", asinh(mpf(1)/2)*2, " its square =", (asinh(mpf(1)/2)*2)**2)
print("per-e constant 12/pi^2 =", 12/pi**2, "  per-s constant 324*0.9624^2/pi^4 =", 324*mpf('0.9624')**2/pi**4)
for (e, s) in [(1,1),(2,1),(3,1),(1,2),(2,2),(3,2),(1,3)]: print((e, s), "B =", mp.nstr(B(e, s), 8), " closed =", mp.nstr(closed(e, s), 8))
allv = [(B(e, s), e, s) for e in range(1, 300) for s in range(1, 150)]
print("min over e<300, s<150:", min(allv)[1:], mp.nstr(min(allv)[0], 10))
print("B >= closed everywhere on the grid:", all(B(e, s) >= closed(e, s) for e in range(1, 300) for s in range(1, 150)))
tp = mpf(3).sqrt()/(2*(1 - mpf(1)/3)); print("t' min (Np=3) =", tp)
print("with Lemma C (t' for odd e):", mp.nstr(min((B(e, s)*(tp if e % 2 else 1), e, s) for e in range(1, 300) for s in range(1, 150))[0], 8))
print("s>=2 minimum:", mp.nstr(min(B(e, s) for e in range(1, 300) for s in range(2, 150)), 8), " (1,0,2) with t':", mp.nstr(B(1, 2)*tp, 6))
print("monotone in e and in s on the grid:", all(B(e+1, s) > B(e, s) and B(e, s+1) > B(e, s) for e in range(1, 299) for s in range(1, 149)))
