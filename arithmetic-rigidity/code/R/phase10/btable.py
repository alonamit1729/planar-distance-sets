#!/usr/bin/env python3
# R, phase 10: independent recomputation of B(e,l,s) of Theorem N9.2 (mpmath, sup over c by golden-section + grid)
from mpmath import mp, mpf, pi, asinh, cosh, log, exp, loggamma, sqrt, findroot, tanh
mp.dps = 30
def logreg(e, l, s, c):
    x = exp((-e*log(2) - 2*s*log(2*cosh(c)))/l)/2
    return l*log(l*asinh(x)) - loggamma(l+1) + (s*log(c) if s else 0)
def logB(e, l, s):
    if s == 0: best = logreg(e, l, 0, mpf(0))
    else: best = max(logreg(e, l, s, mpf(k)/200) for k in range(1, 800))
    return -log(2*pi) + e*log(48/pi**2) + l*log(3/pi) + s*log(72/pi**4) + best
T = log(mpf('0.973')**2); T2 = log((mpf('0.7045')/mpf('0.9'))**2)
print("constants: asinh(1/2)/(1/2) =", asinh(mpf(1)/2)*2, " 3/pi*asinh(1/2) =", 3/pi*asinh(mpf(1)/2), " 24/pi^2 =", 24/pi**2, " 72/pi^4 =", 72/pi**4)
c0 = findroot(lambda c: 2*c*tanh(c) - 1, 0.77); print("max of c/(2cosh c)^2 at c =", c0, " value*72/pi^4 =", 72/pi**4*c0/(2*cosh(c0))**2)
br = [(mpf(3)/pi*asinh(mpf(1)/2))**l*mpf(l)**l/mp.factorial(l) for l in range(1, 8)]; print("bracket l=1..7:", [float(b) for b in br])
C0 = min(br)/(2*pi); print("C0 = min bracket/(2pi) =", C0, "; C0*(24/pi^2)^3 =", C0*(24/pi**2)**3, " sqrt =", sqrt(C0*(24/pi**2)**3))
print("closed-form growth factor per step of s at e=3s+3: (24/pi^2)^3 * 0.0827.. =", (24/pi**2)**3*72/pi**4*c0/(2*cosh(c0))**2)
# exact B on the boundary e = 3s+3 and min over l
print("boundary e=3s+3: min over 1<=l<=600 of B, and sqrt")
for s in range(0, 9):
    e = 3*s+3; v = min((logB(e, l, s), l) for l in range(1, 601)); print(f"  s={s} e={e}: min B = {float(exp(v[0])):.4f} at l={v[1]}  m_K >= {float(sqrt(exp(v[0]))):.4f}")
# one step inside the uncovered range: e = 3s+2
print("e=3s+2: l with B<0.9467 (l<=600)")
for s in range(0, 5):
    e = 3*s+2; bad = [l for l in range(1, 601) if logB(e, l, s) < T]; print(f"  s={s} e={e}: l in {bad[0]}..{bad[-1]} ({len(bad)} values, contiguous {bad==list(range(bad[0],bad[-1]+1))})")
for e in (1, 2):
    bad = [l for l in range(1, 2001) if logB(e, l, 0) < T]; bad2 = [l for l in range(1, 2001) if logB(e, l, 0) < T2]
    print(f"s=0 e={e}: B<0.9467 for l in {bad[0]}..{bad[-1]} contiguous {bad==list(range(bad[0],bad[-1]+1))}; B<0.6127 for l in {bad2[0]}..{bad2[-1]}; B at l=2000: 10^{float(logB(e,2000,0)/log(10)):.1f}")
print("B(3,l,0), l=1..6:", [round(float(exp(logB(3,l,0))),4) for l in range(1,7)])
# tail: for s=0, B(e,l+1,0)/B(e,l,0) > 1 for l >= 3?
print("s=0: min ratio B(e,l+1)/B(e,l) over 3<=l<=3000:", [float(min(exp(logB(e,l+1,0)-logB(e,l,0)) for l in range(3,3000))) for e in (1,2,3)])
