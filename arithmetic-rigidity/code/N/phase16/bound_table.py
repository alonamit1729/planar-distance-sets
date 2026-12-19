# Theorem 16.1/16.2: kappa_K^2 >= (t'/pi) (48 alpha/pi^3)^e (6c/pi)^l (1296 r^2/pi^4)^s
# subject to (2 sin alpha)^e (2 sinh(c/2))^l (2 sinh r)^(2s) <= 1, 0 < alpha <= pi/2.   (t' >= 1 not used here.)
# NOTE: a Lorentzian place enters the constraint to the first power, a complex place to the second.
# (a) simple choice alpha = pi/2, 2 sinh(c/2) = (2 sinh r)^2 = 2^(-e/(l+s));  (b) for l = 0: optimised over alpha (grid).
from math import *
def simple(e,l,s):
    x=2**(-e/(1.0*(l+s))); c=2*asinh(x/2); r=asinh(sqrt(x)/2)
    return (24/pi**2)**e*(6*c/pi)**l*(1296*r*r/pi**4)**s/pi
def opt(e,l,s,n=400):
    best=0
    for i in range(1,n+1):
        al=pi/2*i/n
        # remaining budget: (2 sinh(c/2))^(2l) (2 sinh r)^(2s) = (2 sin al)^(-e) =: Bd ; split x^(2l) y^(2s) = Bd, x = z^t..., scan y
        Bd=(2*sin(al))**(-e)
        if l==0:
            y=Bd**(1.0/(2*s)); r=asinh(y/2)
            if r>=pi/2: r=pi/2-1e-9     # disc of radius r must embed in R x T and 2r < pi keeps the sup formula; cap
            v=(48*al/pi**3)**e*(1296*r*r/pi**4)**s/pi
        elif s==0:
            x=Bd**(1.0/(2*l)); c=2*asinh(x/2); v=(48*al/pi**3)**e*(6*c/pi)**l/pi
        else:
            v=0
            for j in range(1,60):
                y=0.02*j*1.0
                r=asinh(y/2)
                if r>=pi/2: break
                x=(Bd/y**(2*s))**(1.0/(2*l)); c=2*asinh(x/2)
                v=max(v,(48*al/pi**3)**e*(6*c/pi)**l*(1296*r*r/pi**4)**s/pi)
        best=max(best,v)
    return best
print("l = 0: simple bound (alpha=pi/2) and optimised bound for kappa^2 (without t')")
for s in range(1,9):
    print(" s=%d:"%s,' '.join('e=%d:%.3f/%.3f'%(e,simple(e,0,s),opt(e,0,s)) for e in (1,2,3,4,5,6,8,12,20)))
mn=min((simple(e,0,s),e,s) for e in range(1,400) for s in range(1,200)); print(" minimum over 1<=e<400, 1<=s<200:",mn)
print("l >= 1: simple bound (for information; l >= 1 is settled by Corollary 15.4(a), not by this table)")
for l in range(1,5):
  for s in range(0,3):
    print(" l=%d s=%d:"%(l,s),' '.join('e=%d:%.3f'%(e,simple(e,l,s)) for e in (1,2,3,4,6,10,20)))
mn=min((simple(e,l,s),e,l,s) for e in range(1,200) for l in range(1,80) for s in range(0,60)); print(" minimum over 1<=e<200, 1<=l<80, 0<=s<60:",mn)
