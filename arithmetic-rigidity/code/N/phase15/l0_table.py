# l=0: kappa^2 >= (1/(pi w_K)) 4.863^e 13.305^s prod t' Reg^1,  Reg^1 >= delta^s/s!  (s>=2), = k log M (s=1)
# delta: log 1.17628 for degree 2g <= 20 [SOURCE-CLAIM Boyd/Mossinghoff], Voutier otherwise.
from math import *
def phi(n):
    r=n;p=2;m=n
    while p*p<=m:
        if m%p==0:
            while m%p==0:m//=p
            r-=r//p
        p+=1
    if m>1:r-=r//m
    return r
def wmax(deg):  # largest even w with phi(w) | deg, phi(w) < deg
    return max(w for w in range(2,20*deg+10,2) if deg%phi(w)==0 and phi(w)<deg)
def delta(deg):
    if deg<=20: return log(1.17628)
    return min(0.25*(log(log(D))/log(D))**3 for D in range(21,deg+1))
A=48/pi**2; C=1296/pi**4
for s in range(2,13):
    out=[]
    for thr,name in ((0.9467,'strong'),(0.6127,'weak')):
        def ok(e,c):
            deg=2*e+4*s; t=1.299 if e%2 else 1.0
            return A**e*c**s*t*delta(deg)**s/factorial(s)/(pi*wmax(deg))>=thr
        e=1+max([x for x in range(1,150) if not ok(x,C)],default=0)       # all e'>=e pass (checked to 150)
        e_old=1+max([x for x in range(1,150) if not ok(x,C/36)],default=0)
        out.append('%s: e>=%d (was e>=%d)'%(name,e,e_old))
    print('s=%d'%s,'; '.join(out))
