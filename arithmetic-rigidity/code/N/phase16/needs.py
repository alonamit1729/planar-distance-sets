# l=0: kappa_K^2 >= (1/(pi w)) (48/pi^2)^e (1296/pi^4)^s t' prod_i delta_i / s!   (Minkowski II, delta_i = k_i log M(u_i))
# For each (e,s) and each admissible w: the geometric mean of the delta_i that is needed.
# Admissible w (even): phi(w) | 2g, phi(w) < 2g, and if m = 2g/phi(w) is odd and w > 2 then e >= phi(w)/2
# (each real place of Q(zeta_w)^+ has a real place of F above it when [F:Q(zeta_w)^+] is odd).
# t' >= 1.299 if e odd (Lemma C); t' >= 2 if e odd and w = 4 exactly... (K = F(i): only primes above 2 ramify) - used only if w%4==0 and K=F(i) i.e. any w with 4|w.
import sys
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
A=48/pi**2; C=1296/pi**4
L=log(1.17628)
def admissible(e,s):
    g=e+2*s; out=[]
    for w in range(2,40*g,2):
        f=phi(w)
        if (2*g)%f or f>=2*g: continue
        m=2*g//f
        if w>2 and m%2==1 and e<f//2: continue
        out.append(w)
    return out
def tprime(e,w):
    if e%2==0: return 1.0
    if w%4==0: return 2.0      # K=F(i): ramified primes lie above 2, wild: t' >= 2
    return 1.299
if __name__=="__main__":
    for thr,name in ((0.9467,'strong'),(0.6127,'weak')):
        print('threshold',name,thr)
        for s in range(2,11):
            for e in range(1,40):
                g=e+2*s; rows=[]
                for w in admissible(e,s):
                    c=A**e*C**s*tprime(e,w)/factorial(s)/(pi*w)
                    need=(thr/c)**(1.0/s)
                    if need>L: rows.append((w,need,exp(need)))
                if rows: print(' (e,s)=(%d,%d) deg %d:'%(e,s,2*g),' '.join('w=%d:delta>=%.4f(M>=%.4f)'%r for r in rows))
