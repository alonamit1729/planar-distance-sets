# Referee phase 9: cheap sanity checks for dense-subsets.tex
import numpy as np, math, cmath
from mpmath import mp, besselj, sqrt as msqrt, findroot
from sympy import primerange, factorint
mp.dps = 20
print("== 1. constants")
# Landau-Ramanujan and Bernays (x^2-xy+y^2) via Euler products over inert primes up to 1e7
P = np.array(list(primerange(2, 10**7)), dtype=np.float64)
p4 = P[(P % 4) == 3]; p3 = P[(P % 3) == 2]
bi = (1/math.sqrt(2))*np.exp(-0.5*np.sum(np.log1p(-1/p4**2)))
bw = (1/(math.sqrt(2)*3**0.25))*np.exp(-0.5*np.sum(np.log1p(-1/p3**2)))
print(" b_Z[i] ~", bi, " b_Z[w] ~", bw)
print(" c_Z[i] = 4/pi b =", 4/math.pi*bi, "  c_Z[w] = 2 sqrt3/pi b =", 2*math.sqrt(3)/math.pi*bw)
print(" (2pi/sqrt3)*1.1 =", 2*math.pi/math.sqrt(3)*1.1, "<= 4 ?")
print("== 2. sup sqrt(x)|J1(x)|, needed <= 1 for |J1(x)|<=x^-1/2")
xs = np.linspace(0.01, 200, 400001)
from scipy.special import j1
v = np.sqrt(xs)*np.abs(j1(xs)); print(" max on (0,200]:", v.max(), "at x=", xs[v.argmax()])
print("== 3. ratio S_n(theta)/r(n), theta=1/(1-2i), by v_5(n)  (Z[i])")
def Phi(n):
    out=[]; r=int(math.isqrt(n))
    for x in range(-r,r+1):
        y2=n-x*x; y=int(math.isqrt(y2))
        if y*y==y2:
            out.append(complex(x,y));
            if y: out.append(complex(x,-y))
    return out
th = 1/(1-2j)
acc={1:[],2:[]}
for n in range(5, 200000, 5):
    v=0; m=n
    while m%5==0: m//=5; v+=1
    if v>2: continue
    ph=Phi(n)
    if len(ph)<64: continue
    s=sum(cmath.exp(2j*math.pi*(th*z.conjugate()).real) for z in ph)
    acc[v].append(s.real/len(ph))
for v in acc: print("  v_5(n)=",v," mean ratio over n with r(n)>=64:", np.mean(acc[v]), " (#",len(acc[v]),")")
print("== 4. Prop S constant: b V(G) sqrt(log G)/4 for G in [26,1e7]")
Pl = list(primerange(2, 10**7+1))
V=0.5; mn=9; arg=None; k=0
import bisect
logV=math.log(0.5)
vals=[]
prev=2
# V(G) is a step function decreasing at primes; minimum of V*sqrt(log G) on [p_k, p_{k+1}) is at G=p_k (left end)
for p in Pl:
    if p==2: continue
    logV += math.log1p(-1/p) if p%4==1 else math.log1p(-1/p**2)
    if p>=26:
        val=bi*math.exp(logV)*math.sqrt(math.log(p))/4
        if val<mn: mn=val; arg=p
# also G=26 itself (primes <=26 are those <=23)
lv=math.log(0.5)
for p in Pl:
    if p>26: break
    if p==2: continue
    lv += math.log1p(-1/p) if p%4==1 else math.log1p(-1/p**2)
print(" at G=26:", bi*math.exp(lv)*math.sqrt(math.log(26))/4, "  min over primes 26<p<=1e7:", mn, "at", arg)
print(" 4(1+sqrt(pi/2))^2/pi =", 4*(1+math.sqrt(math.pi/2))**2/math.pi)
