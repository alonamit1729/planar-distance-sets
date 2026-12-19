#!/usr/bin/env python3
"""R phase 8, test 1 (independent of D's code). Imaginary quadratic field of discriminant D<0, ALL ideal classes.
For each reduced form f=(a,b,c) of discriminant D (ideal class of a_f, N(z)/N(a_f) = f(x,y)):
 (G)  Lemma G: r_f(n) >= w 2^(omega_split(n) - |G|^2) for every represented n <= X; prints the minimum of
      r_f(n)/(w 2^omega_split(n)) and where; G = Cl^2 (squares of the form class group), |G| computed.
 (W)  window identity r_f(m n2) = r_f0(m) r_f(n2)/w, f0 principal form, n2 prime to m:
      (W+) m = product of two primes represented by f0 (principal prime factors): must hold for all n2;
      (W-) m = product of two split primes NOT represented by f0: counts the failures (expected: fails).
 (P)  h=3 only (D=-23): pattern test for Prop. F_CM at M=2: fraction r(m)/r(4m) (pattern (1,1) at the split
      prime 2) against 1/3, by the number k of non-principal split primes dividing m (m odd).
usage: t1_forms.py D X"""
import sys, math, numpy as np
D=int(sys.argv[1]); X=int(float(sys.argv[2]))
w={-3:6,-4:4}.get(D,2)
def reduced_forms(D):
    out=[]
    for a in range(1,int(math.sqrt(-D/3))+2):
        for b in range(-a+1,a+1):
            if (b*b-D)%(4*a): continue
            c=(b*b-D)//(4*a)
            if c<a: continue
            if a==c and b<0: continue
            if math.gcd(math.gcd(a,b),c)!=1: continue
            out.append((a,b,c))
    return out
def repcount(f,X):
    a,b,c=f; r=np.zeros(X+1,dtype=np.int64)
    ymax=int(math.sqrt(4*a*X/(-D)))+1
    for y in range(-ymax,ymax+1):
        disc=(b*y)**2-4*a*(c*y*y-X)
        if disc<0: continue
        s=math.sqrt(disc); lo=math.ceil((-b*y-s)/(2*a))-1; hi=math.floor((-b*y+s)/(2*a))+1
        x=np.arange(lo,hi+1,dtype=np.int64); n=a*x*x+b*x*y+c*y*y
        n=n[(n>0)&(n<=X)]; np.add.at(r,n,1)
    return r
forms=reduced_forms(D); h=len(forms)
# composition is not needed: |Cl^2| = h / |Cl[2]|, Cl[2] = ambiguous classes (b=0, b=a or a=c)
amb=sum(1 for (a,b,c) in forms if b==0 or b==a or a==c); G=h//amb
print(f"D={D} X={X} w={w} h={h} forms={forms} |Cl[2]|={amb} |G|=|Cl^2|={G}")
# smallest prime factor sieve, omega_split
spf=np.zeros(X+1,dtype=np.int64)
for p in range(2,X+1):
    if spf[p]==0: spf[p::p][spf[p::p]==0]=p
def kron(D,p):
    if p==2: return 0 if D%2==0 else (1 if D%8 in (1,) else -1)
    t=pow(D%p,(p-1)//2,p); return -1 if t==p-1 else t
primes=[p for p in range(2,X+1) if spf[p]==p]
split=[p for p in primes if kron(D,p)==1]
om=np.zeros(X+1,dtype=np.int64)
for p in split: om[p::p]+=1
R=[repcount(f,X) for f in forms]
r0=R[0]
for f,r in zip(forms,R):
    idx=np.nonzero(r)[0]; q=r[idx]/(w*2.0**om[idx]); j=np.argmin(q)
    ok=bool(np.all(r[idx]*2.0**(G*G) >= w*2.0**om[idx]))
    print(f"(G) form {f}: {len(idx)} values; min r/(w 2^omega_split) = {q[j]:.5f} at n={idx[j]} (r={r[idx[j]]}, omega={om[idx[j]]}); bound 2^-|G|^2 = {2.0**(-G*G):.2e}; Lemma G holds: {ok}")
prin=[p for p in split if r0[p]>0 and p>=5]; nonprin=[p for p in split if r0[p]==0 and p>=5]
def wtest(m,tag):
    for f,r in zip(forms,R):
        n2=np.arange(1,X//m+1); n2=n2[(r[n2]>0)]
        n2=n2[np.array([math.gcd(int(t),m)==1 for t in n2],dtype=bool)]
        lhs=r[m*n2]; rhs=r0[m]*r[n2]//w
        bad=int(np.sum(lhs!=rhs))
        print(f"(W{tag}) m={m} r_f0(m)={r0[m]} form {f}: {len(n2)} values n2, identity fails for {bad}")
if prin: wtest(prin[0]*prin[1],'+'); wtest(prin[2]*prin[5],'+')
if nonprin: wtest(nonprin[0]*nonprin[1],'-'); wtest(nonprin[0],'-')
if D==-23:
    npr=np.zeros(X+1,dtype=np.int64)
    for p in nonprin: npr[p::p]+=1
    m=np.arange(1,X//4+1,2); m=m[r0[4*m]>0]
    frac=r0[m]/r0[4*m]; k=npr[m]
    print("(P) D=-23, nu=4m, m odd: fraction of Phi_nu with pattern (1,1) at 2 (= r(m)/r(4m)); Prop. F_CM predicts 1/3 for typical nu")
    for kk in range(0,int(k.max())+1):
        s=frac[k==kk]
        if len(s): print(f"   k={kk} non-principal split primes | m: {len(s):7d} values; mean {s.mean():.4f}, min {s.min():.4f}, max {s.max():.4f}, mean |f-1/3| = {np.abs(s-1/3).mean():.4f}")
