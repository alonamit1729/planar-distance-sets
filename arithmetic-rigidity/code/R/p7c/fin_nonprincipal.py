#!/usr/bin/env python3
"""Reviewer phase 7: (i) finite-size ratio for a NON-principal ambient ideal, disc -23:
 a = P2 (form 2x^2+xy+3y^2), S = (index-2 sub-ideal of a that is principal) cap disc; D(S)/D(disc of a with |S| points).
 (ii) valuation distribution at p=2,3 on the Hasse set n_0 cap N(K^x) (= all ideal norms, one genus) versus on N(a)."""
import numpy as np, math
def rep(a,b,c,X):
    D=b*b-4*a*c; r=np.zeros(X+1,dtype=bool); ym=int(math.sqrt(4*a*X/(-D)))+1
    for y in range(-ym,ym+1):
        d=b*b*y*y-4*a*(c*y*y-X)
        if d<0: continue
        s=math.isqrt(d); xs=np.arange(math.ceil((-b*y-s)/(2*a))-1, math.floor((-b*y+s)/(2*a))+2,dtype=np.int64)
        v=a*xs*xs+b*y*xs+c*y*y; v=v[(v>=1)&(v<=X)]; r[v]=True
    return r
X=10**7
P=rep(1,1,6,X); Q=rep(2,1,3,X)
print("X, #N(O)<=X, #N(P2-class)<=X, ratio")
for Y in [10**4,10**5,10**6,10**7]:
    print(f"  {Y:9d} {P[:Y+1].sum():8d} {Q[:Y+1].sum():8d}  {P[:Y+1].sum()/Q[:Y+1].sum():.4f}")
print("S = (2)O-multiple inside a=P2bar (principal sub-ideal of index 2 in a non-principal a), disc with 4R^2 = X*N(a):")
print("  D(S) = #N(O)(X/2);  D(disc of a with |S| points) = #N(a-class)(X/2);  ratio:")
for Y in [10**5,10**6,10**7]:
    print(f"  X={Y}: {P[:Y//2+1].sum()/Q[:Y//2+1].sum():.4f}")
# (ii)
for p in (2,3):
    for nm,S in (("N(O)",P),("N(P2-class)",Q),("genus (either form)",P|Q)):
        n=np.nonzero(S)[0]; n=n[n>0]
        for Y in (10**5,10**6,10**7):
            nn=n[n<=Y]
            print(f"  p={p} {nm:20s} X={Y:8d}: share with p not dividing n = {np.mean(nn%p!=0):.4f}   (d_0 = {1-1/p:.4f})")
