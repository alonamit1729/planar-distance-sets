#!/usr/bin/env python3
"""Attempted counterexample to Prop. thm:large-classes, property 2 (joint class of BOTH coordinates
at one place has mass <= 1/(p S^100)).  At a place v with tau(v)=v, f(v|v+)=1 (ramified in K/K+),
z and conj(z) have the same residue, so for a box P in Z[sqrt(-N)], N=p0 prime, the joint class has
mass ~1/p0, violating the conclusion.  The proposition is conditional on the rectangle bound
(#comparisons > n^3 L S^-0.6); this script shows the lattice fails that hypothesis:
Q(P)/(n^3 L) decays like N^-1/2 and D(P) sqrt(L)/n grows like N^1/2 (so the attempt fails).
Same computation covers the index-p sublattice Z + pZ i of Z[i] (form x^2+p^2 y^2, inert p)."""
import math, collections
def stats(N, target_n=2500):
    # box |a|<=M1, |b|<=M2, M1 ~ sqrt(N) M2, points a+b sqrt(-N)
    M2=max(1,int(round(math.sqrt(target_n/(4*math.sqrt(N))))))
    M1=int(round(math.sqrt(N)*M2))
    n=(2*M1+1)*(2*M2+1)
    cnt=collections.Counter()
    for a in range(-2*M1,2*M1+1):
        ma=2*M1+1-abs(a)
        for b in range(-2*M2,2*M2+1):
            if a==0 and b==0: continue
            cnt[a*a+N*b*b]+=ma*(2*M2+1-abs(b))
    Q=sum(v*v for v in cnt.values()); D=len(cnt); L=math.log(2*n)
    return n,D,Q,L
print("%6s %7s %8s %12s %12s %14s"%("N","n","D","D*sqrtL/n","Q/(n^3 L)","Q sqrtN/(n^3L)"))
for N in (1,2,5,13,29,53,101,197,401,9,49,121,361):
    n,D,Q,L=stats(N)
    print("%6d %7d %8d %12.3f %12.4f %14.3f"%(N,n,D,D*math.sqrt(L)/n,Q/(n**3*L),Q*math.sqrt(N)/(n**3*L)))
