#!/usr/bin/env python3
"""Reviewer phase 4: brute-force check of the combinatorial part of Prop. 2.1 of C-phase3 (f*(C) >= kappa(C), equality iff
coset of an ideal) for O/pO, with f* from the density formulas: inert f=(j(p+1)+1)/p^2; split f=j/p+i/p+(1-i)/p^2.
Exhaustive for p^2 <= 9 (all subsets), random + greedy-adversarial sampling for p = 5, 7."""
import itertools, random
from fractions import Fraction as Fr
random.seed(7)
def setup(p, form):   # form: N(a,b) mod p ; split iff some nonzero isotropic vector
    V=[(a,b) for a in range(p) for b in range(p)]
    N={v:form(*v)%p for v in V}
    split=any(N[v]==0 for v in V if v!=(0,0))
    return V,N,split
def fstar(C,p,N,split):
    D={((a-c)%p,(b-d)%p) for (a,b) in C for (c,d) in C}
    j=len({N[v] for v in D if N[v]!=0}); i=int(any(N[v]==0 for v in D if v!=(0,0)))
    return (Fr(j*(p+1)+1,p*p) if not split else Fr(j,p)+Fr(i,p)+Fr(1-i,p*p)), D
def is_ideal_coset(C,p,N,split,D):
    # C coset of subgroup H=D with |D|=|C| and H an ideal: H in {0, whole, isotropic line}
    if len(D)!=len(C): return False
    if len(C) in (1,p*p): return True
    return split and len(C)==p and all(N[v]==0 for v in D)
def check(C,p,N,split,stats):
    f,D=fstar(C,p,N,split); k=Fr(len(C),p*p)
    stats[0]+=1
    if f<k: stats[1]+=1; print("VIOLATION",p,sorted(C))
    if f==k and not is_ideal_coset(C,p,N,split,D): stats[2]+=1; print("EQUALITY non-ideal",p,sorted(C))
    if f!=k and is_ideal_coset(C,p,N,split,D): stats[2]+=1; print("ideal coset without equality",p,sorted(C))
    return f/k
for name,p,form in [("Z[w], p=2 inert",2,lambda a,b:a*a+a*b+b*b),("Z[i], p=3 inert",3,lambda a,b:a*a+b*b),
                    ("Z[sqrt-2], p=3 split",3,lambda a,b:a*a+2*b*b),("Z[w], p=5 inert",5,lambda a,b:a*a+a*b+b*b),
                    ("Z[i], p=5 split",5,lambda a,b:a*a+b*b),("Z[i], p=7 inert",7,lambda a,b:a*a+b*b),("Z[w], p=7 split",7,lambda a,b:a*a+a*b+b*b)]:
    V,N,split=setup(p,form); st=[0,0,0]; best=None
    if p*p<=9:
        for r in range(1,p*p+1):
            for C in itertools.combinations(V,r):
                rho=check(C,p,N,split,st)
                if not is_ideal_coset(C,p,N,split,fstar(C,p,N,split)[1]): best=rho if best is None else min(best,rho)
    else:
        for _ in range(40000):
            C=random.sample(V,random.randint(1,p*p)); rho=check(C,p,N,split,st)
            if not is_ideal_coset(C,p,N,split,fstar(C,p,N,split)[1]): best=rho if best is None else min(best,rho)
        # structured: all subgroups' cosets and unions of two lines, lines minus/plus points, all subsets of size<=3
        lines=[[((t*u)%p,(t*v)%p) for t in range(p)] for (u,v) in [(1,m) for m in range(p)]+[(0,1)]]
        for L in lines:
            for M in lines:
                for sh in V[:p+2]:
                    C=set(L)|{((a+sh[0])%p,(b+sh[1])%p) for (a,b) in M}; rho=check(C,p,N,split,st)
                    if not is_ideal_coset(C,p,N,split,fstar(C,p,N,split)[1]): best=min(best,rho)
            for v in V:
                for C in (set(L)-{v}, set(L)|{v}):
                    if C:
                        rho=check(C,p,N,split,st)
                        if not is_ideal_coset(C,p,N,split,fstar(C,p,N,split)[1]): best=min(best,rho)
        for C in itertools.combinations(V,3): check(C,p,N,split,st)
        for v in V: check(set(V)-{v},p,N,split,st)
    print(f"{name:22s} split={split}: sets checked {st[0]}, violations f<kappa {st[1]}, equality-case mismatches {st[2]}, min f/kappa over non-ideal-cosets {float(best):.4f}")
