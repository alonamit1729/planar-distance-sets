# R phase 16: smallest Mahler measures > 1 of monic reciprocal integer polynomials of degree 6 and 8
# (floating point enumeration; polynomials with computed 1 < M < cutoff are then examined exactly with sympy).
# Coefficient bound: M(P) <= mu  =>  |a_k| <= binom(n,k) mu.   WLOG a_1 >= 0 (x -> -x).
import numpy as np, sys
from math import comb, floor
import sympy as sp
def run(n,mu):
    h=n//2
    B=[floor(comb(n,k)*mu) for k in range(1,h+1)]
    found=[]
    cnt=0
    for a1 in range(0,B[0]+1):
        rest=np.array(np.meshgrid(*[np.arange(-b,b+1) for b in B[1:]],indexing="ij")).reshape(h-1,-1).T
        a=np.c_[np.full(len(rest),a1),rest].astype(float)
        if n==6:
            Q=np.c_[np.ones(len(a)),a[:,0],a[:,1]-3,a[:,2]-2*a[:,0]]
        else:
            Q=np.c_[np.ones(len(a)),a[:,0],a[:,1]-4,a[:,2]-3*a[:,0],a[:,3]-2*a[:,1]+2]
        # companion matrices of Q
        C=np.zeros((len(a),h,h)); C[:,0,:]=-Q[:,1:]
        for i in range(1,h): C[:,i,i-1]=1
        for lo in range(0,len(a),200000):
            t=np.linalg.eigvals(C[lo:lo+200000]).astype(complex)
            x=(t+np.sqrt(t*t-4))/2; ax=np.abs(x); ax=np.maximum(ax,1/np.maximum(ax,1e-300))
            M=ax.prod(axis=1)
            idx=np.nonzero(M<mu)[0]
            for i in idx: found.append((M[i],a[lo+i].astype(int).tolist()))
        cnt+=len(a)
    return cnt,found
x=sp.symbols('x')
cyc=[sp.cyclotomic_poly(k,x) for k in range(1,200) if sp.totient(k)<=8]
def classify(n,co):
    full=[1]+co+co[-2::-1]+[1]
    P=sp.Poly(full,x)
    facs=sp.factor_list(P.as_expr())[1]
    noncyc=[f for f,m in facs if sp.expand(f) not in [sp.expand(c) for c in cyc]]
    return P,facs,noncyc
for n,mu in ((6,1.45),(8,1.30)):
    cnt,found=run(n,mu)
    print("degree %d: %d polynomials enumerated (a_1>=0), %d with computed M < %g"%(n,cnt,len(found),mu))
    res=[]
    for M,co in found:
        P,facs,noncyc=classify(n,co)
        if not noncyc: continue      # product of cyclotomic polynomials: M = 1 exactly
        # exact-ish M from the non-cyclotomic factors
        Mx=1.0
        for f in noncyc:
            mult=[m for g,m in facs if g==f][0]
            for r in sp.Poly(f,x).nroots(n=30): Mx*=max(1.0,abs(complex(r)))**mult
        res.append((Mx,co,[ (sp.Poly(f,x).degree(), str(f)) for f in noncyc]))
    res.sort()
    print("  non-cyclotomic ones, smallest first:")
    for Mx,co,nf in res[:8]: print("   M=%.10f  a=%s  non-cyclotomic factors: %s"%(Mx,co,nf))
    irr=[r for r in res if len(r[2])==1 and r[2][0][0]==n]
    print("  smallest irreducible of degree %d: M=%.10f %s"%(n,irr[0][0],irr[0][2][0][1]))
    # among irreducible: those with no real root and exactly 2 roots on the unit circle (signature needs of l=0,s=1,e=n/2-2)
    def shape(f):
        rts=[complex(r) for r in sp.Poly(sp.sympify(f),x).nroots(n=30)]
        return sum(abs(r.imag)<1e-12 for r in rts), sum(abs(abs(r)-1)<1e-12 for r in rts)
    for Mx,co,nf in irr[:6]: print("     M=%.10f %s (real roots, roots on |x|=1) = %s"%(Mx,nf[0][1],shape(nf[0][1])))
    sys.stdout.flush()
