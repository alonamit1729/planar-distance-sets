#!/usr/bin/env python3
"""R phase 8, test 2: exact D(S) by brute force in K = Q(zeta_12), a = O_K = Z[zeta], zeta = e^{i pi/6}.
z = a0 + a1 zeta + a2 zeta^2 + a3 zeta^3;  sigma_1 = id, sigma_2: zeta -> zeta^5.  F = Q(sqrt3).
Squared distance |z|^2 = N_{K/F}(z) = p + q sqrt3 with integers
  p = a0^2+a1^2+a2^2+a3^2 + a0 a2 + a1 a3,   q = a0 a1 + a1 a2 + a2 a3   (checked numerically below).
Model set M(R1,R2) = {z in O_K: |sigma_1 z| <= R1, |sigma_2 z| <= R2}.  D(S) = number of distinct (p,q) over pairs.
Compares subsets S of density ~1/2 of a model set with the full model set of (nearly) equal cardinality."""
import numpy as np, math, sys, itertools
rng=np.random.default_rng(12345)
z1=np.exp(1j*math.pi/6)**np.arange(4); z2=np.exp(5j*math.pi/6)**np.arange(4)
def model(R1,R2):
    B=int(max(R1,R2))+2; r=np.arange(-B,B+1)
    A=np.array(np.meshgrid(r,r,r,r,indexing='ij')).reshape(4,-1).T
    keep=(np.abs(A@z1)<=R1)&(np.abs(A@z2)<=R2)
    return A[keep]
def pq(A):
    a0,a1,a2,a3=A.T
    return a0*a0+a1*a1+a2*a2+a3*a3+a0*a2+a1*a3, a0*a1+a1*a2+a2*a3
# check the norm formula
T=rng.integers(-9,10,size=(200,4)); p,q=pq(T); assert np.allclose(np.abs(T@z1)**2,p+q*math.sqrt(3)) and np.allclose(np.abs(T@z2)**2,p-q*math.sqrt(3))
def D(S):
    S=np.asarray(S,dtype=np.int64); n=len(S); keys=[]
    for i in range(n-1):
        d=S[i+1:]-S[i]; p,q=pq(d); keys.append(np.unique(p*(1<<20)+q))
        if len(keys)>=200: keys=[np.unique(np.concatenate(keys))]
    return len(np.unique(np.concatenate(keys)))
def rep(name,S):
    n=len(S); d=D(S); print(f"   {name:58s} n={n:5d}  D={d:6d}  D sqrt(log n)/n = {d*math.sqrt(math.log(n))/n:.4f}",flush=True); return n,d
def model_of_size(n,ratio=1.0):
    lo,hi=1.0,30.0
    for _ in range(40):
        mid=(lo+hi)/2
        if len(model(mid*ratio,mid/ratio))<n: lo=mid
        else: hi=mid
    return model(hi*ratio,hi/ratio),hi
R=float(sys.argv[1]) if len(sys.argv)>1 else 7.0
M=model(R,R); print(f"K=Q(zeta_12), a=O_K, full model set M(R,R), R={R}: |M|={len(M)} (volume count {4*math.pi**2*R**4/math.sqrt(144):.0f})")
rep("full M(R,R)",M)
print(" subsets S of M(R,R) and the full balanced model set of the same cardinality:")
subs={}
subs["random half"]=M[rng.random(len(M))<0.5]
subs["a0 even (index-2 subgroup, not an ideal)"]=M[M[:,0]%2==0]
subs["a0+a1+a2+a3 even (index-2 subgroup, not an ideal)"]=M[M.sum(1)%2==0]
subs["prime ideal (1+zeta^3) above 2 (index 4) = sqrt2-scaled copy of O"]=M[((M[:,1]-M[:,2])%2==0)&((M[:,0]+M[:,3]-M[:,1])%2==0)]
subs["Re(z)>=0 (half of the physical disc)"]=M[(M@z1).real>=-1e-9]
subs["Re(sigma_2 z)>=0 (half of the internal window)"]=M[(M@z2).real>=-1e-9]
subs["|sigma_2 z|<=R/sqrt2 (smaller window: a model set)"]=M[np.abs(M@z2)<=R/math.sqrt(2)]
subs["|z|<=R/sqrt2 (smaller disc: a model set)"]=M[np.abs(M@z1)<=R/math.sqrt(2)]
subs["a mod 2 in {0000,1000,0100,1100} (A=Z[i]-ish coset set mod 2)"]=M[(M[:,2]%2==0)&(M[:,3]%2==0)]
for name,S in subs.items():
    n,d=rep("S: "+name,S)
    Mn,r=model_of_size(n); n2,d2=rep(f"  reference: full M({r:.3f},{r:.3f})",Mn)
    print(f"      ratio [D(S)/|S|] / [D(ref)/|ref|] = {(d/n)/(d2/n2):.4f}")
print(" shape independence: full model sets of ratio R1/R2 = 1, 2, 4, (2+sqrt3) [unit: exactly similar], same volume:")
for ratio in (1.0,math.sqrt(2),2.0,math.sqrt(2+math.sqrt(3))):
    Mr=model(R*ratio/1.3,R/ratio/1.3); rep(f"M(R1,R2), R1/R2={ratio**2:.3f}",Mr)
