# Smallest Mahler measure > 1 of monic reciprocal integer sextics x^6+a x^5+b x^4+c x^3+b x^2+a x+1
# (|a|<=6M, |b|<=15M, |c|<=20M with M<1.45).  Also degree 4 and 2 for completeness.
import numpy as np, itertools
def scan(deg,M0):
    from math import comb
    h=deg//2; rng=[range(-int(comb(deg,i)*M0),int(comb(deg,i)*M0)+1) for i in range(1,h+1)]
    res=[]
    for co in itertools.product(*rng):
        half=[1]+list(co); P=half+half[-2::-1]
        r=np.roots(P); M=float(np.prod(np.maximum(1,np.abs(r))))
        if 1.01<M<M0: res.append((M,P))
    res.sort(); return res[:4]
for deg,M0 in ((2,3.0),(4,1.8),(6,1.45)):
    print(deg,scan(deg,M0),flush=True)
