# R phase 16: the planar relaxed two-set problem behind Theorem 15.2 (Steps 3-6 of N-phase15):
#   G, G' star-shaped about 0 in the quadrant, c = max (x+x')(y+y') over G x G'.  Claim: min(V(G),V(G')) <= c^2/6,
#   V(G) = int_G 4xy.  Star-shaped sets r <= R(theta): V = int R^4 cos sin dtheta.
# Optimiser over pairs of piecewise-linear log R(theta) with K knots; reports the smallest c^2/(6 min V) (claim: >= 1),
# and the same with sqrt(V V').
import numpy as np
from scipy.optimize import minimize
rng=np.random.default_rng(163)
N=240; th=(np.arange(N)+0.5)*(np.pi/2)/N; ct=np.cos(th); st=np.sin(th); dth=(np.pi/2)/N
def prof(v,K):
    kn=np.linspace(0,np.pi/2,K); return np.exp(np.interp(th,kn,v))
def val(v,K,gm=False,same=False):
    R1=prof(v[:K],K); R2=R1 if same else prof(v[K:],K)
    V1=(R1**4*ct*st).sum()*dth; V2=(R2**4*ct*st).sum()*dth
    X=(R1*ct)[:,None]+(R2*ct)[None,:]; Y=(R1*st)[:,None]+(R2*st)[None,:]
    c=(X*Y).max()
    return c*c/(6*(np.sqrt(V1*V2) if gm else min(V1,V2)))
tri=np.log(1/(ct+st))
print("check: triangle x+y<=1 with itself: %.6f (exact 1)"%val(np.r_[np.log(1/(np.cos(np.linspace(0,np.pi/2,61))+np.sin(np.linspace(0,np.pi/2,61))))]*2 if False else np.tile(np.log(1/(np.cos(np.linspace(0,np.pi/2,61))+np.sin(np.linspace(0,np.pi/2,61)))),2),61))
for same in (True,False):
    for gm in ((False,) if same else (False,True)):
        for K in (3,5,9,13):
            best=1e9
            for t in range(14):
                v0=rng.normal(scale=0.6,size=(K if same else 2*K))
                if t==0: v0=np.tile(np.log(1/(np.cos(np.linspace(0,np.pi/2,K))+np.sin(np.linspace(0,np.pi/2,K)))),1 if same else 2)+rng.normal(scale=0.2,size=(K if same else 2*K))
                f=lambda v: val(v,K,gm,same)
                r=minimize(f,v0,method="Powell",options=dict(maxiter=40000,xtol=1e-9,ftol=1e-13))
                r=minimize(f,r.x,method="Nelder-Mead",options=dict(maxiter=20000,xatol=1e-10,fatol=1e-14))
                best=min(best,r.fun)
            print("  %s, %s, K=%2d knots: smallest c^2/(6 V) = %.6f"%("G=G'" if same else "G!=G'","sqrt(VV')" if gm else "min(V,V')",K,best),flush=True)
