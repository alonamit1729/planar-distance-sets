# Reviewer R, phase 7, Part 1: independent numerics for Theorem E (written before reading D's sections 3-4).
# E1(theta) = mean over norms n<=X of |S_n(theta)|/r(n);  also restricted to r(n)>=32, and the J_0 comparison.
import numpy as np, sys
from scipy.special import j0
X=int(float(sys.argv[1])) if len(sys.argv)>1 else 10**6
R=int(np.sqrt(X))
xs=np.arange(-R,R+1)
A,B=np.meshgrid(xs,xs,indexing='ij')
n=(A*A+B*B).ravel(); m=(n<=X)&(n>0)
a=A.ravel()[m].astype(np.float64); b=B.ravel()[m].astype(np.float64); n=n[m]
r=np.bincount(n,minlength=X+1); norms=np.nonzero(r)[0]; rn=r[norms]
print("X",X,"norms",len(norms),"mean r^-1/2",np.mean(rn**-0.5))
def E(th,label):
    S=np.bincount(n,weights=np.cos(2*np.pi*(th[0]*a+th[1]*b)),minlength=X+1)[norms]
    ratio=np.abs(S)/rn
    big=rn>=32
    # J0 prediction (angular equidistribution), only meaningful for tiny theta
    t=np.hypot(*th)
    pj=np.mean(np.abs(j0(2*np.pi*t*np.sqrt(norms))))
    print(f"{label:38s} E1={ratio.mean():.4f}  E1(r>=32)={ratio[big].mean():.4f}  |S|^2/r mean={np.mean(S*S/rn):.3f}  mean|J0|={pj:.4f}")
sx=np.sqrt(X)
E((2**.5,3**.5),"generic")
for K in (0.25,0.5,1,2,4,8,16,64):
    E((K/sx,0),f"theta=({K}/sqrtX,0)")
    E((K/sx*np.cos(1),K/sx*np.sin(1)),f"theta={K}/sqrtX * e^(i)")
E((X**-0.25,0.3*X**-0.25),"|theta|~X^-1/4")
E((X**-0.1,0.3*X**-0.1),"|theta|~X^-0.1")
# Gaussian fractions a/q with moderate N(q), and c/sqrtX neighbours
def frac(a,q): z=complex(*a)/complex(*q); return (z.real,z.imag)
for q,aa in [((3,0),(1,0)),((2,1),(1,0)),((3,2),(1,0)),((7,0),(1,0)),((7,0),(1,2)),((4,1),(1,0)),((5,0),(1,0)),((11,0),(1,3)),((13,0),(1,5)),((6,5),(1,0)),((10,1),(1,0)),((31,0),(1,7)),((65,0),(1,8)),((65,0),(1,18)),((25,0),(1,7)),((125,0),(1,57))]:
    th=frac(aa,q); E(th,f"a/q={aa}/{q} N(q)={q[0]**2+q[1]**2}")
    E((th[0]+3/sx,th[1]+1/sx),f"   + (3,1)/sqrtX")
