# R phase 16: adversarial numerical tests of Theorem 15.1 (N-phase15):
#   M := Leb{(x-x')(y-y')} >= min(|W|,|W'|)   for compact W, W' in R^2.
# (A) pairs of convex polygons: exact M (image of the convex set W-W' is an interval), optimiser hunting for
#     small M/min(|W|,|W'|) and small M/sqrt(|W||W'|);
# (B) unions of grid cells (non-convex, disconnected): exact M as a union of intervals; random + annealing;
# (C) named sets.
import numpy as np, sys
from scipy.spatial import ConvexHull
from scipy.optimize import minimize
rng=np.random.default_rng(16)

def hull(P):
    try: h=ConvexHull(P); return P[h.vertices], h.volume
    except Exception: return None, 0.0
def M_convex(P,Q):
    D=(P[:,None,:]-Q[None,:,:]).reshape(-1,2)
    H,_=hull(D)
    if H is None: return 0.0
    lo=np.inf; hi=-np.inf
    n=len(H)
    for i in range(n):
        p=H[i]; d=H[(i+1)%n]-p
        ts=[0.0,1.0]
        if abs(d[0]*d[1])>1e-300:
            t=-(p[0]*d[1]+p[1]*d[0])/(2*d[0]*d[1])
            if 0<t<1: ts.append(t)
        for t in ts:
            v=(p[0]+t*d[0])*(p[1]+t*d[1]); lo=min(lo,v); hi=max(hi,v)
    return hi-lo
def ratios(v,k):
    P=v[:2*k].reshape(k,2); Q=v[2*k:].reshape(-1,2)
    HP,a=hull(P); HQ,b=hull(Q)
    if a<1e-9 or b<1e-9: return 1e9,1e9
    M=M_convex(HP,HQ)
    return M/min(a,b), M/np.sqrt(a*b)

print("(C) named convex sets")
dia=np.array([[1,0],[0,1],[-1,0],[0,-1.]])
sq=np.array([[1,1],[-1,1],[-1,-1],[1,-1.]])
def show(name,P,Q):
    _,a=hull(P);_,b=hull(Q);M=M_convex(hull(P)[0],hull(Q)[0])
    print("  %-46s |W|=%.4f |W'|=%.4f M=%.4f  M/min=%.4f  M/gm=%.4f"%(name,a,b,M,M/min(a,b),M/np.sqrt(a*b)))
show("diamond, diamond",dia,dia)
show("diamond, -diamond+shift(3,-2)",dia,-dia+np.array([3,-2.]))
show("square, square",sq,sq)
for lam in (0.5,2,5): show("diamond, %g*diamond"%lam,dia,lam*dia)
for a in (1.5,3,10): show("diamond, squeezed diamond (x*%g,y/%g)"%(a,a),dia,dia*np.array([a,1/a]))
for a in (3,30): show("squeezed diamond twice (a=%g) [invariance]"%a,dia*np.array([a,1/a]),dia*np.array([a,1/a]))
for L in (10,1000): show("thin rectangle [0,%g]x[0,1/%g], same"%(L,L),np.array([[0,0],[L,0],[L,1/L],[0,1/L]]),np.array([[0,0],[L,0],[L,1/L],[0,1/L]]))
show("thin rect horizontal vs vertical",np.array([[0,0],[10,0],[10,.1],[0,.1]]),np.array([[0,0],[.1,0],[.1,10],[0,10.]]))
th=np.linspace(0,2*np.pi,400,endpoint=False); disc=np.c_[np.cos(th),np.sin(th)]
show("disc, disc",disc,disc)
show("diamond, disc of equal area",dia,disc*np.sqrt(2/np.pi))
show("triangle x,y>=0,x+y<=1 (half diamond), same",np.array([[0,0],[1,0],[0,1.]]),np.array([[0,0],[1,0],[0,1.]]))
show("triangle, -triangle",np.array([[0,0],[1,0],[0,1.]]),-np.array([[0,0],[1,0],[0,1.]]))

print("(A) optimiser over pairs of convex polygons (k vertices each), Nelder-Mead from random starts")
for which,label in ((0,"M/min(|W|,|W'|)"),(1,"M/sqrt(|W||W'|)")):
    best=1e9; bestv=None
    for k in (3,4,6,8):
        for trial in range(60):
            v0=rng.normal(size=4*k)*np.repeat(rng.uniform(0.3,3,size=2),2*k)
            f=lambda v: ratios(v,k)[which]
            r=minimize(f,v0,method="Nelder-Mead",options=dict(maxiter=6000,xatol=1e-9,fatol=1e-12))
            r=minimize(f,r.x,method="Nelder-Mead",options=dict(maxiter=6000,xatol=1e-10,fatol=1e-13))
            if r.fun<best: best=r.fun; bestv=(k,r.x.copy())
        print("   k=%d: smallest %s so far = %.6f"%(k,label,best)); sys.stdout.flush()
    k,v=bestv
    print("  minimiser found: W hull vertices",np.round(hull(v[:2*k].reshape(k,2))[0],3).tolist())
    print("                   W' hull vertices",np.round(hull(v[2*k:].reshape(k,2))[0],3).tolist())

# (B) unions of grid cells.  cells [i,i+1]x[j,j+1] scaled by (sx,sy); exact image:
def M_cells(A,B,sx=1.0,sy=1.0):
    ia,ja=np.nonzero(A); ib,jb=np.nonzero(B)
    dx=(ia[:,None]-ib[None,:]).ravel(); dy=(ja[:,None]-jb[None,:]).ravel()
    pairs=np.unique(np.c_[dx,dy],axis=0)
    ints=[]
    for dx,dy in pairs:
        xs=np.array([dx-1,dx+1])*sx; ys=np.array([dy-1,dy+1])*sy
        pr=np.outer(xs,ys); ints.append((pr.min(),pr.max()))
    ints.sort(); tot=0; cur_lo,cur_hi=ints[0]
    for lo,hi in ints[1:]:
        if lo<=cur_hi: cur_hi=max(cur_hi,hi)
        else: tot+=cur_hi-cur_lo; cur_lo,cur_hi=lo,hi
    return tot+cur_hi-cur_lo
def ratio_cells(A,B,sx=1,sy=1):
    a=A.sum()*sx*sy; b=B.sum()*sx*sy
    if a==0 or b==0: return 1e9
    return M_cells(A,B,sx,sy)/min(a,b)
print("(B) unions of grid cells: named sets")
def stair(n):   # cells inside diamond |x|+|y|<=n, grid 2n x 2n
    A=np.zeros((2*n,2*n),int)
    for i in range(2*n):
        for j in range(2*n):
            xs=(i-n,i-n+1); ys=(j-n,j-n+1)
            if max(abs(x)+abs(y) for x in xs for y in ys)<=n: A[i,j]=1
    return A
for n in (2,4,8,16,32):
    A=stair(n); print("  staircase diamond n=%d: ratio %.4f"%(n,ratio_cells(A,A)))
def hyp(n,T):   # cells meeting {|xy|<=1,|x|,|y|<=T}, cell size T/n
    A=np.zeros((2*n,2*n),int); h=T/n
    for i in range(2*n):
        for j in range(2*n):
            x=min(abs(i-n),abs(i-n+1))*h; y=min(abs(j-n),abs(j-n+1))*h
            if x*y<=1: A[i,j]=1
    return A,h
for T in (2,4,8):
    A,h=hyp(16,T); print("  truncated {|xy|<=1}, T=%g: ratio %.3f"%(T,ratio_cells(A,A,h,h)))
n=12
for wdt in (1,2):
    A=np.zeros((2*n,2*n),int); A[n-wdt:n+wdt,:]=1; A[:,n-wdt:n+wdt]=1
    print("  cross (near the axes), arm half-width %d of %d: ratio %.3f"%(wdt,n,ratio_cells(A,A)))
A=np.zeros((2*n,2*n),int); A[0:2,0:2]=1; A[-2:,-2:]=1
print("  two far pieces on the diagonal: ratio %.3f"%ratio_cells(A,A))
A=np.zeros((2*n,2*n),int); A[0:2,n-1:n+1]=1; A[-2:,n-1:n+1]=1
print("  two far pieces on a horizontal line: ratio %.3f"%ratio_cells(A,A))
A=stair(6); B=np.zeros((12,12),int); B[5:7,5:7]=1
print("  diamond vs small square: ratio %.3f"%ratio_cells(A,B))
print("(B) random search + annealing on n x n grids, anisotropic cells")
gbest=1e9
for n in (4,6,8):
    for same in (True,False):
        best=1e9
        for start in range(12 if n<8 else 6):
            sx=1.0; sy=1.0
            A=(rng.random((n,n))<rng.uniform(0.2,0.9)).astype(int)
            B=A if same else (rng.random((n,n))<rng.uniform(0.2,0.9)).astype(int)
            cur=ratio_cells(A,B); T=0.3
            for it in range(1500 if n<8 else 800):
                A2=A.copy(); B2=A2 if same else B.copy()
                tgt=A2 if (same or rng.random()<0.5) else B2
                i,j=rng.integers(n,size=2); tgt[i,j]^=1
                new=ratio_cells(A2,B2)
                if new<cur or rng.random()<np.exp((cur-new)/T):
                    A,B,cur=A2,B2,new
                    if cur<best: best=cur; bA,bB=A.copy(),B.copy()
                T*=0.997
        gbest=min(gbest,best)
        print("  n=%d %s: smallest ratio %.4f ; W=\n%s"%(n,"W=W'" if same else "W!=W'",best,"\n".join("     "+"".join(".#"[c] for c in row) for row in bA)))
        if not same: print("   W'=\n%s"%"\n".join("     "+"".join(".#"[c] for c in row) for row in bB))
        sys.stdout.flush()
print("smallest ratio over all grid experiments: %.4f"%gbest)
