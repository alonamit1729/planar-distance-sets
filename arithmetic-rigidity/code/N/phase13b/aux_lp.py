# N phase 13b: auxiliary-polynomial lower bounds for sum_j a_j over the lattice Lambda (all sign patterns)
# and its sublattice Lambda_+ (u positive at all Lorentzian embeddings), F totally real, s=0.
# For t=u+1/u in O_F and P in Z[x] with P(t)!=0: prod_{Eucl}|P(t_i)| * prod_{Lor}|P(t_j)| >= 1.
# If  arcosh(|x|/2) - sum_i c_i log|P_i(x)| >= m  on the Lorentzian range and  sum_i c_i log|P_i(y)| <= M on [-2,2],
# then sum_j a_j >= l*m - e*M =: S.   LP over (c, m, M) on a grid; then re-verified on a 20x finer grid.
import numpy as np, itertools, math, sys
from scipy.optimize import linprog
_cache={}
def polys(maxdeg, R, plus):
    key=(maxdeg,R,plus)
    if key in _cache: return _cache[key]
    lo=-0.5 if plus else -R
    out=[]
    for c in range(-R,R+1):
        if lo<=-c<=R: out.append((np.array([1.,c]),np.array([-float(c)])))
    for a in range(-2*R,2*R+1):
        for b in range(-R*R,R*R+1):
            if a*a-4*b<=0: continue
            p=np.array([1.,a,b]); r=np.sort(np.roots(p).real)
            if r[0]<lo or r[-1]>R: continue
            if abs(round(r[0])-r[0])<1e-9: continue
            out.append((p,r))
    if maxdeg>=3:
        Rc=5
        a,b,c=np.meshgrid(np.arange(-3*Rc,3*Rc+1),np.arange(-3*Rc*Rc,3*Rc*Rc+1),np.arange(-Rc**3,Rc**3+1),indexing="ij")
        a=a.ravel().astype(float);b=b.ravel().astype(float);c=c.ravel().astype(float)
        D=18*a*b*c-4*a**3*c+a*a*b*b-4*b**3-27*c*c
        # all roots in [lo2,Rc]: sign conditions at the ends
        lo2=max(lo,-Rc)
        ok=(D>0)&((Rc**3+a*Rc*Rc+b*Rc+c)>0)&((lo2**3+a*lo2*lo2+b*lo2+c)<0)&(-a/3<Rc)&(-a/3>lo2)
        for A,B,C in zip(a[ok],b[ok],c[ok]):
            p=np.array([1.,A,B,C]); r=np.roots(p)
            if np.max(np.abs(r.imag))>1e-9: continue
            r=np.sort(r.real)
            if r[0]<lo2 or r[-1]>Rc: continue
            if any(abs(np.polyval(p,k))<1e-9 for k in range(-Rc-1,Rc+2)): continue
            out.append((p,r))
    _cache[key]=out
    return out
def allowed(r, e, l):
    # exclude P that could vanish at t: t has degree g=e+l (or g/2 if e=2, l even) with e' conj in (-2,2), rest |.|>2
    d=len(r); g=e+l
    if e==1: return d<g
    if d==g: return False
    if l%2==0 and d==g//2:
        ins=sum(1 for x in r if abs(x)<2)
        return ins!=1
    return True
def solve(e,l,plus,maxdeg=3,R=7):
    P=[(p,r) for (p,r) in polys(maxdeg,R,plus) if allowed(r,e,l)]
    xs=np.concatenate([2+np.logspace(-6,0,500), np.linspace(3,60,700)])
    if not plus: xs=np.concatenate([xs,-xs])
    ys=np.linspace(-2,2,301)
    L=lambda z: np.array([np.log(np.maximum(np.abs(np.polyval(p,z)),1e-300)) for p,_ in P]).T
    Lx,Ly=L(xs),L(ys); n=len(P)
    # variables c (n), m, M ; maximize l*m - e*M
    A=np.vstack([np.hstack([Lx, np.ones((len(xs),1)), np.zeros((len(xs),1))]),
                 np.hstack([Ly, np.zeros((len(ys),1)), -np.ones((len(ys),1))]),
                 np.hstack([np.array([[len(p)-1 for p,_ in P]],dtype=float), [[0,0]]])])
    b=np.concatenate([np.arccosh(np.abs(xs)/2), np.zeros(len(ys)), [1.0]])
    c=np.concatenate([np.zeros(n),[-l, e]])
    res=linprog(c,A_ub=A,b_ub=b,bounds=[(0,None)]*n+[(None,None),(0,None)],method="highs")
    cs=res.x[:n]; keep=[i for i in range(n) if cs[i]>1e-7]
    # verification on a fine grid with rounded coefficients
    cr={i: math.floor(cs[i]*1e5)/1e5 for i in keep}
    xf=np.concatenate([2+np.logspace(-12,0,40000), np.linspace(3,400,400000)])
    if not plus: xf=np.concatenate([xf,-xf])
    yf=np.linspace(-2,2,200001)
    f=lambda z: sum(cr[i]*np.log(np.maximum(np.abs(np.polyval(P[i][0],z)),1e-300)) for i in keep)
    m=float(np.min(np.arccosh(np.abs(xf)/2)-f(xf))); M=float(max(0,np.max(f(yf))))
    degsum=sum(cr[i]*(len(P[i][0])-1) for i in keep)
    return m-1e-4, M+1e-4, l*(m-1e-4)-e*(M+1e-4), degsum, [(list(map(int,P[i][0])),cr[i]) for i in keep]
if __name__=="__main__":
    TH=(0.9467, 0.6127)
    e=int(sys.argv[1]); ls=[int(v) for v in sys.argv[2].split(",")]
    for l in ls:
            Sold=l*math.asinh(0.5*2**(-e/l))
            ma,Ma,Sa,da,Pa=solve(e,l,False)
            mp,Mp,Sp,dp,Pp=solve(e,l,True)
            pref=(1/math.pi)*(8/math.pi)**e*2.0**(-l)*0.5*(6/math.pi)**(e+l)
            Bold=pref*Sold**l/math.factorial(l)
            R=max(Sold,Sa)**l/math.factorial(l); Rp=2*(Sp/2)**l/math.factorial(l)
            Bnew=pref*max(R,Rp)
            print(f"{e} {l:2d} | S_old={Sold:.4f} S_all={Sa:.4f} S_plus={Sp:.4f} | B_old={Bold:.4f} B_new={Bnew:.4f} (all:{pref*R:.4f} plus:{pref*Rp:.4f}) | {Bnew>=TH[0]} {Bnew>=TH[1]}")
            print(f"      all : m={ma:.5f} M={Ma:.5f} degsum={da:.4f} {Pa}")
            print(f"      plus: m={mp:.5f} M={Mp:.5f} degsum={dp:.4f} {Pp}")
            sys.stdout.flush()
