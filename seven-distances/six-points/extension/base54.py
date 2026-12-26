"""Exact coordinates of the 468 rigid five-point four-distance sets (and the 34 with three distances).
Each: field K=Q[t]/m, real root, points (x_i,u_i), y=u*sqrt(w), w in K.  Every equality of the pattern is verified in K."""
import json,sys,itertools
from multiprocessing import Pool
import mpmath as mp
from cypari import pari
from flint import fmpq_poly, fmpq
T='../../../../affinemess-website/tools/fixed-distances/cells/'
D=int(sys.argv[1]); SRC=json.load(open(T+f'rigid_5_{D}.json'))
E5=list(itertools.combinations(range(5),2))
def pattern(P):
    d=sorted((( P[i][0]-P[j][0])**2+(P[i][1]-P[j][1])**2,(i,j)) for i,j in E5)
    col={};c=0
    for k,(v,e) in enumerate(d):
        if k and v-d[k-1][0]>1e-7*d[-1][0]: c+=1
        col[e]=c
    return col
def refine(P,col,dps=450,sing=False):
    # Gauss-Newton on coordinates, p0=(0,0), p1=(1,0) fixed
    nc=max(col.values())+1; rep={}
    for e in E5: rep.setdefault(col[e],e)
    eqs=[(e,rep[col[e]]) for e in E5 if e!=rep[col[e]]]
    (a,b),(c,d)=P[0],P[1]; z=complex(c-a,d-b)
    v=[ (complex(p[0]-a,p[1]-b)/z) for p in P]
    x=[t for q in v[2:] for t in (q.real,q.imag)]
    prec=15; X=[mp.mpf(t) for t in x]
    it=0
    while it<(4000 if sing else 14):
        it+=1; mp.mp.dps=4*dps if sing else min(dps+30,30*2**it)
        Q=[(mp.mpf(0),mp.mpf(0)),(mp.mpf(1),mp.mpf(0))]+[(X[2*i],X[2*i+1]) for i in range(3)]
        def dd(e): i,j=e; return (Q[i][0]-Q[j][0])**2+(Q[i][1]-Q[j][1])**2
        F=mp.matrix([dd(e)-dd(f) for e,f in eqs]); J=mp.zeros(len(eqs),6)
        for r,(e,f) in enumerate(eqs):
            for (i,j),s in ((e,1),(f,-1)):
                for k in (0,1):
                    g=2*(Q[i][k]-Q[j][k])*s
                    if i>1: J[r,2*(i-2)+k]+=g
                    if j>1: J[r,2*(j-2)+k]-=g
        try: dx=mp.lu_solve(J.T*J,-(J.T*F))
        except ZeroDivisionError: return None
        X=[X[i]+dx[i] for i in range(6)]
        if (sing or mp.mp.dps>=dps+30) and mp.norm(dx)<mp.mpf(10)**(-dps): 
            return [(mp.mpf(0),mp.mpf(0)),(mp.mpf(1),mp.mpf(0))]+[(X[2*i],X[2*i+1]) for i in range(3)]
    return None
def tofl(p,deg):  # pari poly in x -> fmpq_poly
    return fmpq_poly([fmpq(int(pari(p).polcoef(k).numerator()),int(pari(p).polcoef(k).denominator())) for k in range(deg+1)])
def work(k):
    r=work1(k,450)
    if isinstance(r[1],str) and r[1]!='norefine': r=work1(k,1500)
    if r[1]=='norefine': r=work1(k,450,True)
    return r
def refine_sing(P,col,dps):
    # linear convergence at a degenerate root: iterate at 4*dps digits
    return refine(P,col,dps,True)
def work1(k,DPS,sing=False):
    P=SRC[k]['pts']; col=pattern(P); Q=refine(P,col,DPS,sing)
    if Q is None: return k,'norefine'
    PR=DPS-20; pari.set_real_precision(PR); pari.allocatemem(2*10**9) if DPS>1000 else None
    b=next(i for i in range(2,5) if abs(Q[i][1])>1e-9)
    w=Q[b][1]**2; xs=[q[0] for q in Q]; us=[q[1]/Q[b][1] for q in Q]
    vals=[w]+xs[2:]+us[2:]
    S=lambda v: pari(mp.nstr(v,PR,min_fixed=-10**9,max_fixed=10**9))
    alphas=[w+xs[2]+4*xs[3]+11*xs[4]+us[2]-us[3]*3+7*us[4]]
    a=alphas[0]
    for deg in (1,2,3,4,6,8,12,16,20,24,32):
        m=pari.algdep(S(a),deg)
        if m.poldegree()<1: continue
        f=[g for g in m.factor()[0] if abs(mp.polyval([mp.mpf(str(c)) for c in g.Vec()],a))<mp.mpf(10)**-(DPS*2//3)]
        ht=max(len(str(c)) for c in m.Vec())
        if f and ht*(deg+1)<DPS*2//3: m=f[0]; break
    else: return k,'nominpoly'
    n=int(m.poldegree())
    # reduce the polynomial, find new root
    if n>1:
        r=pari.polredbest(m,1); m2=r[0]; 
        roots=[z for z in pari.polrootsreal(m2)]
    else: m2=pari('x'); roots=[pari(0)]
    out=None
    for z in roots:
        zz=mp.mpf(str(z).replace(' E','e')); mc=[mp.mpf(int(m2.polcoef(i))) for i in range(int(m2.poldegree()),-1,-1)]
        for _ in range(8):
            f,df=mp.polyval(mc,zz,derivative=1); zz-=f/df
        zp=[S(zz**i) for i in range(n)]
        ok=[]
        for v in vals:
            basis=[S(v)]+zp
            L=pari.lindep(basis)
            if L[0]==0 or max(len(str(c)) for c in L)*(n+1)>DPS*3//4: ok=None; break
            ok.append([str(-L[i+1]/L[0]) for i in range(n)])
        if ok: out=(mp.nstr(zz,60),ok); break
    if out is None: return k,'noexpr'
    M=fmpq_poly([fmpq(int(m2.polcoef(i))) for i in range(int(m2.poldegree())+1)])
    el=[fmpq_poly([fmpq(*map(int,(c.split('/')+['1'])[:2])) for c in e]) for e in out[1]]
    W=el[0]; X=[fmpq_poly([0]),fmpq_poly([1])]+el[1:4]; U=[fmpq_poly([0]),fmpq_poly([0])]+el[4:]
    d2={(i,j):((X[i]-X[j])**2+W*(U[i]-U[j])**2)%M for i,j in E5}
    cl={}
    for e in E5: cl.setdefault(col[e],set()).add(str(d2[e]))
    good=all(len(s)==1 for s in cl.values()) and len(set.union(*cl.values()))==D and pari(m2).polisirreducible()
    return k,dict(k=k,exact=bool(good),deg=int(m2.poldegree()),m=[int(m2.polcoef(i)) for i in range(int(m2.poldegree())+1)],root=out[0],w=out[1][0],x=out[1][1:4],u=out[1][4:],
        col=[col[e] for e in E5],pts=[[mp.nstr(c,40) for c in q] for q in Q])
if __name__=='__main__':
    with Pool(4) as p: R=p.map(work,range(len(SRC)),chunksize=4)
    from collections import Counter
    print(Counter(r[1] if isinstance(r[1],str) else ('exact',r[1]['exact'],r[1]['deg']) for r in R)); print([r for r in R if isinstance(r[1],str)][:20])
    json.dump([r[1] for r in R],open(f'base5{D}.json','w'))
