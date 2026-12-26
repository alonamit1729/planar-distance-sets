"""All one-point extensions of the rigid five-point sets with D distances (D=3,4) to six points with at most 7 distances.
Exact: K=Q[t]/m, point (x,u) stands for (x, u*sqrt(w)); a new point lies in K(sqrt Delta).  Equalities are decided in K."""
import json,sys,itertools,pickle
from multiprocessing import Pool
from flint import fmpq_poly,fmpq,arb,ctx,fmpq_mat
import mpmath as mp
D=int(sys.argv[1]); B=json.load(open(f'base5{D}.json'))
E5=list(itertools.combinations(range(5),2)); PREC=400
def q(s):
    a=s.split('/'); return fmpq(int(a[0]),int(a[1]) if len(a)>1 else 1)
class Field:
    def __init__(F,m,root):
        F.m=fmpq_poly(m); F.n=len(m)-1; ctx.prec=PREC; mp.mp.prec=PREC+60
        r=mp.mpf(root)
        c=[mp.mpf(a) for a in m[::-1]]
        for _ in range(12):
            f,df=mp.polyval(c,r,derivative=1); r-=f/df
        ctx.prec=3*PREC
        eps=arb(2)**(-PREC-10); mid=arb(mp.nstr(r,140)).mid()
        lo,hi=mid-eps,mid+eps
        ev=lambda x: sum((arb(a)*x**i for i,a in enumerate(m)),arb(0))
        lo,hi=mid-eps,mid+eps
        assert (ev(lo).mid()>0)!=(ev(hi).mid()>0) and abs(ev(lo))>0 and abs(ev(hi))>0
        # the isolating interval holds one root: derivative nonzero on it
        ctx.prec=PREC; F.r=lo.union(hi); assert not sum((arb(i*a)*F.r**(i-1) for i,a in enumerate(m) if i),arb(0)).contains(0)
        F.pw=[arb(1)]
        for i in range(F.n): F.pw.append(F.pw[-1]*F.r)
    def mul(F,a,b): return a*b%F.m
    def inv(F,a): 
        g,s,t=a.xgcd(F.m); assert g.degree()==0; return s*(1/g[0])%F.m
    def num(F,a):
        s=arb(0)
        for i,c in enumerate(a.coeffs()):
            if c!=0: s+=arb(c)*F.pw[i]
        return s
def work(k):
    b=B[k]; F=Field(b['m'],b['root']); Z=fmpq_poly([0]); O=fmpq_poly([1])
    mk=lambda c: fmpq_poly([q(s) for s in c])
    w=mk(b['w']); X=[Z,O]+[mk(c) for c in b['x']]; U=[Z,Z]+[mk(c) for c in b['u']]
    M=F.mul; wi=F.inv(w); assert F.num(w)>0
    sq=lambda x,u:(M(x,x)+M(w,M(u,u)))%F.m
    n2=[sq(X[i],U[i]) for i in range(5)]
    old={}
    for e,(i,j) in enumerate(E5): old[b['col'][e]]=sq(X[i]-X[j],U[i]-U[j])
    assert len(old)==D; oldc=sorted(old); on={c:F.num(old[c]) for c in oldc}
    loci=[('b',i,j,0,2*(X[j]-X[i]),2*M(w,U[j]-U[i]),n2[i]-n2[j]) for i,j in E5]   # a x+b u+e=0 <=> |P-pi|=|P-pj|
    loci+=[('c',i,c,1,-2*X[i],-2*M(w,U[i]),n2[i]-old[c]) for i in range(5) for c in oldc]
    npts=[(F.num(X[i]),F.num(U[i])) for i in range(5)]
    sols=[]; lines=[]; stats=dict(tangent=0,noreal=0,basept=0,low={})
    def classify(A,Bv,Dl,sgn):
        """squared distances al+be*sqrt(Dl) to the five points -> class labels, exact"""
        x0,u0=A; xt,ut=Bv; ds=[]
        sD=F.num(Dl).sqrt() if Dl!=0 else arb(0)
        for i in range(5):
            al=(sq(x0-X[i],u0-U[i])+M(Dl,sq(xt,ut)))%F.m
            be=2*(M(x0-X[i],xt)+M(w,M(u0-U[i],ut)))%F.m
            be=be*sgn
            ds.append((al,be,F.num(al)+F.num(be)*sD))
        def eq(d,al2,be2,n):
            z=d[2]-n
            if not z.contains(0): return False
            a=d[0]-al2; bb=d[1]-be2
            if a==0 and (bb==0 or Dl==0): return True
            if (M(a,a)-M(M(bb,bb),Dl))%F.m!=0: raise ArithmeticError('undecided: distinct but close')
            assert not (F.num(a)-F.num(bb)*sD).contains(0); return True
        if any(eq(d,Z,Z,arb(0)) for d in ds): return None
        lab=[]; new=[]
        for d in ds:
            for c in oldc:
                if eq(d,old[c],Z,on[c]): lab.append(c); break
            else:
                for t,dd in enumerate(new):
                    if eq(d,dd[0],dd[1],dd[2]): lab.append(D+t); break
                else: lab.append(D+len(new)); new.append(d)
        return tuple(lab),[d[2] for d in ds],(F.num(x0)+F.num(xt)*sD*sgn, F.num(u0)+F.num(ut)*sD*sgn)
    seen={}
    par=set()
    for (I,L1),(J,L2) in itertools.combinations(enumerate(loci),2):
        if L1[3] and L2[3]: a,bb,e=L1[4]-L2[4],L1[5]-L2[5],L1[6]-L2[6]; circ=L1
        elif L2[3]: a,bb,e=L1[4],L1[5],L1[6]; circ=L2
        else: circ=None
        res=[]
        if circ is None:
            det=(M(L1[4],L2[5])-M(L1[5],L2[4]))%F.m
            if det==0:
                if (M(L1[4],L2[6])-M(L1[6],L2[4]))%F.m==0 and (M(L1[5],L2[6])-M(L1[6],L2[5]))%F.m==0: lines.append((I,J))
                continue
            di=F.inv(det)
            x=M((M(L1[5],L2[6])-M(L1[6],L2[5]))%F.m,di); u=M((M(L1[6],L2[4])-M(L1[4],L2[6]))%F.m,di)
            res=[classify((x,u),(Z,Z),Z,1)]
        else:
            if a==0 and bb==0: continue     # concentric circles
            i,c=circ[1],circ[2]
            NN=(M(a,a)+M(M(bb,bb),wi))%F.m; ni=F.inv(NN)
            t=M(-(M(a,X[i])+M(bb,U[i])+e)%F.m,ni)
            A=((X[i]+M(t,a))%F.m,(U[i]+M(t,M(bb,wi)))%F.m)
            T=(bb,-a)
            Dl=M((old[c]-M(M(t,t),NN))%F.m,F.inv(sq(*T)))
            if Dl==0: stats['tangent']+=1; res=[classify(A,(Z,Z),Z,1)]
            else:
                nd=F.num(Dl); assert not nd.contains(0)
                if nd<0: stats['noreal']+=1; continue
                res=[classify(A,T,Dl,1),classify(A,T,Dl,-1)]
        for r in res:
            if r is None: stats['basept']+=1; continue
            lab,ds,(px,pu)=r
            if len({l for l in lab if l>=D})>3: raise AssertionError
            for (px2,pu2) in seen.setdefault(lab,[]):
                if (px-px2).contains(0) and (pu-pu2).contains(0): break
            else:
                seen[lab].append((px,pu))
                sols.append((lab,[d.str(70,radius=False) for d in ds],Dl_deg(F,None if circ is None else Dl)))
    # points of one coincidence only (curves)
    stats['old']={c:on[c].str(70,radius=False) for c in oldc}; return k,sols,lines,stats
def Dl_deg(F,Dl): return F.n if Dl is None or Dl==0 else 2*F.n
def run():
    with Pool(4) as p: R=sorted(p.imap_unordered(work,range(len(B)),chunksize=1))
    pickle.dump(R,open(f'ext5{D}.pkl','wb'))
    from collections import Counter
    c=Counter()
    for k,s,l,st in R:
        for lab,ds,_ in s: c[D+len({x for x in lab if x>=D})]+=1
    print('points by number of distances',sorted(c.items()),'coinciding bisectors',sum(len(r[2]) for r in R),
      'tangent',sum(r[3]['tangent'] for r in R))
if __name__=='__main__': run()
