"""Extend certified members of the flexible (5,4) types by a point with exactly three new distances.  A pattern is recorded only
when its seven values are separated by interval arithmetic and every equality holds by construction."""
import json,itertools,pickle
from multiprocessing import Pool
from flint import arb,ctx
from pat import canp
from fam34 import row,norm
E5=list(itertools.combinations(range(5),2)); ctx.prec=220
from functools import lru_cache
@lru_cache(None)
def CP(col,lab): return canp(row(col,lab))
def sq(x): return x*x
def rat(s):
    a=s.split('/'); return arb(int(a[0]))/arb(int(a[1]) if len(a)>1 else 1)
def work(a):
    idx,col,(ci,v,w)=a; err=arb(0,max(w,1e-60)*4)
    s={int(c):rat(x)+(err if int(c) else 0) for c,x in v.items()}; e={x:s[c] for x,c in zip(E5,col)}
    S=lambda i,j: arb(0) if i==j else e[(min(i,j),max(i,j))]
    X=[(S(0,i)-S(1,i)+1)/2 if i>1 else arb(i) for i in range(5)]; Y2=[S(0,i)-X[i]*X[i] if i>1 else arb(0) for i in range(5)]
    b=max(range(2,5),key=lambda i:float(Y2[i])); 
    if not Y2[b]>0: return []
    yb=Y2[b].sqrt(); Y=[arb(0) if i<2 else yb if i==b else ((S(0,i)+S(0,b)-S(i,b))/2-X[i]*X[b])/yb for i in range(5)]
    for x,c in zip(E5,col): 
        d=sq(X[x[0]]-X[x[1]])+sq(Y[x[0]]-Y[x[1]])
        if not d.overlaps(s[c]) : return []      # Gram matrix not positive semidefinite
    n2=[X[i]*X[i]+Y[i]*Y[i] for i in range(5)]
    L=[(0,2*(X[j]-X[i]),2*(Y[j]-Y[i]),n2[i]-n2[j],i) for i,j in E5]+[(1,-2*X[i],-2*Y[i],n2[i]-s[c],i,c) for i in range(5) for c in range(4)]
    eqs=[('b',i,j) for i,j in E5]+[('c',i,c) for i in range(5) for c in range(4)]
    out={}
    def lab_of(E):
        lab=[None]*5; par=list(range(5))
        def f(i): 
            while par[i]!=i: i=par[i]
            return i
        for q in E:
            if q[0]=='b': par[f(q[1])]=f(q[2])
        val={}
        for q in E:
            if q[0]=='c':
                if val.setdefault(f(q[1]),q[2])!=q[2]: return None
        r=tuple(val.get(f(i),10+f(i)) for i in range(5)); return norm(tuple(c if c<4 else c for c in r),4)
    def rec(lab,P,dim):
        if lab is None or len(set(lab)|set(range(4)))!=7: return
        ds=[sq(P[0]-X[i])+sq(P[1]-Y[i]) for i in range(5)]; vals=dict(s)
        for l,d in zip(lab,ds): vals.setdefault(l,d)
        V=list(vals.values())
        if any(x.overlaps(y) for x,y in itertools.combinations(V,2)) or any(not x>0 for x in V): return
        k=CP(tuple(col),lab); out[k]=max(dim,out.get(k,0))
    for (I,l1),(J,l2) in itertools.combinations(enumerate(L),2):
        lab=lab_of((eqs[I],eqs[J]))
        if l1[0] and l2[0]: a_,b_,c_=l1[1]-l2[1],l1[2]-l2[2],l1[3]-l2[3]; cir=l1
        elif l2[0]: a_,b_,c_=l1[1:4]; cir=l2
        else: cir=None
        if cir is None:
            det=l1[1]*l2[2]-l1[2]*l2[1]
            if det.contains(0):
                if (l1[1]*l2[3]-l1[3]*l2[1]).contains(0) and (l1[2]*l2[3]-l1[3]*l2[2]).contains(0):
                    nn=sq(l1[1])+sq(l1[2]); t=arb(17)/29
                    rec(lab,(-l1[1]*l1[3]/nn-l1[2]*t,-l1[2]*l1[3]/nn+l1[1]*t),2)   # coinciding bisectors (to be confirmed exactly)
                continue
            rec(lab,((l1[2]*l2[3]-l1[3]*l2[2])/det,(l1[3]*l2[1]-l1[1]*l2[3])/det),1)
        else:
            nn=a_*a_+b_*b_
            if nn.contains(0): continue
            i,c=cir[4],cir[5]; t=-(a_*X[i]+b_*Y[i]+c_)/nn; q=(s[c]-t*t*nn)/nn
            if not q>0: continue
            r=q.sqrt()
            for g in (1,-1): rec(lab,(X[i]+t*a_-g*r*b_,Y[i]+t*b_+g*r*a_),1)
    return [(k,d,idx,ci) for k,d in out.items()]
if __name__=='__main__':
    R=json.load(open('flexbase.json')); T=[(r[0],r[1],p) for r in R for p in r[3]]
    hits={}; n=0
    with Pool(4) as p:
        for t,o in zip(T,p.imap(work,T,chunksize=8)):
            n+=bool(o)
            for k,d,i,c in o: hits.setdefault(k,{}); hits[k][(i,c,d)]=hits[k].get((i,c,d),0)+1
    P=set(map(tuple,json.load(open('flex_pats.json'))))
    print('bases',len(T),'used',n,'patterns hit',len(hits),'of',len(P),'outside',len(set(hits)-P),'two-dim',sum(any(x[2]==2 for x in h) for h in hits.values()))
    print('hit once or twice',sum(sum(h.values())<=2 for h in hits.values()))
    pickle.dump(hits,open('flexhits.pkl','wb')); json.dump(sorted(map(list,P-set(hits))),open('flex_left.json','w'))
