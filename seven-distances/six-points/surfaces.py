"""Isolated real points on the 2-dimensional components X (surfaces).

X projects generically and birationally onto a surface g(y) = 0, y = A s in 3-space. If g is smooth at pi(p), then pi is
a local isomorphism at p (finite and birational onto a normal surface), so Sing(X) lies in C = X n {grad g(A s) = 0}.
An isolated real point p of X lies in Sing(X), hence in C, and must be isolated in C_R (C lies in X). Project C to a plane,
z = B s: image curve h(z) = 0. A point of C_R that is not isolated in C_R ... conversely an isolated point of C_R is either
a singular point of C (then h is singular at its image) or a 0-dimensional component of C (then its image is an isolated
point of the elimination ideal). So the candidates are the points of C over Sing(h) and over V(elim : h^oo); each real,
PSD, non-degenerate one is tested for isolation by slicing X with two hyperplanes, and C with one, near it."""
import sys,os,json,random
import curves7 as C7, sympy as sp, mpmath as mp
from fractions import Fraction
from curves6 import ms,gb,ex,dimdeg,saturate,realpts,minors,psd,sing,parse_real,S,SN
mp.mp.dps=60
def components(G,rng):
    """the 2-dim components (ideal, g, Ydef) of V(G), by the projection of curves7"""
    cur=G
    while True:
        d,m=dimdeg(cur)
        if d<=0: return
        A=[[rng.randint(1,30) for _ in S] for _ in range(d+1)]; Y=sp.symbols(f'y0:{d+1}')
        E=gb(ms(SN+[str(y) for y in Y],cur+[ex(Y[k]-sum(a*s for a,s in zip(A[k],S))) for k in range(d+1)],['-e','6','-g','2']))
        f=sp.Integer(0)
        for g in E: f=sp.gcd(f,sp.sympify(g.replace('^','**')))
        fac=sp.factor_list(f)[1]; Ydef=[(Y[k],sum(a*s for a,s in zip(A[k],S))) for k in range(d+1)]; F=sp.Mul(*[g for g,e in fac])
        if d==2:
            for g,e in fac: yield saturate(cur,sp.expand(sp.cancel(F/g)),Ydef,[g]),g,Ydef
        if d<2: return
        cur=saturate(cur,sp.expand(F),Ydef)
        if cur==['1']: return
def lin_through(v,rng,off):
    a=[rng.randint(-9,9) for _ in range(6)]; c=sum(x*y for x,y in zip(a,v))+off
    cq=Fraction(mp.nstr(c,50)); return ex(sum(cq.denominator*x*s for x,s in zip(a,S))-cq.numerator)
def dist(P,L,v):
    r=realpts(P+L,600)
    if not isinstance(r,list) or not r: return mp.inf
    return min(mp.sqrt(sum((x-y)**2 for x,y in zip(w,v))) for w in r)
def run(col):
    rng=random.Random('deep4'+str(col)); out=[]
    for Pg,g,Ydef in components(gb(ms(SN,minors(col),['-g','2'])),rng):
        if Pg==['1'] or C7.degenerate(Pg): continue
        Y=[y for y,_ in Ydef]; sub={y:e for y,e in Ydef}
        # a second generic projection: Sing(X) lies in both C's, the double-point curves of the two projections differ
        extra=[]
        for _ in range(int(os.environ.get('NPROJ','2'))-1):   # further generic projections: Sing(X) lies in every C
            A2=[[rng.randint(1,30) for _ in S] for _ in range(3)]; Y2=sp.symbols('u0:3')
            E2=gb(ms(SN+[str(y) for y in Y2],Pg+[ex(Y2[k]-sum(a*s for a,s in zip(A2[k],S))) for k in range(3)],['-e','6','-g','2'],3600))
            g2=sp.Integer(0)
            for e2 in E2: g2=sp.gcd(g2,sp.sympify(e2.replace('^','**')))
            sub2_={Y2[k]:sum(a*s for a,s in zip(A2[k],S)) for k in range(3)}
            extra+=[ex(sp.diff(g2,y).subs(sub2_)) for y in Y2]
        Cid=gb(ms(SN,Pg+[ex(sp.diff(g,y).subs(sub)) for y in Y]+extra,['-g','2'],3600))
        rec={'deg':sp.Poly(g,*Y).total_degree(),'cand':[]}
        if Cid==['1']: rec['C']='empty'; out.append(rec); continue
        dC=dimdeg(Cid)[0]; rec['dimC']=dC
        if dC>0:
            B=[[rng.randint(1,30) for _ in S] for _ in range(2)]; Z=sp.symbols('z0:2')
            Bs=[sum(b*s for b,s in zip(B[k],S)) for k in range(2)]
            E=gb(ms(SN+['z0','z1'],Cid+[ex(Z[k]-Bs[k]) for k in range(2)],['-e','6','-g','2'],3600))
            Z=['z0','z1']; zdef=[ex(sp.Symbol(Z[k])-Bs[k]) for k in range(2)]
            l=sing('ring r=0,(z0,z1),dp; ideal e='+','.join(E)+'; poly h=e[1]; int i; for(i=2;i<=size(e);i++){h=gcd(h,e[i]);} '
                   'ideal f=factorize(h,1); poly hr=1; for(i=1;i<=size(f);i++){hr=hr*f[i];} print(hr); print(diff(hr,z0)); print(diff(hr,z1)); quit;',timeout=1800)
            hr,h0,h1=[x.replace(' ','') for x in l[:3]]
            Q=gb(ms(['w','z0','z1'],E+[ex(sp.Symbol('w')*sp.sympify(hr.replace('^','**'))-1)],['-e','1','-g','2'],1800))
            L=[(SN+Z,Cid+zdef+[hr,h0,h1])]
            if Q and Q!=['1']: L.append((SN+Z,Cid+zdef+Q))
        if dC==0: L=[(SN,Cid)]
        pts=[]
        for V,I in L:
            r=parse_real(ms(V,I,['-p','200'],1800))
            if isinstance(r,str): rec.setdefault('flags',[]).append('candidates '+r); continue
            for q in r:
                v=[mp.mpf(Fraction(a+b).numerator)/(2*Fraction(a+b).denominator) for a,b in q][:6]
                vals=[mp.mpf(1)]+v
                if min(abs(x) for x in vals)<mp.mpf(10)**-30 or min(abs(x-y) for x,y in __import__('itertools').combinations(vals,2))<mp.mpf(10)**-30: continue
                pts.append(v)
        for v in pts:
            if not psd(col,v): continue
            ds=[dist(Pg,[lin_through(v,rng,mp.mpf('1e-9')),lin_through(v,rng,0)],v) for _ in range(3)]
            if dC>0: ds+=[dist(Cid,[lin_through(v,rng,mp.mpf('1e-9'))],v) for _ in range(2)]
            rec['cand'].append([[mp.nstr(x,20) for x in v],float(min(ds))])
        out.append(rec)
    return out
# usage: python3 surfaces.py SHARD NSHARDS PATTERNFILE  -> surfaces_<SHARD>.jsonl: [pattern, per surface {deg, dimC, cand:
#        [[point, distance to the nearest real point found near it]]}, seconds]. A distance of about 1e-9 or less shows a
#        real sheet or branch through the candidate (not isolated). A large distance proves nothing (the slices can miss a
#        thin real region) and is checked separately (see README).
if __name__=='__main__':
    sh,ns,fn=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
    import os; done={json.loads(l)[0] for l in open(f'surfaces_{sh}.jsonl')} if os.path.exists(f'surfaces_{sh}.jsonl') else set()
    fo=open(f'surfaces_{sh}.jsonl','a')
    for k,l in enumerate(open(fn)):
        if k%ns!=sh: continue
        p=l.split()[0]; t=__import__('time').time()
        if p in done: continue
        try: res=run(tuple(map(int,p)))
        except Exception as e: res='error '+repr(e)[:300]
        fo.write(json.dumps([p,res,round(__import__('time').time()-t,1)])+'\n'); fo.flush()
