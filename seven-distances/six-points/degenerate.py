"""For every component of the positive-dimensional patterns listed: is it degenerate set-theoretically, i.e. does
V(P + f) have the dimension and degree of V(P) for one of the 27 factors f? (curves7.degenerate tests ideal membership,
which misses non-reduced components.)"""
import sys,os,json,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sympy as sp
from curves6 import ms,gb,ex,dimdeg,saturate,minors,S,SN
from curves7 import FACS
sh,ns,fn=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; fo=open(f'degenerate_{sh}.jsonl','a')
for k,l in enumerate(open(fn)):
    if k%ns!=sh: continue
    p=l.split()[0]; col=tuple(map(int,p)); rng=random.Random(str(col)); cur=gb(ms(SN,minors(col),['-g','2'])); out=[]
    try:
        while True:
            d,m=dimdeg(cur)
            if d<=0: break
            A=[[rng.randint(1,30) for _ in S] for _ in range(d+1)]; Y=sp.symbols(f'y0:{d+1}')
            E=gb(ms(SN+[str(y) for y in Y],cur+[ex(Y[k]-sum(a*s for a,s in zip(A[k],S))) for k in range(d+1)],['-e','6','-g','2']))
            f=sp.Integer(0)
            for g in E: f=sp.gcd(f,sp.sympify(g.replace('^','**')))
            fac=sp.factor_list(f)[1]; Ydef=[(Y[k],sum(a*s for a,s in zip(A[k],S))) for k in range(d+1)]; F=sp.Mul(*[g for g,e in fac])
            for g,e in fac:
                Pg=saturate(cur,sp.expand(sp.cancel(F/g)),Ydef,[g]); dd=dimdeg(Pg)
                bad=[q for q in FACS if dimdeg(Pg+[q])==dd]
                out.append([d,sp.Poly(g,*Y).total_degree(),bad[:1]])
            cur=saturate(cur,sp.expand(F),Ydef)
            if cur==['1']: break
    except Exception as e: out=repr(e)[:200]
    fo.write(json.dumps([p,out])+'\n'); fo.flush()
