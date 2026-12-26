"""Does a curve component carry any real configuration? Rigorous sweep: let l be a generic linear form. Breakpoints are the
real points of the component where (a) the Jacobian of 5 random combinations of its equations together with grad l has
rank < 6 (critical points of l and singular points), (b) a factor s_c, s_c - 1, s_a - s_b vanishes, (c) the Gram matrix has
rank <= 1. Between consecutive breakpoint values of l (and beyond the extreme ones) each real arc is a graph over l on
which PSD-ness and non-degeneracy do not change, so one slice per interval, at its midpoint, meets every such arc.
The component carries a real configuration iff some slice point is PSD (points with a zero or repeated value are dropped)."""
import sys,os,json,random
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import sympy as sp, mpmath as mp
from fractions import Fraction
from curves6 import ms,gb,ex,dimdeg,saturate,minors,gram2,parse_real,psd,sing,realpts,S,SN
from curves7 import FACS
mp.mp.dps=50
def allreal(G):
    r=parse_real(ms(SN,G,['-p','128'],1800))
    if isinstance(r,str): return r
    return [[mp.mpf(Fraction(a+b).numerator)/(2*Fraction(a+b).denominator) for a,b in q] for q in r]
def check(col,Pg,rng):
    a=[rng.randint(-9,9) for _ in range(6)]; L=sum(x*s for x,s in zip(a,S))
    comb=['+'.join(f'({rng.randint(-50,50)})*({g})' for g in Pg) for _ in range(5)]
    l=sing('ring r=0,('+','.join(SN)+'),dp; ideal q='+','.join(comb)+'; matrix J=jacob(q); matrix M[6][6]; int i,j; for(i=1;i<=5;i++){for(j=1;j<=6;j++){M[i,j]=J[i,j];}} '
           +' '.join(f'M[6,{j+1}]={a[j]};' for j in range(6))+' print(det(M)); quit;',timeout=1800)
    det=l[0].replace(' ','')
    systems=[Pg+[det]]+[Pg+[f] for f in FACS]+[Pg+gram2(col)]
    vals=[]
    for G in systems:
        r=allreal(G)
        if isinstance(r,str):
            if r=='empty': continue
            return {'status':'breakpoints '+r}
        vals+=[sum(x*y for x,y in zip(a,v)) for v in r]
    vals=sorted(set(vals)); cuts=[vals[0]-1,vals[-1]+1]+[(x+y)/2 for x,y in zip(vals,vals[1:])] if vals else [mp.mpf(0)]
    found=0
    for c in cuts:
        cq=Fraction(mp.nstr(c,30)); r=realpts(Pg+[ex(cq.denominator*L-cq.numerator)],1800)
        if isinstance(r,str) and r!='empty': return {'status':'slice '+r}
        for v in (r if isinstance(r,list) else []):
            if psd(col,v): found+=1
    return {'status':'ok','breakpoints':len(vals),'slices':len(cuts),'psd_points':found}
sh,ns,fn=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]; fo=open(f'realcheck_{sh}.jsonl','a')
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
                if any(dimdeg(Pg+[q])==dd for q in FACS): out.append([d,sp.Poly(g,*Y).total_degree(),'degenerate']); continue
                if d!=1: out.append([d,sp.Poly(g,*Y).total_degree(),'not a curve']); continue
                out.append([d,sp.Poly(g,*Y).total_degree(),check(col,Pg,rng)])
            cur=saturate(cur,sp.expand(F),Ydef)
            if cur==['1']: break
    except Exception as e: out=repr(e)[:200]
    fo.write(json.dumps([p,out])+'\n'); fo.flush()
