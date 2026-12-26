"""Positive-dimensional patterns by generic projection (no primary decomposition).
J = closure of the non-degenerate solutions (msolve elimination of the split Rabinowitsch variables).  If dim J = d >= 1,
project generically to d+1 coordinates y = A s: the top-dimensional components of V(J) map to the irreducible factors g of
f = gcd(elimination ideal).  Component ideal P_g = (J + g(As)) : ((f/g)(As))^oo.  Then J := J : f(As)^oo and repeat, down
to dimension 0 (isolated points = rigid configurations).  Per component: real PSD points on random slices, real points of
its singular locus (Jacobian minors of P_g) and where the Gram rank drops to 1 - the only places where a configuration
could be isolated on a family.  usage: curves6.py SHARD NSHARDS SECONDS PATTERNFILE OUT
(PATTERNFILE: one pattern per line, as in solve6.py; needs msolve and Singular)"""
import sys,os,time,json,itertools,subprocess,random
import sympy as sp, mpmath as mp
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import solve6
from solve6 import minors, HALF, parse_real, psd, S, E6
mp.mp.dps=40
SN=[str(s) for s in S]; TMP=os.environ.get('TMPDIR','/tmp'); PID=os.getpid()
MSTIME=int(os.environ.get('CURVES_TIMEOUT','300'))   # seconds for each msolve call
def ms(V,P,args,timeout=None):
    timeout=timeout or MSTIME
    a,b=f'{TMP}/p2_{PID}.in',f'{TMP}/p2_{PID}.out'; open(a,'w').write(','.join(V)+'\n0\n'+',\n'.join(P)+'\n')
    if os.path.exists(b): os.remove(b)
    r=subprocess.run(['msolve','-f',a,'-o',b,'-t',os.environ.get('MSOLVE_THREADS','1')]+args,capture_output=True,timeout=timeout)
    if r.returncode!=0 or not os.path.exists(b): raise RuntimeError(f'msolve failed (exit {r.returncode}; -9 is usually out of memory)')
    return open(b).read()
def gb(o):
    body=o[o.index('['):].strip().rstrip(':').strip()[1:-1]; return [g.strip().replace(' ','') for g in body.split(',') if g.strip()]
def ex(e): return str(sp.expand(e)).replace('**','^').replace(' ','')
def sing(script,timeout=None):
    timeout=timeout or max(120,MSTIME)
    o=subprocess.run(['Singular','-q'],input=script,capture_output=True,text=True,timeout=timeout).stdout
    return [l.strip() for l in o.splitlines() if l.strip() and not l.startswith('//')]
def dimdeg(G):
    l=sing('ring r=0,('+','.join(SN)+'),dp; ideal g=std(ideal('+','.join(G)+')); print(dim(g)); print(mult(g)); quit;')
    return int(l[0]),int(l[1])
def saturate(G,h,Ydef=(),extra=()):
    """(G + extra) : h^oo via z*h - 1, eliminating z and the projection variables y (Ydef: their defining equations)"""
    Yv=[str(y) for y,_ in Ydef]
    o=ms(['z']+Yv+SN,G+[ex(y-e) for y,e in Ydef]+[ex(x) for x in extra]+[ex(sp.Symbol('z')*h-1)],['-e',str(1+len(Yv)),'-g','2']); return gb(o)
def realpts(G,timeout=None):
    timeout=timeout or max(120,MSTIME)
    r=parse_real(ms(SN,G,['-p','200'],timeout))
    if isinstance(r,str): return r
    out=[]
    for q in r:
        v=[mp.mpf(Fraction(a+b).numerator)/(2*Fraction(a+b).denominator) for a,b in q]
        vals=[mp.mpf(1)]+v
        if min(abs(x) for x in vals)<mp.mpf(10)**-30 or min(abs(x-y) for x,y in itertools.combinations(vals,2))<mp.mpf(10)**-30: continue
        out.append(v)
    return out
from fractions import Fraction
def gram2(col):
    val=[sp.Integer(1)]+list(S); D={}
    for (i,j),c in zip(E6,col): D[i,j]=D[j,i]=val[c]
    C=sp.Matrix(5,5,lambda i,j: D[0,i+1]+D[0,j+1]-(D[i+1,j+1] if i!=j else 0))
    return sorted({ex(C.extract(list(r),list(c)).det()) for r in itertools.combinations(range(5),2) for c in itertools.combinations(range(5),2)}-{'0'})
def jacminors(G,c):
    """G plus the c x c minors of the Jacobian of c random combinations of G: contains the singular locus of V(G) (finite: a superset of it)"""
    rng=random.Random(len(G)); comb=['+'.join(f'({rng.randint(-50,50)})*({g})' for g in G) for _ in range(c)]
    l=sing('ring r=0,('+','.join(SN)+'),dp; ideal g='+','.join(G)+'; ideal q='+','.join(comb)+'; ideal m=minor(jacob(q),'+str(c)+'); ideal h=std(g+m); print(dim(h)); print(h); quit;',timeout=300)
    d=int(l[0]); H=[(x.split('=',1)[1] if '=' in x else x).rstrip(',') for x in l[1:]]
    return d,H
_JC={}
def jrank(G,v):
    key=tuple(G)
    if key not in _JC:
        E=[sp.sympify(g.replace('^','**')) for g in G]; _JC[key]=sp.lambdify(S,sp.Matrix(E).jacobian(S),'mpmath')
    M=mp.matrix(_JC[key](*v)); sv=mp.svd_r(M,compute_uv=False); sv=sorted([abs(x) for x in sv],reverse=True)
    return sum(1 for x in sv if x>mp.mpf(10)**-20*max(1,sv[0]))
def lin(rng,k): return [sum(rng.randint(-9,9)*s for s in S)+rng.randint(-20,20) for _ in range(k)]
def process(col,rng):
    P=minors(col); J=gb(ms(['t0','t1','t2']+SN,P+HALF,['-e','3','-g','2']))
    rec={'col':list(col),'comps':[],'rigid':[]}
    if J==['1']: rec['status']='empty'; return rec
    cur=J
    while True:
        d,m=dimdeg(cur); 
        if d<=0: break
        A=[[rng.randint(1,30) for _ in S] for _ in range(d+1)]; Y=sp.symbols(f'y0:{d+1}')
        E=gb(ms(SN+[str(y) for y in Y],cur+[ex(Y[k]-sum(a*s for a,s in zip(A[k],S))) for k in range(d+1)],['-e','6','-g','2']))
        f=sp.Integer(0)
        for g in E: f=sp.gcd(f,sp.sympify(g.replace('^','**')))
        fac=sp.factor_list(f)[1]; Ydef=[(Y[k],sum(a*s for a,s in zip(A[k],S))) for k in range(d+1)]
        degs=[sp.Poly(g,*Y).total_degree() for g,e in fac]
        rec.setdefault('levels',[]).append({'dim':d,'mult':m,'degs':degs})
        F=sp.Mul(*[g for g,e in fac])
        for g,e in fac:
            Pg=saturate(cur,sp.expand(sp.cancel(F/g)),Ydef,[g])
            comp={'dim':d,'deg':sp.Poly(g,*Y).total_degree()}
            hits=0; pts=[]
            for _ in range(40):
                r=realpts(Pg+[ex(l) for l in lin(rng,d)],60)
                for v in (r if isinstance(r,list) else []):
                    if psd(col,v): hits+=1; pts.append([mp.nstr(x,20) for x in v]); break
                if hits>=2: break
            comp['real_psd']=hits; comp['point']=pts[:1]
            sd,H=jacminors(Pg,6-d); comp['sing_dim']=sd
            if sd==0:
                cand=[v for v in realpts(H) if psd(col,v)]; comp['sing_cand']=len(cand)
                comp['sing']=[[mp.nstr(x,20) for x in v] for v in cand if jrank(Pg,v)<6-d]
            elif sd>0: comp['sing']='posdim'
            else: comp['sing']=[]
            r1=realpts(Pg+gram2(col)); comp['rank1']=r1 if isinstance(r1,str) else [[mp.nstr(x,20) for x in v] for v in r1 if psd(col,v)]
            rec['comps'].append(comp)
        cur=saturate(cur,sp.expand(F),Ydef)
        if cur==['1']: break
    if cur!=['1']:
        d,m=dimdeg(cur)
        if d==0:
            r=realpts(cur); rec['isolated']=0 if isinstance(r,str) else len(r)
            for v in (r if isinstance(r,list) else []):
                if psd(col,v):
                    vals=sorted([mp.mpf(1)]+v); key=[mp.nstr(x/vals[-1],14) for x in vals]
                    if key not in rec['rigid']: rec['rigid'].append(key)
    rec['status']='ok'; return rec
if __name__=='__main__':
    sh,ns,LIM,FN,OUT=int(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]),sys.argv[4],sys.argv[5]
    done=set()
    if os.path.exists(OUT): done={tuple(json.loads(l)['col']) for l in open(OUT)}
    fo=open(OUT,'a'); t0=time.time()
    for k,l in enumerate(open(FN)):
        if k%ns!=sh: continue
        col=tuple(json.loads(l)) if l.startswith('[') else tuple(map(int,l.split()[0]))
        if col in done: continue
        if time.time()-t0>LIM: break
        t=time.time()
        try: rec=process(col,random.Random(str(col)))
        except subprocess.TimeoutExpired: rec={'col':list(col),'status':'timeout'}
        except Exception as e: rec={'col':list(col),'status':'error '+repr(e)[:300]}
        rec['sec']=round(time.time()-t,2); fo.write(json.dumps(rec)+'\n'); fo.flush()
