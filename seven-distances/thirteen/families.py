"""stage 1: python3 families.py sym   stage 2: python3 families.py ext JOBS SECONDS"""
import sys,json,time,os,multiprocessing as mp
from params import *
L7=fd.load_patterns(R+'/certificates/L7.json'); D=json.load(open(SOL)); T=time.process_time
def at(p,L,c):
    """The member of the family at a root of the polynomial with coefficients c (constant term first)."""
    if len(c)==2: s0,one=Fraction(-c[0],c[1]),Fraction(1)
    else: F=fd.NumberField([Fraction(x,c[-1]) for x in c]); s0,one=F.t,F.one
    def ev(q):
        v=0*one
        for x in reversed([int(a) for a in q.coeffs()]): v=v*s0+one*x
        return v
    V=[]
    for x in L:
        d=ev(x.d)
        if d==0: return None
        V.append(ev(x.n)/d)
    return None if any(x==0 for x in V) or len(set(V))<len(V) else fd.LengthSolution(p,V)
def symb(k):
    i,j=k; t=T(); p=L7[int(i)]; v=curve(i,j,D[i]); L=lengths(p,v); be=QBackend(); r=special_values(fd.place(p,L),6,be)
    real=[f for f in be.fac if len(f)==2 or int(pari.polsturm(pari.Pol(list(reversed(f)))))>0]
    inf=at_infinity(p,v); r.update(i=i,j=j,t=T()-t,val={str(a):str(b) for a,b in v.items()},factors=sorted(real),inf=None if inf is None else list(map(str,inf))); return r
def ext(a):
    i,j,f,val=a; t=T(); p=L7[int(i)]
    if f=='inf': s=fd.LengthSolution(p,[Fraction(x) for x in val])
    else: s=at(p,lengths(p,{sp.Symbol(k):sp.sympify(v,locals={'s':s_}) for k,v in val.items()}),f)
    if s is None: return dict(i=i,j=j,f=f,none=1,cores=0,shapes=[],hits=[],t=T()-t)
    sh,h,c=extend(s); return dict(i=i,j=j,f=f,cores=c,shapes=[repr(x) for x in sh],hits=h,t=T()-t)
if __name__=='__main__':
    if sys.argv[1]=='sym':
        K=[(i,j) for i in D for j in range(len(D[i])) if i not in('417','715')]; out=[]
        with mp.Pool(4) as P:
            for r in P.imap_unordered(symb,K):
                out.append(r); print(r['i'],r['j'],{k:r[k] for k in('generic','igeneric','ys','irr','flexible')},len(r['factors']),r['inf'],round(r['t'],1),flush=True); json.dump(out,open('facs.json','w'))
    else:
        end=time.time()+int(sys.argv[3]); A=json.load(open('facs.json')); done=set()
        if os.path.exists('mem.jsonl'): done={(r['i'],r['j'],str(r['f'])) for r in map(json.loads,open('mem.jsonl'))}
        W=[(r['i'],r['j'],f,r['val']) for r in A for f in r['factors']]+[(r['i'],r['j'],'inf',r['inf']) for r in A if r['inf']]
        W=[w for w in W if (w[0],w[1],str(w[2])) not in done]; print('todo',len(W),flush=True)
        with mp.Pool(int(sys.argv[2])) as P, open('mem.jsonl','a') as fh:
            for k,r in enumerate(P.imap_unordered(ext,W)):
                fh.write(json.dumps(r)+'\n'); fh.flush()
                if time.time()>end: print('stopped after',k+1); P.terminate(); break
