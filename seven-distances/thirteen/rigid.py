"""Extend the rigid realisations of the patterns solved so far. python3 rigid.py JOBS SECONDS"""
import sys,json,time,os,multiprocessing as mp; 
from core import *; import sympy as sp
L7=fd.load_patterns(R+'/certificates/L7.json')
def sols(p,primes):
    xs,vals=fd.length_symbols(p); loc={str(x):x for x in xs}; fr=lambda q:Fraction(int(q.p),int(q.q))
    for d,B in primes:
        if d!=0: continue
        G=sp.groebner([sp.sympify(b.replace('^','**'),locals=loc) for b in B],*xs,order='lex')
        for f,co in fd._solve_zero_dimensional(list(G.exprs),xs):
            c=[fr(sp.Rational(a)) for a in reversed(f.all_coeffs())]
            if len(c)==2: ev=lambda P,r=-c[0]:sum((fr(sp.Rational(a))*r**k for k,a in enumerate(reversed(P.all_coeffs()))),Fraction(0)); one=Fraction(1)
            else:
                F=fd.NumberField(c); ev=lambda P,F=F:F.element([fr(sp.Rational(a)) for a in reversed(P.all_coeffs())]); one=F.one
            m={x:ev(P) for x,P in zip(xs,co)}
            yield fd.LengthSolution(p,[one if v==1 else m[v] for v in vals])
def one(a):
    i,pr=a; t=time.process_time(); sh=set(); H=[]; c=0; pts=[]
    for s in sols(L7[i],pr):
        a,h,n=extend(s); sh|=a; H+=h; c+=n
        for r in s.embeddings: pts.append(repr(ff.shape_key(fd.place(s.pattern,s.lengths),r,s.field)))
    return dict(i=i,d=max(L7[i])+1,cores=c,shapes=[repr(x) for x in sh],hits=H,own=pts,t=time.process_time()-t)
if __name__=='__main__':
    end=time.time()+int(sys.argv[2]); 
    S=json.load(open('solutions7.json'))
    done={json.loads(l)['i'] for l in open('rigid.jsonl')} if os.path.exists('rigid.jsonl') else set()
    W=[(int(i),v) for i,v in S.items() if int(i) not in done]; print('todo',len(W),flush=True)
    with mp.Pool(int(sys.argv[1])) as P, open('rigid.jsonl','a') as fh:
        for k,r in enumerate(P.imap_unordered(one,W)):
            fh.write(json.dumps(r)+'\n'); fh.flush()
            if time.time()>end: P.terminate(); break
