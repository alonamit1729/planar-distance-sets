"""Extend the rigid 7-point sets from Singular solutions. usage SOL OUT JOBS LIMIT"""
import sys,json,time,signal,multiprocessing as mp,sympy as sp
from fractions import Fraction
import ext7
from ext7 import fd,fo,R,Timeout,_alarm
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
    i,pr,limit=a; T=time.process_time; t0=T(); r=dict(i=i,d=max(L7[i])+1,cores=0,deg=[],t_ext=[],hits=0,shapes=[],stage='solve')
    signal.signal(signal.SIGVTALRM,_alarm); signal.setitimer(signal.ITIMER_VIRTUAL,limit)
    try:
        for s in sols(L7[i],pr):
            t=T(); r['stage']='embed'
            if not s.embeddings: continue
            r['deg'].append(s.field.deg if s.field else 1); r['stage']='extend'
            sh,h,c=fo.extend(s); r['cores']+=c; r['hits']+=h; r['shapes']+=[repr(x) for x in sh]; r['t_ext'].append(T()-t)
        r['stage']='done'
    except Timeout: r['stage']+=' TIMEOUT'
    except Exception as e: r['stage']+=' ERROR '+repr(e)[:200]
    signal.setitimer(signal.ITIMER_VIRTUAL,0); r['t']=T()-t0; return r
if __name__=='__main__':
    S=json.load(open(sys.argv[1])); 
    with open(sys.argv[2],'w') as fh, mp.Pool(int(sys.argv[3])) as P:
        for r in P.imap_unordered(one,[(int(i),v,int(sys.argv[4])) for i,v in S.items()]): fh.write(json.dumps(r)+'\n'); fh.flush()
