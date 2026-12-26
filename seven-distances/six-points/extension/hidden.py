"""Could a real set over a flexible (5,4) member be isolated?  Only where the circle/circle or line/circle discriminant Delta vanishes to
second order along the base curve.  For every base prime g and every such Delta: real points of g + Delta + rank condition."""
import json,itertools,subprocess,sys,os
import sympy as sp
from multiprocessing import Pool
S=sp.symbols('s0:4'); E5=list(itertools.combinations(range(5),2))
def msolve(V,P,tag):
    pid=os.getpid(); a,b=f'fd/tmp/h{pid}.in',f'fd/tmp/h{pid}.out'
    open(a,'w').write(','.join(map(str,V))+'\n0\n'+',\n'.join(str(sp.expand(p)).replace('**','^').replace(' ','') for p in P)+'\n')
    subprocess.run(['msolve','-f',a,'-o',b,'-p','200'],timeout=60,capture_output=True); return open(b).read()
sys.path[:0]=['fd/g7fin/gen','fd/g7count']; os.environ['GEN_TMPDIR']='fd/tmp'
from msolve_util import parse_real
def one(r):
    idx,col,G,_=r; e={x:S[c] for x,c in zip(E5,col)}; V=S[1:]; d=lambda i,j:e[min(i,j),max(i,j)]; res=[]; cnt=0
    for ci,g in enumerate(G):
        g=[sp.sympify(x.replace('^','**'),locals={str(v):v for v in V}) for x in g]
        gb=sp.groebner(g,*V,order='grevlex',domain='QQ'); D={}
        for i in range(5):
            for c in range(4):
                a=S[c]
                for j in range(5):
                    if j==i: continue
                    for c2 in range(4): D.setdefault(sp.expand((4*a*S[c2]-(a+S[c2]-d(i,j))**2).subs(S[0],1)),[]).append(('cc',i,c,j,c2))
                for j,k in E5:
                    if i in (j,k): D.setdefault(sp.expand((4*a*d(j,k)-d(j,k)**2).subs(S[0],1)),[]).append(('cl',i,c,j,k))
                    else: D.setdefault(sp.expand((4*a*d(j,k)-(d(i,j)-d(i,k))**2).subs(S[0],1)),[]).append(('cl',i,c,j,k))
        for dl,where in D.items():
            if gb.contains(dl): continue        # Delta = 0 on the whole curve: the tangency point moves with the base
            cnt+=1; J=sp.Matrix(g+[dl]).jacobian(V); M=[J.extract(list(q),[0,1,2]).det() for q in itertools.combinations(range(len(g)+1),3)]
            P=[p for p in (sp.expand(x) for x in g+[dl]+M) if p!=0]
            if any(p.is_number for p in P): continue
            P=[sp.Poly(p,*V).clear_denoms()[1].as_expr() for p in P]
            s=parse_real(msolve(V,P,ci))
            if s=='empty': continue
            if s=='posdim': res.append((idx,ci,str(dl),where[0],'posdim')); continue
            for sol in s:
                v=[1.0]+[float((a+b)/2) for a,b in sol[:3]]; vh=['1']+[str((a+b)/2) for a,b in sol[:3]]
                if min(v)<1e-9 or min(abs(a-b) for a,b in itertools.combinations(v,2))<1e-9: continue
                X=[0,1]+[(v[col[i-1]]-v[col[E5.index((1,i))]]+1)/2 for i in (2,3,4)]; Y=[v[col[i-1]]-X[i]**2 for i in (2,3,4)]
                if min(Y)<-1e-9: continue
                res.append((idx,ci,str(dl),where,vh,v,[round(x,4) for x in X],[round(y,5) for y in Y]))
    return cnt,res
if __name__=='__main__':
    R=json.load(open('flexbase.json'))
    # the primes really contain the Gram minors of their own type
    with Pool(4) as p:
        n=0; out=[]
        for r,(c,o) in zip(R,p.imap(one,R)):
            n+=c
            out+=o
    print('discriminants tested',n)
    json.dump(out,open('hidden_raw.json','w')); print('candidates',len(out),'posdim',sum(x[4]=='posdim' for x in out))
