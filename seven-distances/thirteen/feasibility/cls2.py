import json,sympy as sp,collections
from cypari2 import Pari
pari=Pari(); D=json.load(open('famsol.json')); out={}
x=sp.symbols('x1:6'); loc={str(a):a for a in x}
for i,pr in D.items():
    row=[]
    for d,B in pr:
        B=[sp.sympify(b.replace('^','**'),locals=loc) for b in B]
        if d==0: row.append(dict(dim=0)); continue
        nl=[g for g in B if sp.Poly(g).total_degree()>1]; k=dict(dim=d,nlin=len(B)-len(nl),basis=[str(b) for b in B])
        if len(nl)==1 and sp.Poly(nl[0]).total_degree()==2 and len(nl[0].free_symbols)==2:
            g=nl[0]; v=sorted(g.free_symbols,key=str); z=sp.Symbol('z'); P=sp.Poly(g,*v)
            G=sum(c*v[0]**a*v[1]**b*z**(2-a-b) for (a,b),c in P.terms())
            M=sp.hessian(G,(*v,z)); q=M[:2,:2].det(); k['det']=int(M.det()); k['conic']=str(g)
            k['shape']='ellipse' if q>0 else 'hyperbola' if q<0 else 'parabola'
            s=pari.qfsolve(pari.matrix(3,3,[int(e) for e in M])) if k['det'] else None
            k['rational']=str(s.type())=='t_COL' if s is not None else 'degenerate'; k['pt']=str(s)
        else: k['other']=[str(g) for g in nl]
        row.append(k)
    out[i]=row
json.dump(out,open('cls2.json','w'))
c=collections.Counter()
for i,row in out.items():
    pos=[k for k in row if k['dim']>0]; c['ndim1=%d extra0=%d'%(len(pos),len(row)-len(pos))]+=1
    for k in pos:
        c[(k['dim'],k.get('shape'),k.get('rational'),'other' in k)]+=1
        if not k.get('rational') is True: print(i,k)
        
print(c)
