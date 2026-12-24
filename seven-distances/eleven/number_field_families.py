"""../thirteen/number_field_families.py with four points to add (three for the heptagon with a sliding point)."""
import sys, os; sys.path.append(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'thirteen'))
import sys; from nf import *
L7=fd.load_patterns(R+'/certificates/L7.json'); D=json.load(open(SOL)); T_=time.process_time
which=sys.argv[1]; need=4
if which in('417','715'):
    TT,x4,x5={'417':('y^2-y-1','x+(y+2)*(x-1)^2/(4*(y+2))','(x-1)^2/(4*(y+2))'),'715':('y^3+y^2-2*y-1','x-(x^2+(y-1)*x+y^2-y)/(y-2)','-(x^2+(y-1)*x+y^2-y)/(y-2)')}[which]
    NF_.T=TT; m=pari(f'Mod(1,{TT})'); p=L7[int(which)]; B=D[which][0][1]
    val={'x4':pari(x4)*m,'x5':pari(x5)*m}
    def sub(b,v):   # evaluate a polynomial string at the known values
        e=sp.Poly(sp.sympify(b.replace('^','**'),locals=loc),*xs); r=0*m
        for mon,c in e.terms():
            t=m*int(c)
            for q,k in zip(xs,mon):
                if k: t=t*v[str(q)]**k
            r=r+t
        return r
    while len(val)<5:
        for b in B:
            fr={str(q) for q in sp.sympify(b.replace('^','**'),locals=loc).free_symbols}-set(val)
            if len(fr)==1:
                v,=fr
                if sp.Poly(sp.sympify(b.replace('^','**'),locals=loc),loc[v]).degree()!=1: continue
                c0=sub(b,{**val,v:0*m}); c1=sub(b,{**val,v:m})-c0
                if c1!=0: val[v]=-c0/c1; break
        else: raise SystemExit('unsolved '+str(val.keys()))
    assert all(sub(b,val)==0 for b in B); print({k:str(NF_(v)) for k,v in val.items()})
    _,vs=fd.length_symbols(p); L=[NF_(m) if v==1 else NF_(val[str(v)]) for v in vs]
    inf=[(int(pari.poldegree(NF_.canon(q.v)[0],'x')),int(pari.poldegree(NF_.canon(q.v)[1],'x'))) for q in L]; print('degrees (a pole at infinity means nothing is missed):',inf)
else:   # the regular heptagon with a point sliding on a symmetry axis
    need=3; s=[s for s in fd.solve_lengths(L7[758]) if s.embeddings][0]; K=fd.place(s.pattern,s.lengths)
    TT=str(pari.Pol([str(c) for c in reversed(K.A.K.f if isinstance(K.A,fd.Alg) else s.field.f)],'y')); NF_.T=TT; m=pari(f'Mod(1,{TT})')
    q=lambda a: NF_(pari('+'.join(f'({c})*y^{k}' for k,c in enumerate(a.c)))*m if isinstance(a,fd.Alg) else m*pari(str(Fraction(a))))
    ax={}
    for pq in combinations(range(7),2): ax.setdefault(key_line(ff._bisector(K,K.points[pq[0]],K.points[pq[1]])),[]).append(pq)
    G=next(g for g in ax.values() if len(g)==3); a,b=(K.points[i] for i in G[0]); nv=fo.normal(K,(b[0]-a[0],b[1]-a[1]))
    pts=[(q(x),q(y)) for x,y in K.points]; S=NF_(pari('x')*m); pts.append(tuple(q((a[k]+b[k])/2)+S*q(nv[k]) for k in (0,1)))
    Kx=fd.Configuration(pts,q(K.A),q(K.B),q(K.C)); D8=[Kx.d2(pts[i],pts[j]) for i,j in combinations(range(8),2)]; vals=[]
    for d in D8:
        if d not in vals: vals.append(d)
    p=tuple(vals.index(d) for d in D8); L=[v/vals[0] for v in vals]; print('distances',len(vals),p)
t=T_(); be=NBackend(TT); K=fd.place(p,L); r=special_values(K,need,be,lambda *a:print('  ',*a,round(T_()-t,1),flush=True)); print(which,r,len(be.fac),flush=True)
sh=set(); H=[]; n=mem=0; import pickle
for f in sorted(be.fac):
    so=member(TT,L,f,p); n+=1
    if so is None: continue
    a,h,c=extend(so,need); mem+=c; sh|=a; H+=h
print(which,'values',n,'realisations',mem,'shapes',len(sh),'hits',len(H),'cpu',round(T_()-t)); pickle.dump((sh,H),open(f'nf{which}.pkl','wb'))
