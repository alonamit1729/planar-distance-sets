"""The regular hexagon with its centre and a point sliding on the common bisector of three pairs: seven distances already, three
more points must add none."""
import sys, os; sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'thirteen'))
from families import *
import pickle
s=[s for s in fd.solve_lengths(L7[0]) if s.embeddings][0]; K=fd.place(s.pattern,s.lengths); q=RF.of; S=RF(fmpz_poly([0,1])); ax={}
for pq in combinations(range(7),2): ax.setdefault(key_line(ff._bisector(K,K.points[pq[0]],K.points[pq[1]])),[]).append(pq)
G=[g for g in ax.values() if len(g)>=3]; assert len(G)==3; a,b=(K.points[i] for i in G[0][0]); nv=fo.normal(K,(b[0]-a[0],b[1]-a[1]))
pts=[(q(x),q(y)) for x,y in K.points]+[tuple(q((a[k]+b[k])/2)+S*q(nv[k]) for k in (0,1))]
Kx=fd.Configuration(pts,q(K.A),q(K.B),q(K.C)); D8=[Kx.d2(u,v) for u,v in combinations(pts,2)]; vals=list(dict.fromkeys(D8))
p=tuple(vals.index(d) for d in D8); L=[v/vals[0] for v in vals]; be=QBackend(); r=special_values(fd.place(p,L),3,be); sh=set(); H=[]; n=m=0
for f in be.fac:
    if len(f)>2 and int(pari.polsturm(pari.Pol(list(reversed(f)))))==0: continue
    n+=1; so=at(p,L,f)
    if so is None: continue
    x,h,c=extend(so,3); sh|=x; H+=h; m+=c
print(r,'values',n,'realisations',m,'shapes',len(sh),'hits',len(H)); pickle.dump((sh,H),open('hexslide.pkl','wb'))
