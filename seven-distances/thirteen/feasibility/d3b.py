"""The two cores with 3 distances: exact search, then a float search over all isolated candidates (exact + irrational),
and the sliding points: y on a common bisector of three disjoint pairs, all seven distances new (values 2,2,2,1)."""
import ext7,time,math
from itertools import combinations
from ext7 import fd,fo,ff,R
L7=fd.load_patterns(R+'/certificates/L7.json'); T=time.process_time
for i in (0,758):
    s=[s for s in fd.solve_lengths(L7[i]) if s.embeddings]; print('pattern',i,'solutions',len(s),[len(x.embeddings) for x in s])
    s=s[0]; root=s.embeddings[0]; K=fd.place(s.pattern,s.lengths); F=s.field; t=T(); good,irr=fo.candidates(K,4)
    E=(lambda a:F.approx(a,root,30)) if F else float
    A,B,C=E(K.A),E(K.B),E(K.C); d2=lambda p,q:A*(p[0]-q[0])**2+2*C*(p[0]-q[0])*(p[1]-q[1])+B*(p[1]-q[1])**2
    P=[(E(x),E(y)) for x,y in K.points]; old=[E(v) for v in K.distances()]; pts=[(E(y[0]),E(y[1])) for y in good]
    for f,nv,c in irr:
        c=E(c)
        if c>0:
            for g in (1,-1): pts.append(tuple(E(f[k])+g*math.sqrt(c)*E(nv[k]) for k in (0,1)))
    def ad(vals,ds):
        v=list(vals)
        for d in ds:
            if not any(abs(d-x)<1e-9 for x in v): v.append(d)
            if len(v)>7: return None
        return v
    q=[]
    for p in pts:
        if min(d2(p,z) for z in P+q)<1e-9: continue
        if ad(old,[d2(p,z) for z in P]) is not None: q.append(p)
    n=len(q); cnt=[0]*8; best=[0]
    def go(st,ch,v):
        cnt[len(ch)]+=1
        if len(ch)==6: return
        for j in range(st,n):
            w=ad(v,[d2(q[j],z) for z in P]+[d2(q[j],q[c]) for c in ch])
            if w is not None: go(j+1,ch+[j],w)
    go(0,[],old); print('  isolated candidates',n,'compatible k-subsets k=0..6:',cnt[:7],'cpu %.1f'%(T()-t),flush=True)
    axes={}
    for pq in combinations(range(7),2):
        x,y,z=ff._bisector(K,K.points[pq[0]],K.points[pq[1]]); l=x if x!=0 else y; axes.setdefault((x/l,y/l,z/l),[]).append(pq)
    print('  slide axes',sum(len(g)>=3 for g in axes.values()))
