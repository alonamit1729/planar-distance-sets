import ext7,sv,time,sympy as sp
from fractions import Fraction
from itertools import combinations
from ext7 import fd,fo,ff,R
from fifteen import QS,s as S
T=time.process_time; t=T()
L7=fd.load_patterns(R+'/certificates/L7.json'); K=[s for s in fd.solve_lengths(L7[0]) if s.embeddings][0]; K=fd.place(K.pattern,K.lengths)
q=lambda a:QS(sp.QQ(Fraction(a).numerator,Fraction(a).denominator)) if 0 else QS(Fraction(a).numerator)/QS(Fraction(a).denominator)
ax={}
for pq in combinations(range(7),2):
    x,y,z=ff._bisector(K,K.points[pq[0]],K.points[pq[1]]); l=x if x!=0 else y; ax.setdefault((x/l,y/l,z/l),[]).append(pq)
G=next(g for g in ax.values() if len(g)>=3); a,b=(K.points[i] for i in G[0]); nv=fo.normal(K,(b[0]-a[0],b[1]-a[1]))
pts=[(q(x),q(y)) for x,y in K.points]; pts.append(tuple(q((a[k]+b[k])/2)+S*q(nv[k]) for k in (0,1)))
A,B,C=q(K.A),q(K.B),q(K.C); d2=lambda p,r:A*(p[0]-r[0])**2+2*C*(p[0]-r[0])*(p[1]-r[1])+B*(p[1]-r[1])**2
D=[d2(pts[i],pts[j]) for i,j in combinations(range(8),2)]; vals=[]
for d in D:
    if d not in vals: vals.append(d)
pat=tuple(vals.index(d) for d in D); u=vals[0]; L=[v/u for v in vals]; print('distances',len(vals),pat)
sv_=fo.special_values
F,g=sv_(pat,L,need=5); print('special values',len(F),'generic',g,'cpu %.0f'%(T()-t),flush=True)
fo.NEED=5; sh=set(); m=h=0; bad=0
fo.completions.__defaults__=(5,)
for f in F:
    s=ff.at_value(pat,L,f)
    if s is None: bad+=1; continue
    if not s.embeddings: continue
    m+=1; a,b,_=fo.extend(s); sh|=set(map(repr,a)); h+=b
print('members',m,'coincident',bad,'shapes',len(sh),'hits',h,'cpu %.0f'%(T()-t))
