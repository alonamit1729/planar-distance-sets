"""Look up every collinear pattern (d <= 7) among the families of the Fixed Distances table.
Needs a checkout of affinemess-website next to this repository (or its path as the first argument)."""
import sys,os,json,math,itertools,gzip,pickle,re
from collections import Counter,defaultdict
HERE=os.path.dirname(os.path.abspath(__file__))
T=os.path.join(sys.argv[1] if len(sys.argv)>1 else os.path.join(HERE,'..','..','affinemess-website'),'tools','fixed-distances')
sys.path.insert(0,T); import datautil
D=datautil.load(os.path.join(T,'data','applet_data.json')); allv=pickle.load(open(os.path.join(HERE,'lines8.pkl'),'rb'))
def pairs(n): return list(itertools.combinations(range(n),2))
def mat(col,n):
    M=[[-1]*n for _ in range(n)]
    for (i,j),c in zip(pairs(n),col): M[i][j]=M[j][i]=c
    return M
def inv(col,n):
    sz=Counter(col); M=mat(col,n)
    return (tuple(sorted(sz.values())),tuple(sorted(tuple(sorted((sz[x],r.count(x)) for x in r if x>=0)) for r in M)))
def iso(a,b,n):
    A,B=mat(a,n),mat(b,n)
    def go(p,f,g):
        i=len(p)
        if i==n: return True
        for j in range(n):
            if j in p: continue
            f2,g2=dict(f),dict(g)
            if all(f2.setdefault(A[i][k],B[j][p[k]])==B[j][p[k]] and g2.setdefault(B[j][p[k]],A[i][k])==A[i][k] for k in range(i)) and go(p+[j],f2,g2): return True
        return False
    return go([],{},{})
def colour(P,tol=1e-6):
    ds=[math.dist(a,b) for a,b in itertools.combinations(P,2)]; m=max(ds); o=sorted(range(len(ds)),key=lambda i:ds[i]); c=[0]*len(ds); k=0
    for a,b in zip(o,o[1:]):
        if ds[b]-ds[a]>tol*m: k+=1
        c[b]=k
    return c,k+1
fams=defaultdict(list)
for key,cat in D['cats'].items():
    n,d=map(int,key.split(','))
    if n>d+1 or d>7 or n<3: continue
    for i,it in enumerate(cat['items']):
        if it.get('kind')=='rigid' or it.get('dim') in (0,None): continue
        c=it.get('cls'); 
        if not c or len(set(c))!=d: c,k=colour(it['draw'],1e-4); assert k==d,(key,i,k)
        fams[key].append((it['dim'],c,'card %d'%(i+1)))
for n in (6,7,8):
    for ln in gzip.open(os.path.join(T,'data','catalogs','d7',f'n{n}.txt.gz'),'rt'):
        if not re.match(r'F\d',ln): continue
        t=ln.split(); P=[tuple(map(float,x.split(','))) for x in t[2:]]
        c,k=colour(P); 
        if k!=7: c,k=colour(P,1e-8)
        assert k==7,(n,k,ln)
        fams[f'{n},7'].append((int(t[0][1:]),c,'full list '+t[1]))
print({k:Counter(x[0] for x in v if x[2][0]!='f') for k,v in fams.items()})
tot=Counter()
for n in range(3,9):
    for c,(R,B,pt) in allv[n].items():
        d=max(c)+1
        if d>7: continue
        key=f'{n},{d}'; m=len(B)-1; I=inv(c,n)
        hits=[(x[0],x[2]) for x in fams[key] if inv(x[1],n)==I and iso(c,x[1],n)]
        L=math.lcm(*[x.denominator for x in pt]); S=[0]+list(itertools.accumulate(int(x*L) for x in pt)); g=math.gcd(*S)
        ok=any(h[0]>=m+1 for h in hits); tot[key,ok]+=1
        print(key,'line-dim',m,[s//g for s in S],hits if ok else f'*** MISSING {hits}')
print(tot)
