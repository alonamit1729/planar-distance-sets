# independent: every integer set 0=a0<..<a_{n-1}<=N, gcd 1, with d distances; rigid iff its equal-distance relations have rank n-2
import pickle, itertools, math
from collections import Counter, defaultdict
import numpy as np
allv=pickle.load(open('lines8.pkl','rb'))
def rank(S):
    n=len(S); by=defaultdict(list)
    for i in range(n):
        for j in range(i+1,n): by[S[j]-S[i]].append((i,j))
    rows=[]
    for e in by.values():
        a=e[0]
        for b in e[1:]:
            r=[0]*n; r[a[1]]+=1; r[a[0]]-=1; r[b[1]]-=1; r[b[0]]+=1; rows.append(r)
    return np.linalg.matrix_rank(np.array(rows)) if rows else 0
def rig(n,N,D):
    out=defaultdict(set)
    def go(S,ds):
        if len(S)==n:
            if math.gcd(*S)==1 and rank(S)==n-2:
                r=tuple(S[-1]-x for x in reversed(S)); out[len(ds)].add(min(S,r))
            return
        for x in range(S[-1]+1,N+1):
            d2=ds|{x-s for s in S}
            if len(d2)<=D-(n-len(S)-1): go(S+(x,),d2)
    go((0,),frozenset()); return out
for n,N in ((4,40),(5,40),(6,30),(7,30),(8,30),(9,30)):
    o=rig(n,N,8); mine=defaultdict(set)
    for c,(R,B,pt) in allv[n].items():
        if len(B)==1:
            L=math.lcm(*[x.denominator for x in pt]); g=[int(x*L) for x in pt]; q=math.gcd(*g); g=[x//q for x in g]
            S=(0,)+tuple(itertools.accumulate(g)); r=tuple(S[-1]-x for x in reversed(S)); mine[max(c)+1].add(min(S,r))
    print(n,'max coord',max((max(S) for v in mine.values() for S in v)),{d:(len(mine[d]),mine[d]==o[d]) for d in sorted(set(mine)|set(o))})
