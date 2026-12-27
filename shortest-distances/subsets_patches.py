"""The subsets of subsets_two_classes.py for 9 and 10 distances: is each one patch of triangles of its shortest
distance, or of its two shortest distances (Section 6 of the note)?  Exact (integer coordinates).

Run: python3 subsets_patches.py   (seconds; output subsets_patches.log)
"""
import itertools, json, collections
best=json.load(open('lattice_best.json'))
def nrm(a,b):
    dx,dy=a[0]-b[0],a[1]-b[1]; return dx*dx-dx*dy+dy*dy
def find(par,x):
    while par[x]!=x: par[x]=par[par[x]]; x=par[x]
    return x
def onepatch(Q,k):
    n=len(Q); vals=sorted({nrm(a,b) for a,b in itertools.combinations(Q,2)})[:k]
    ok=[[nrm(Q[i],Q[j]) in vals for j in range(n)] for i in range(n)]
    T=[t for t in itertools.combinations(range(n),3) if ok[t[0]][t[1]] and ok[t[0]][t[2]] and ok[t[1]][t[2]]
       and (Q[t[1]][0]-Q[t[0]][0])*(Q[t[2]][1]-Q[t[0]][1])!=(Q[t[1]][1]-Q[t[0]][1])*(Q[t[2]][0]-Q[t[0]][0])]
    par=list(range(len(T))); seen={}
    for a,t in enumerate(T):
        for e in itertools.combinations(t,2):
            if e in seen: par[find(par,a)]=find(par,seen[e])
            else: seen[e]=a
    cl=collections.defaultdict(set)
    for a,t in enumerate(T): cl[find(par,a)].update(t)
    return max((len(c) for c in cl.values()),default=0)==n
out=open('subsets_patches.log','w')
for key,maxrem in (('9',2),('10',3)):
    P=[tuple(p) for p in best[key]['points']]; c=collections.Counter()
    for r in range(maxrem+1):
        for rem in itertools.combinations(P,r):
            Q=[p for p in P if p not in rem]
            d=len({nrm(a,b) for a,b in itertools.combinations(Q,2)})
            if len(Q)<2*d+1: continue
            c['subsets with n >= 2d + 1']+=1; c['one patch of shortest triangles']+=onepatch(Q,1); c['one patch of the two shortest distances']+=onepatch(Q,2)
    line=f"best set with {key} distances, up to {maxrem} points removed: {dict(c)}"
    print(line,flush=True); out.write(line+'\n')
