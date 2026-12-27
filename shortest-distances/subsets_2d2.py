"""Subsets with n >= 2d + 2 points of the best lattice sets with 12, 13, 14 distances: are they determined by
their two shortest classes?  (Section 6 of the note.)

Floating-point ranks (singular values, relative threshold 1e-8) of the rational matrix of cut_line.py; the first
exception, 30 points with 14 distances, is confirmed exactly in the note's text by cut_line.py's routine.
Subsets are not reduced by symmetry.

Run: python3 subsets_2d2.py   (a few minutes; output subsets_2d2.log)
"""
import collections, itertools, json
import numpy as np
best=json.load(open('lattice_best.json'))
out=open('subsets_2d2.log','w')
def nrm(a,b):
    dx,dy=a[0]-b[0],a[1]-b[1]; return dx*dx-dx*dy+dy*dy
def det(Q,k):
    n=len(Q); vals=sorted({nrm(a,b) for a,b in itertools.combinations(Q,2)})[:k]
    rows=[]
    for i,j in itertools.combinations(range(n),2):
        v=nrm(Q[i],Q[j])
        if v in vals:
            dx,dy=Q[i][0]-Q[j][0],Q[i][1]-Q[j][1]; row=[0]*(2*n+k)
            row[2*i],row[2*i+1],row[2*j],row[2*j+1]=2*dx-dy,dy,-(2*dx-dy),-dy; row[2*n+vals.index(v)]=-1; rows.append(row)
    s=np.linalg.svd(np.array(rows,float),compute_uv=False)
    return int((s>1e-8*s[0]).sum())==2*n+k-4
for key,maxrem in (('12',1),('13',3),('14',4)):
    P=[tuple(p) for p in best[key]['points']]
    c=collections.Counter(); ex=[]
    for r in range(maxrem+1):
        for rem in itertools.combinations(P,r):
            Q=[p for p in P if p not in rem]
            d=len({nrm(a,b) for a,b in itertools.combinations(Q,2)})
            if len(Q)<2*d+2: continue
            c['subsets with n>=2d+2']+=1
            if not det(Q,2): c['not determined by 2']+=1; ex.append((len(Q),d,rem))
    line=f"best set with {key} distances ({len(P)} points), up to {maxrem} points removed: {dict(c)}; first exceptions (n, d, removed points): {ex[:2]}"
    print(line,flush=True); out.write(line+'\n')
