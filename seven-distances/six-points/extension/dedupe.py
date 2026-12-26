"""Similarity classes of the extensions, and comparison with the known lists."""
import pickle,json,itertools,gzip,sys,math
import numpy as np
from flint import arb,ctx
from collections import defaultdict,Counter
ctx.prec=260
E6=list(itertools.combinations(range(6),2)); IDX={e:i for i,e in enumerate(E6)}
PERM=np.array([[IDX[tuple(sorted((p[i],p[j])))] for i,j in E6] for p in itertools.permutations(range(6))])
def canon(R):
    """R: (N,15) rank matrices -> canonical int code (min over S6) ; colours are ordered by size so no recolouring"""
    w=(8**np.arange(14,-1,-1)).astype(np.int64); best=np.full(len(R),np.iinfo(np.int64).max)
    for s in range(0,len(R),20000):
        r=R[s:s+20000].astype(np.int64)
        b=best[s:s+20000]
        for p in PERM: np.minimum(b,r[:,p]@w,out=b)
    return best
def ranks(d,tol):
    o=np.argsort(d,axis=1); s=np.take_along_axis(d,o,1); up=np.diff(s,axis=1)>tol*s[:,-1:]
    r=np.zeros_like(o); c=np.concatenate([np.zeros((len(d),1),int),np.cumsum(up,1)],1); np.put_along_axis(r,o,c,1)
    gap=np.where(up,np.diff(s,axis=1)/s[:,-1:],1).min(); return r,gap,s,np.concatenate([np.ones((len(d),1),bool),up],1)
def main():
    from extend_rigid import Field,q
if __name__=='__main__':
    recs=[]
    for D in (3,4):
        B=json.load(open(f'base5{D}.json'))
        for k,sols,lines,st in pickle.load(open(f'ext5{D}.pkl','rb')):
            b=B[k]; cache={c:arb(v) for c,v in st['old'].items()}
            for lab,ds,deg in sols:
                vals=dict(cache)
                for l,x in zip(lab,ds): vals[l]=arb(x)
                m=min(vals.values(),key=lambda a: float(a)); 
                o=sorted(vals,key=lambda c: float(vals[c])); rk={c:i for i,c in enumerate(o)}
                row=[0]*15; ee=0
                for i,j in E6: 
                    if j==5: row[IDX[(i,j)]]=rk[lab[i]]
                for e,(i,j) in enumerate(itertools.combinations(range(5),2)): row[IDX[(i,j)]]=rk[b['col'][e]]
                gap=min(float((vals[o[i+1]]-vals[o[i]])/vals[o[-1]]) for i in range(len(o)-1))
                recs.append((len(o),row,tuple((vals[c]/vals[o[0]]).str(36,radius=False) for c in o[1:]),(D,k),deg,gap))
    print('records',len(recs),'smallest relative gap',min(r[5] for r in recs))
    code=canon(np.array([r[1] for r in recs]))
    cl=defaultdict(list); near=0; mind=1
    for c,r in zip(code,recs):
        L=cl[int(c)]; v=[float(x) for x in r[2]]
        for g in L:
            e=max(abs(a-b)/a for a,b in zip(v,g['v']))
            if e<1e-6:
                # compare at 30 digits
                e2=max(float(abs(arb(a)-arb(b))/arb(a)) for a,b in zip(r[2],g['s']))
                if e2<1e-30: g['from'].add(r[3]); break
                mind=min(mind,e2)
        else: L.append(dict(n=r[0],v=v,s=r[2],**{'from':{r[3]}},deg=r[4],rank=r[1]))
    print('smallest nonzero ratio difference between same-pattern sets below 1e-6:',mind)
    S=[(c,g) for c,L in cl.items() for g in L]
    print('classes by distances',sorted(Counter(g['n'] for _,g in S).items()))
    pickle.dump(S,open('classes.pkl','wb'))
