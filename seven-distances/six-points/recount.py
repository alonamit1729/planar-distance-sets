"""For each zerodim pattern and each reported configuration (sorted values), find every assignment of the 7 values to the
7 colour classes that gives a planar configuration, and count them up to similarity (canonical form under S6).

Needed for the first full run, whose output kept only the sorted values of each configuration.
usage: python3 recount.py SOLUTIONS.jsonl.gz SHARD NSHARDS OUT.jsonl
       one line per pattern with configurations: [pattern, min5, #reported, #similarity classes, (the classes if different)]"""
import gzip,json,sys,itertools,numpy as np
E6=list(itertools.combinations(range(6),2)); EI={e:k for k,e in enumerate(E6)}
PERM7=np.array(list(itertools.permutations(range(7))))
VP=[]
for s in itertools.permutations(range(6)):
    VP.append([EI[tuple(sorted((s[i],s[j])))] for i,j in E6])
VP=np.array(VP)   # 720 x 15: edge k of relabelled = edge VP[k]
IN,sh,ns,out=sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),sys.argv[4]
import os
done=set(json.loads(l)[0] for l in open(out)) if os.path.exists(out) else set()
fo=open(out,'a')
for n,l in enumerate(gzip.open(IN,'rt')):
    if n%ns!=sh: continue
    r=json.loads(l)
    if not r[5] or r[0] in done: continue
    P=np.array([int(c) for c in r[0]])
    keys=set(); res=[]
    for cf in r[5]:
        X=np.array([float(x) for x in cf])
        rk=PERM7[:,P]               # 5040 x 15 : value index per edge
        d=X[rk]
        Dm=np.zeros((5040,6,6))
        for k,(i,j) in enumerate(E6): Dm[:,i,j]=Dm[:,j,i]=d[:,k]
        G=(Dm[:,0,1:,None]+Dm[:,0,None,1:]-Dm[:,1:,1:])/2
        ev=np.linalg.eigvalsh(G)
        ok=(ev[:,0]>-1e-9)&(ev[:,2]<1e-9)
        for a in np.nonzero(ok)[0]:
            e=rk[a][VP]             # 720 x 15
            c=tuple(int(x) for x in min(map(tuple,e)))
            if (c,tuple(cf)) not in keys: keys.add((c,tuple(cf))); res.append([list(c),cf])
    fo.write(json.dumps([r[0],r[1],len(r[5]),len(res)]+([res] if len(res)!=len(r[5]) else []))+'\n')
