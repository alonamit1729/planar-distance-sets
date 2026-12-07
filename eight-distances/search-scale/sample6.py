import json, time, random, sys, os, numreal, numpy as np
from multiprocessing import Pool
from collections import Counter
from patlib import canon
d=int(sys.argv[1]); N=int(sys.argv[2])
raw=json.load(open(f'lv{d}/raw6.json'))['patterns']
random.seed(7); S=[tuple(c) for c in random.sample(raw,N)]
def f(c):
    t=time.time(); r=numreal.realize(6,c,starts=40,rng=np.random.default_rng(hash(c)%2**32)); return r, time.time()-t
with Pool(4) as p: res=p.map(f,S,chunksize=10)
out={'d':d,'N':N,'total_raw':len(raw),'sample':[[list(c),r,t] for c,(r,t) in zip(S,res)]}
if d==6:
    L6=json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'seven-distances', 'certificates', 'L6.json')))['patterns']
    L6=set(canon(6,tuple(c)) for c in L6)
    print('complex-kept vs numeric-real:',Counter((c in L6, r) for c,(r,t) in zip(S,res)))
byk=Counter(); keptk=Counter()
for c,(r,t) in zip(S,res):
    byk[max(c)+1]+=1; keptk[max(c)+1]+=r
print('d',d,'raw',len(raw),'sample',N,'kept',sum(r for r,t in res),'est kept',round(len(raw)*sum(r for r,t in res)/N))
print(' by colours (sampled, kept):',{k:(byk[k],keptk[k]) for k in sorted(byk)})
print(' mean time kept %.3fs, rejected %.3fs'%(np.mean([t for r,t in res if r] or [0]),np.mean([t for r,t in res if not r] or [0])))
json.dump(out,open(f'lv{d}/sample6.json','w'))
