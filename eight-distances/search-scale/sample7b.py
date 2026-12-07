"""Estimate level 7 from random kept 6-point parents, in two stages.
Stage 1 (exact, combinatorial): all labelled extensions of the parent whose 4- and 5-point sub-patterns
are kept.  Stage 2 (sampled): for up to M of them, test numerically the six 6-point sub-patterns that
contain the new point (the seventh is the parent) and then the 7-point pattern itself.
usage: python3 sample7b.py d NPARENTS M [exactL6]"""
import json, time, random, sys, os, numpy as np
os.environ['GEN_MAXCOL'] = sys.argv[1]
import numreal, gen
from patlib import canon, induced
from multiprocessing import Pool
d=int(sys.argv[1]); NP=int(sys.argv[2]); M=int(sys.argv[3]); exact=len(sys.argv)>4
L={j:[tuple(c) for c in json.load(open(f'lv{d}/L{j}.json'))['patterns']] for j in (4,5)}
tables={j:gen.lookup_table(j,set(L[j])) for j in (4,5)}
class Yes:
    def __contains__(s,c): return True
if exact:
    L6=set(canon(6,tuple(c)) for c in json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'seven-distances', 'certificates', 'L6.json')))['patterns'])
    pool=sorted(L6)
else:
    S=json.load(open(f'lv{d}/sample6.json'))['sample']; pool=[tuple(c) for c,r,t in S if r]
random.seed(int(os.environ.get('SEED','11'))); parents=random.sample(pool,min(NP,len(pool)))
import realize
def real(n,c, memo={}):
    if c in memo: return memo[c]
    r=numreal.realize(n,c,starts=3,rng=np.random.default_rng(hash(c)%2**32))
    if not r:
        if n==6 and max(c)+1<=7:
            try: r=realize.complex_realizable(6,c,'gram',timeout=60)   # exact complex test, fast below 8 colours
            except Exception: r=True
        else:
            r=numreal.realize(n,c,starts=40,rng=np.random.default_rng(1+hash(c)%2**32))
    memo[c]=r; return r
def work(P):
    t=time.time(); ext=gen.Extender(7,tables,{6:Yes()}).extend(P); t1=time.time()-t
    rng=random.Random(hash(P)); sub=ext if len(ext)<=M else rng.sample(ext,M)
    ok6=0; ok7=0; t=time.time()
    for c in sub:
        good=True
        for v in range(6):
            s=canon(6,induced(7,c,[u for u in range(7) if u!=v]))
            if not ((s in L6) if exact else real(6,s)): good=False; break
        if good:
            ok6+=1; ok7+=real(7,c)
    return len(ext), len(sub), ok6, ok7, t1, time.time()-t
if __name__=='__main__':
    with Pool(int(os.environ.get('WORKERS','4'))) as p:
        res=[]
        for i,r in enumerate(p.imap_unordered(work,parents)):
            res.append(r); print(i,r,flush=True)
    a=np.array(res,float); f6=a[:,2]/np.maximum(a[:,1],1); f7=a[:,3]/np.maximum(a[:,1],1)
    S6=json.load(open(f'lv{d}/sample6.json')); k6=20229 if exact else S6['total_raw']*sum(r for c,r,t in S6['sample'])/len(S6['sample'])
    c7=k6*(a[:,0]*f6).mean()/7; r7=k6*(a[:,0]*f7).mean()/7
    print(f'd={d} exact={exact} parents={len(res)} kept6={k6:.0f}')
    print(f' 4/5-table extensions per parent: mean {a[:,0].mean():.0f}, median {np.median(a[:,0]):.0f}, max {a[:,0].max():.0f}')
    print(f' fraction with all 6-subpatterns kept {a[:,2].sum()/a[:,1].sum():.4f}; also 7-point real {a[:,3].sum()/a[:,1].sum():.5f}')
    print(f' est. candidates7 ~ {c7:.3g}; est. real kept7 ~ {r7:.3g}  (labelled/7, no symmetry correction)')
    print(f' time per parent: enumerate {a[:,4].mean():.1f}s, sampled tests {a[:,5].mean():.1f}s for {a[:,1].mean():.0f} ext')
    json.dump(res,open(f'lv{d}/sample7b{"x" if exact else ""}.json','w'))
