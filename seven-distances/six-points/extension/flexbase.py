"""Certified members of the 25 flexible (5,4) types: minimal primes, then random rational slices (msolve, 200 bits)."""
import sys,os,json,random,itertools
from multiprocessing import Pool
sys.path[:0]=['fd/cells','fd/g7fin/gen','fd/g7count']; os.environ['GEN_TMPDIR']='fd/tmp'
src=open('fd/cells/cellcert.py').read().replace("E = list(itertools.combinations(range(n), 2))","n=5;d=4;E = list(itertools.combinations(range(n), 2))")
sys.argv=['x','5','4','flex_pats','9','10']; __file__='fd/cells/cellcert.py'
exec(src[:src.index("TMO=int")])
F=json.load(open('../../../../affinemess-website/tools/fixed-distances/cells/fam_5_4.json'))
def one(a):
    global PID; PID=os.getpid()
    f,N=a; col=f['col']; V,polys=system_gram(5,col); SV=V[:-1]; rab=polys[-1]
    facs=[f's{a}-s{b}' for a,b in itertools.combinations(range(1,4),2)]+[f's{c}-1' for c in range(1,4)]+[f's{c}' for c in range(1,4)]
    import time; t0=time.time()
    rng=random.Random(f['idx']); out=[]
    pr=[p for p in decompose(SV,polys[:-1],facs) if not p['degenerate'] and p['dim']>0]
    for ci,p in enumerate(pr):
        for _ in range(N):
            c=[rng.randint(-9,9) for _ in SV]; k=rng.randint(-25,25)
            if not any(c): continue
            lin='+'.join([f'{a}*{v}' for a,v in zip(c,SV) if a]+([str(k)] if k else [])).replace('+-','-')
            try: s=parse_real(msolve_real_raw(SV,p['gens']+[lin],precision=300,timeout=5))
            except Exception: continue
            for sol in (s if isinstance(s,list) else []):
                v={0:'1'}; v.update({i+1:str((lo+hi)/2) for i,(lo,hi) in enumerate(sol[:3])}); w=max(hi-lo for lo,hi in sol[:3])
                out.append((ci,v,float(w)))
    print(f['idx'],len(pr),len(out),'%.0fs'%(time.time()-t0),flush=True)
    return f['idx'],col,[p['gens'] for p in pr],out
if __name__=='__main__':
    with Pool(4) as p: R=p.map(one,[(f,150) for f in F],chunksize=1)
    json.dump(R,open('flexbase.json','w'))
    for r in R: print(r[0],r[1],len(r[2]),'components',len(r[3]),'real slice points, max width',max([x[2] for x in r[3]],default=None))
