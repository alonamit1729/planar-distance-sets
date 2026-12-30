"""Make deterministic work units or audit their complete union, one shard in memory."""
import sys,collections,hashlib,gzip
from pathlib import Path
from algebra import require
from sample import strata
from generate import chart
from summarize import load

def plan():
    G=strata()
    return [(i,p) for i,L in enumerate(G) for p in L]
def create(root,release,n):
    require(0<n<=512)
    with open(release,'rb')as f:
        require(hashlib.file_digest(f,'sha256').hexdigest()=='cbd7d48b042f8a8d0e2525c4c758ee8661bfd5b79d68775c8d732a56db6d598c')
    root.mkdir()
    jobs=plan();owner={p:i%n for i,(_,p) in enumerate(jobs)}
    out=[]
    for j in range(n):
        d=root/f'{j:03}';d.mkdir()
        with open(d/'keys','w') as w:
            for g,p in jobs[j::n]:print(g,p,file=w)
        out.append(open(d/'rows','w'))
    tally=collections.Counter()
    for line in gzip.open(release,'rt'):
        p=line[:15]
        if p in owner:out[owner[p]].write(line);tally[p]+=1
    for f in out:f.close()
    require(sum(tally.values())==1649012)
def audit(root,n):
    jobs=plan();counts=collections.Counter();unresolved=[]
    for j in range(n):
        d=root/f'{j:03}';expected={p:g for g,p in jobs[j::n]}
        require((d/'keys').read_text()==''.join(f'{g} {p}\n' for g,p in jobs[j::n]))
        P=load(d/'proof');V=load(d/'verified')
        require(P.keys()==V.keys()==expected.keys(),'coverage failure')
        L=collections.Counter(s[:15]for s in open(d/'rows'))
        require(set(L)<=expected.keys())
        for p,g in expected.items():
            r=V[p];tr=P[p][2]
            require(g==P[p][0]==r[0])
            if not P[p][-1] or not r[2] or not r[7]:
                unresolved.append(p);continue
            require(r[2]==chart(p,tr[-1][0])[0])
            require(sorted(z[0]for _,_,z in r[6])==list(range(L[p])))
            counts[g]+=len(r[6])
    print('verified matching orbit subtotals',dict(counts),'exceptions',len(unresolved))
    for p in unresolved:print(p)
    require(not unresolved,'incomplete')
    require(counts=={0:1509456,1:139556},'wrong subtotal')
if __name__=='__main__':
    mode,root,n,*rest=sys.argv[1:]
    if mode=='create':create(Path(root),rest[0],int(n))
    elif mode=='audit':audit(Path(root),int(n))
    else:raise SystemExit('expected create or audit')
