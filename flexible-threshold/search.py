"""Heuristic beam search for finite V (in Z[omega] or Z[i]) minimising the limit of d/n for U_R + tV with equal lattice
discs U_R: the limit is (number of classes of pairs (a,b), a in U-U, b in V-V\\{0}, under the lattice symmetries) / (|V| |U|),
estimated here as a weighted count over the classes of V-V.  Not exhaustive.  Run: python3 search.py  (about 1 min)."""
from itertools import product
def run(lat,kmax,beam=4000):
    if lat=='tri':
        rot=lambda p,q:(-q+p,p); rot=lambda p,q:(p-q,p); conj=lambda p,q:(p-q,-q); m=6
    else: rot=lambda p,q:(-q,p); conj=lambda p,q:(p,-q); m=4
    def cls(b):
        o=set();c=b
        for _ in range(m): o.add(c);o.add(conj(*c));c=rot(*c)
        return min(o),(2 if len(o)==m else 4)
    B=[(p,q) for p in range(-9,10) for q in range(-9,10)]
    C={b:cls(b) for b in B if b!=(0,0)}
    level={((0,0),):0};best={}
    for k in range(2,kmax+1):
        new={}
        for S in level:
            cl={C[(x[0]-y[0],x[1]-y[1])] for x in S for y in S if x!=y}
            cand={(x[0]+p,x[1]+q) for x in S for p in range(-2,3) for q in range(-2,3)}-set(S)
            for c in cand:
                try: c2=cl|{C[(c[0]-y[0],c[1]-y[1])] for y in S}
                except KeyError: continue
                W=tuple(sorted(S+(c,)));o=W[0];W=tuple((x-o[0],y-o[1]) for x,y in W)
                new[W]=sum(w for _,w in c2)
        level=dict(sorted(new.items(),key=lambda t:t[1])[:beam])
        W,v=next(iter(level.items()));print(lat,k,v,round(v/k,4),W if k<9 else '')
run('tri',14);run('sq',12)
