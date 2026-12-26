"""Planarity polynomials for the rank search: for every 6-tuple of ranks (ab,ac,ad,bc,bd,cd) in 1..8, up to relabelling, the Gram
determinant as a cubic in the gaps x_1..x_8, without its one-signed factors.  Lines: ranks, then
  'X' (never zero), '0' (always zero), or  nterms (e1..e8 coefficient)*"""
import sys
from itertools import product, permutations, combinations
import flint
R=8
C=flint.fmpz_mpoly_ctx.get(('x',R),'lex'); X=C.gens()
S=[None]+[sum(X[:r],C.from_dict({})) for r in range(1,R+1)]
P=list(combinations(range(4),2)); ix={p:i for i,p in enumerate(P)}
perms=[tuple(ix[tuple(sorted((s[a],s[b])))] for a,b in P) for s in permutations(range(4))]
def onesign(f):
    c=[int(v) for v in f.to_dict().values()]
    return all(v>0 for v in c) or all(v<0 for v in c)
n=0
for r in product(range(1,R+1),repeat=6):
    if any(tuple(r[i] for i in p)<r for p in perms): continue
    ab,ac,ad,bc,bd,cd=(S[t] for t in r)
    a,b,c=2*ab,2*ac,2*ad; d,e,f=ab+ac-bc,ab+ad-bd,ac+ad-cd
    det=a*(b*c-f*f)-d*(d*c-f*e)+e*(d*f-b*e)
    if det==0: print(*r,'0'); continue
    k=[g for g,_ in det.factor()[1] if not onesign(g)]
    if not k: print(*r,'X'); continue
    q=k[0]
    for g in k[1:]: q=q*g
    t=q.to_dict(); print(*r,len(t),*(x for m,v in sorted(t.items()) for x in (*map(int,m),int(v)))); n+=1
