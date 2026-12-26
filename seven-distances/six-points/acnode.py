"""Singular points on the curves: is each one an isolated real point (a rigid set) or on a real branch?
For every listed singular point v (curves6/curves7 output, comps[i]['sing']), slice the variety of the pattern's minors
with a hyperplane through v offset by +-1e-7, in two random directions, and record the distance from v to the nearest real
point of the slice. A real branch through v gives distances of about 1e-7 or less.
usage: python3 acnode.py SHARD NSHARDS POINTS.json   (POINTS.json: [[pattern col, component index, real_psd, points], ...])"""
import sys,json,random
import curves6 as C, mpmath as mp, sympy as sp
from fractions import Fraction
mp.mp.dps=60
L=json.load(open(sys.argv[3])); sh,ns=int(sys.argv[1]),int(sys.argv[2]); out=open(f'acnode_{sh}.jsonl','w')
for n,(col,i,rp,pts) in enumerate(L):
    if n%ns!=sh: continue
    J=C.gb(C.ms(C.SN,C.minors(tuple(col)),['-g','2']))
    rng=random.Random(n); res=[]
    for p in pts:
        v=[mp.mpf(x) for x in p]; best=[]
        for trial in range(2):
            a=[rng.randint(-9,9) for _ in range(6)]; c=sum(ai*vi for ai,vi in zip(a,v))
            for sgn in (1,-1):
                cq=Fraction(mp.nstr(c+sgn*mp.mpf('1e-7'),40)); 
                lin=C.ex(sum(cq.denominator*ai*sv for ai,sv in zip(a,C.S))-cq.numerator)
                r=C.realpts(J+[lin],300)
                d=min([mp.sqrt(sum((x-y)**2 for x,y in zip(w,v))) for w in r] or [mp.inf]) if isinstance(r,list) else mp.inf
                best.append(float(d))
        res.append(best)
    out.write(json.dumps([col,i,res])+'\n'); out.flush()
