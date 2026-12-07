"""Exact complex test (msolve, Groebner basis mod p) on 7-point 8-colour patterns: some realizable ones
(subsets of the triangular lattice) and some random candidates that pass the 4- and 5-point tables."""
import json, random, time, os, sys, itertools
os.environ['GEN_MAXCOL']='8'
import realize, gen
from patlib import canon, rgf
sys.path.insert(0,'lattice'); from cyclo import Ring
random.seed(2)
m=json.load(open('lattice/out/tri25.pts.json')); K=Ring(m['M']); P=m['pts']
lines=[list(map(int,l.split())) for l in open('lattice/out/tri25_6_19.txt') if l.startswith('7 ')]
real7=[]
for a in random.sample(lines,4):
    S=a[1:]; real7.append(rgf([tuple(K.norm2(K.sub(P[S[i]],P[S[j]]))) for i,j in itertools.combinations(range(7),2)]))
L={j:[tuple(c) for c in json.load(open(f'lv8/L{j}.json'))['patterns']] for j in (4,5)}
tables={j:gen.lookup_table(j,set(L[j])) for j in (4,5)}
class Yes:
    def __contains__(s,c): return True
S6=json.load(open('lv8/sample6.json'))['sample']; par=[tuple(c) for c,r,t in S6 if r and max(c)+1==8]
ext=gen.Extender(7,tables,{6:Yes()}).extend(random.choice(par))
cand=[c for c in random.sample(ext,40) if max(c)+1==8][:4]
for name,group in (('lattice',real7),('candidate',cand)):
    for c in group:
        for meth in ('coords','gram'):
            t=time.time()
            try: r=realize.complex_realizable(7,c,meth,timeout=150)
            except Exception: r='timeout'
            print(name, max(c)+1, meth, r, round(time.time()-t,2), flush=True)
