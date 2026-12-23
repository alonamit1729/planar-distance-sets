"""Union of all runs (rigid.jsonl, mem.jsonl, *.pkl, written by the other programs), and comparison with the table's list for the cell (13,7)."""
import json,pickle,collections,sys
from core import *; import hits as hh
import sympy as sp
TAB=os.path.join(R,'..','..','affinemess-website','tools','fixed-distances','data','applet_data.json')
S=collections.defaultdict(set); H=[]; cores=collections.Counter(); own=collections.defaultdict(set); npat=0
ev=lambda s: eval(s,{'Fraction':Fraction})
for l in open('rigid.jsonl'):
    r=json.loads(l); npat+=1; cores[r['d']]+=r['cores']; H+=r['hits']; own[r['d']]|=set(r['own'])
    for x in r['shapes']: S[ev(x)].add('rigid')
fam=set(); nm=nr=0
for l in open('mem.jsonl'):
    r=json.loads(l); nm+=1; nr+=r['cores']; H+=r['hits']; fam.add((r['i'],r['j']))
    for x in r['shapes']: S[ev(x)].add('family')
for f in ('nfr7','nf417','nf715','hexslide'):
    a,h=pickle.load(open(f+'.pkl','rb')); H+=h
    for x in a: S[x].add(f)
print('rigid patterns',npat,'realisations',dict(cores),'similarity classes',{d:len(v) for d,v in own.items()}); print('family values',nm,'realisations',nr,'curves',len(fam))
print('irrational choices not excluded:',len(H),collections.Counter(map(hh.fp,H)))
t=sp.Symbol('t'); num={}
def val(a):
    if a[0]=='Q': return float(a[1])
    if a not in num: num[a]=float(sp.Poly([sp.Rational(c.numerator,c.denominator) for c in a[0]],t).real_roots()[a[1]].evalf(20))
    return num[a]
kinds=collections.Counter(tuple(round(val(a),3) for a in k[0]) for k in S)
for k,v in sorted(kinds.items(),key=lambda x:-x[1]): print(v,len(k),k)
seven={(tuple(round(val(a),4) for a in k[0]),k[1]) for k in S if len(k[0])==7}
T=set()
for x in json.load(open(TAB))['cats']['13,7']['items']:
    r=x['ratios']; o=sorted(range(len(r)),key=lambda i:r[i]); rk={c:i for i,c in enumerate(o)}
    T.add((tuple(round((r[i]/r[o[0]])**2,4) for i in o),fd.canonical(tuple(rk[c] for c in x['cls']),named=True)))
near=lambda a,b: a[1]==b[1] and all(abs(x-y)<2e-3 for x,y in zip(a[0],b[0]))
print('exactly seven distances:',len(seven),'table:',len(T),'only here:',[a for a in seven if not any(near(a,b) for b in T)][:3],'only in table:',[b[0] for b in T if not any(near(a,b) for a in seven)])
# independent checks
lat={k for k in S if k[0]==tuple(('Q',Fraction(v)) for v in (1,3,4,7,9,12,13))}
found=fd.sets_with_distances([1,3,4,7,9,12,13],13)                      # a direct search inside the triangular lattice distances
direct={fd.canonical(k,named=True) for k,c in found.items() if len(c.distances())==7}
print('lattice sets, direct search:',len(direct),'same as here:',direct=={k[1] for k in lat})
R14=json.load(open(R+'/fourteen/result.json'))['sets']; sub=set()
for x in R14:
    C=fd.Configuration([(Fraction(a),Fraction(b)) for a,b in x['points']],*(Fraction(x[c]) for c in 'ABC'))
    for q in range(14):
        X=fd.Configuration(C.points[:q]+C.points[q+1:],C.A,C.B,C.C); sub.add(ff.shape_key(X,0,None))
print('14-point lattice sets minus a point:',len(sub),'all here:',sub<=set(S))
json.dump(sorted([[ [str(a[1]) if a[0]=='Q' else [[str(c) for c in a[0]],a[1]] for a in k[0]], list(k[1]), sorted(v)] for k,v in S.items() if len(k[0])==7],key=str),open('result.json','w'))
