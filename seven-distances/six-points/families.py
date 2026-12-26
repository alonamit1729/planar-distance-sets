"""families6_7.txt.gz: one real configuration for each of the 9,093 patterns with a family, from the component data.
Usage: python3 families.py [DIR]   (DIR holds the curve files, default data/)"""
import gzip,json,itertools,sys,os,numpy as np
DIR=sys.argv[1] if len(sys.argv)>1 else os.path.join(os.path.dirname(os.path.abspath(__file__)),'data')
E6=list(itertools.combinations(range(6),2))
R={}
for f in ('six-points-curves.jsonl.gz','curves-zero-minors.jsonl.gz','hard.jsonl.gz'):
    for l in gzip.open(os.path.join(DIR,f),'rt'):
        r=json.loads(l); R[''.join(map(str,r['col']))]=r
def coords(pat,v):
    d={e:v[int(c)] for e,c in zip(E6,pat)}; D=lambda i,j: 0 if i==j else d[(min(i,j),max(i,j))]
    G=np.array([[(D(0,i)+D(0,j)-D(i,j))/2 for j in range(1,6)] for i in range(1,6)])
    w,U=np.linalg.eigh(G); X=U[:,-2:]*np.sqrt(np.maximum(w[-2:],0)); P=np.vstack([[0,0],X])
    return P,w
out=[];bad=[]
for k,r in sorted(R.items()):
    cs=[c for c in r['comps'] if c.get('real_psd')]
    if not cs: continue
    m=max(c['dim'] for c in cs); c=[c for c in cs if c['dim']==m and c.get('point')][0]
    v=[1.0]+[float(x) for x in c['point'][0]]
    P,w=coords(k,v); dd=np.array([np.sum((P[i]-P[j])**2) for i,j in E6])
    err=max(abs(dd[a]-v[int(ch)]) for a,ch in enumerate(k)); sep=min(abs(a-b) for a,b in itertools.combinations(v,2))
    if err>1e-8 or sep<1e-6 or w[-3]<-1e-8 or abs(w[-3])>1e-8: bad.append((k,err,sep,w[-3]))
    out.append(f'{k} {m} '+' '.join('%.12g,%.12g'%tuple(p) for p in P))
print(len(out),'patterns; sample points with two values closer than 1e-6 or off the plane:',bad)
hdr='''# Planar six-point sets with exactly seven distinct distances: the 9,093 distance patterns that have a continuous family
# (planar-distance-sets, seven-distances/six-points). One pattern per line:
#   PATTERN DIM POINT POINT ...
# PATTERN: the class (0..6) of each of the 15 pairs 01 02 03 04 05 12 13 14 15 23 24 25 34 35 45, as in rigid6_7.txt.gz.
# DIM: the largest dimension (1 or 2) of a family of real configurations with this pattern, up to similarity.
# POINT: x,y of the six points of one real configuration in a family of that dimension, with the squared distance of class 0
# equal to 1 (from a point that msolve found on the family; 12 significant digits). Its seven distances are distinct.
'''
with gzip.open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'families6_7.txt.gz'),'wt') as f: f.write(hdr+'\n'.join(out)+'\n')
