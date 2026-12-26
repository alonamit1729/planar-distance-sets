import gzip,json,itertools,math,numpy as np
from collections import Counter,defaultdict
from pat import canp
from compare import pt   # loads classes.pkl too; fine
E6=list(itertools.combinations(range(6),2))
T='../../../../affinemess-website/tools/fixed-distances/'
st={};D=defaultdict(list)
for l in gzip.open('merged_solutions.jsonl.gz','rt'):
    r=json.loads(l); st[r[0]]=r[3]
    for cf in r[5]: D[r[0]].append(np.array([float(x) for x in cf]))
for f in ['aws/six-points-curves.jsonl.gz']:
    for l in gzip.open(f,'rt'):
        r=json.loads(l); k=''.join(map(str,r['col'])); st[k]='posdim:'+r['status'][:7]+(':fam' if any(c['real_psd'] for c in r.get('comps',[])) else ':nofam')
        for cf in r.get('rigid',[]): D[k].append(np.array([float(x) for x in cf]))
for l in open('zm_cv0.jsonl').readlines()+open('zm_cv1.jsonl').readlines():
    r=json.loads(l); k=''.join(map(str,r['col'])); st[k]='posdim:'+r['status'][:7]+(':fam' if any(c['real_psd'] for c in r.get('comps',[])) else ':nofam')
c=Counter(); miss=[]
for l in gzip.open(T+'data/catalogs/d7/n6.txt.gz','rt'):
    if l[0]=='#': continue
    w=l.split(); P=[pt(w[1],s) for s in w[2:]]
    d=np.array([abs(P[i]-P[j])**2 for i,j in E6]); s=np.sort(d)
    grp=np.concatenate([[0],np.cumsum(np.diff(s)>1e-8*s[-1])]); assert grp[-1]==6,l
    vals=np.array([s[grp==g][0] for g in range(7)])/s[-1]
    rank=[int(np.argmin(abs(vals-x/s[-1]))) for x in d]
    k=''.join(map(str,canp(rank))); S=st.get(k,'?')
    found=any(abs(v-vals).max()<1e-8 for v in D.get(k,[]))
    c[(w[0][0],S,found)]+=1
    if w[0][0]=='R' and not found and not S.startswith('posdim'): miss.append(l[:200])
for k,v in sorted(c.items()): print(k,v)
print(len(miss)); print(miss[:5])
