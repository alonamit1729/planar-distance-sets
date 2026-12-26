import gzip,json,pickle
from collections import Counter,defaultdict
from pat import canp
from flint import arb
D=defaultdict(list); st={}
for l in gzip.open('merged_solutions.jsonl.gz','rt'):
    r=json.loads(l)
    if r[1]<=4:
        st[r[0]]=r[3]
        for cf in r[5]: D[r[0]].append([float(x) for x in cf])
C={''.join(map(str,r['col'])):r for r in map(json.loads,gzip.open('aws/six-points-curves.jsonl.gz','rt'))}
for k,r in C.items():
    if k in st:
        st[k]='posdim:'+r['status'][:12]
        for cf in r.get('rigid',[]): D[k].append([float(x) for x in cf])
S=pickle.load(open('classes.pkl','rb')); res=Counter(); used=Counter(); ex=[]
for c,g in S:
    if g['n']!=7: continue
    k=''.join(map(str,canp(g['rank'])))
    v=[arb(1)]+[arb(x) for x in g['s']]; key=[float(x/v[-1]) for x in v]
    ok=any(max(abs(a-b) for a,b in zip(key,cf))<1e-9 for cf in D.get(k,[]))
    res[(st.get(k,'NOPATTERN'),ok)]+=1
    if ok: used[k]+=1
    elif len(ex)<5 and st.get(k)=='zerodim': ex.append((k,key,D.get(k)))
print(res); print(ex)
# direct configs not in extension
extra=sum(max(0,len(D[k])-used[k]) for k in D if st[k] in ('zerodim',) or st[k].startswith('posdim'))
print('direct configs in min5<=4 patterns not matched by extension',extra)
bad=[(c,g) for c,g in S if g['n']==7 and st.get(''.join(map(str,canp(g['rank']))))=='empty']
print(len(bad)); c,g=bad[0]; print(g['rank'],g['s'],g['from'],g['deg'])
print(Counter(list(g['from'])[0][0] for c,g in bad), Counter(len(set(g['rank'])) for c,g in bad))
pickle.dump(bad,open('bad2.pkl','wb'))
