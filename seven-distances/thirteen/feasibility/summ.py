import json,sys,collections
L=[json.loads(l) for l in open(sys.argv[1])]; print(len(L),'patterns, cores',sum(r['cores'] for r in L),'cpu',round(sum(r['t'] for r in L)),collections.Counter(r['stage'] for r in L),'hits',sum(r['hits'] for r in L),'shapes',len({s for r in L for s in r['shapes']}))
by=collections.defaultdict(list)
for r in L: by[r['d']].append(r)
for d,v in by.items():
    ts=sorted((x['t'] for x in v),reverse=True); print('d',d,'n',len(v),'cores',sum(r['cores'] for r in v),'mean/pattern %.2f'%(sum(ts)/len(v)),'top',[round(x,1) for x in ts[:8]],'degs',sorted(collections.Counter(g for r in v for g in r['deg']).items()))
for r in L:
    if r['stage']!='done' or r['hits']: print(r['i'],r['d'],r['stage'],r['hits'])
