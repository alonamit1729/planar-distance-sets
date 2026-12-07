"""Time msolve's exact complex-realizability test (Groebner basis mod p, Rabinowitsch saturation)
on random six-point candidates, by number of colours."""
import json, random, sys, time, os
import realize
d=int(sys.argv[1]); per=int(sys.argv[2]); TO=float(sys.argv[3])
raw=json.load(open(f'lv{d}/raw6.json'))['patterns']
random.seed(5); random.shuffle(raw)
res={}
for k in range(4,d+1):
    S=[tuple(c) for c in raw if max(c)+1==k][:per]
    for c in S:
        t=time.time()
        try: r=realize.complex_realizable(6,c,'gram',timeout=TO); 
        except Exception as e: r='timeout'
        res.setdefault(k,[]).append((r,round(time.time()-t,2)))
    print(k, res[k], flush=True)
json.dump({str(k):v for k,v in res.items()},open(f'lv{d}/mstime6.json','w'))
