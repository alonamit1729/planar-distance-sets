"""Recheck off-field completions without trusting rigid.jsonl hit selection.

Default: all committed rigid patterns. --pattern 0 reproduces the reported
hexagonal exception. Exact multiquadratic choices are counted by identity;
unresolved nonrational interval choices cause an error, not a success.
"""
import argparse, collections, json
from rigid import *
from certified_extensions import certified_choices, rational_shape

def check(i, pr):
    count=collections.Counter(); keys=set()
    for s in r13.sols(r13.L7[i],pr):
        roots=s.embeddings
        if not roots: continue
        K=fd.place(s.pattern,s.lengths); b=TOTAL-len(K.distances())
        good,irr,_=candidates(K,b,s.field)
        for r in roots:
            ch=certified_choices(K,b,s.field,r,good,irr,NEED)
            if s.field and ch: raise ArithmeticError(('unresolved interval choices',i,r,len(ch)))
            for p in ch:
                k=rational_shape(K,p,fd,ff); keys.add(k); count[len(k[0])]+=1
    return count,keys

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--pattern',type=int,action='append'); a=ap.parse_args()
    S=json.load(open(T13+'/solutions7.json')); ids=a.pattern if a.pattern is not None else sorted(map(int,S))
    counts=collections.Counter(); shapes=set()
    for i in ids:
        n,keys=check(i,S[str(i)]); counts.update(n); shapes.update(keys)
        if n: print('pattern',i,'exact choices',dict(n),'shapes',len(keys),flush=True)
    print('patterns',len(ids),'exact choices',dict(counts),'shapes',len(shapes))
