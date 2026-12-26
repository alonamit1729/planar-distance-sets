"""Families of (6,7) from the pentagon, the 34 (5,3) sets and the rigid (5,4) sets (coinciding bisectors)."""
import json,pickle,itertools
from collections import Counter,defaultdict
from pat import canp,E6
E5=list(itertools.combinations(range(5),2)); idx={e:i for i,e in enumerate(E5)}
def row(base,P): 
    m={e:c for e,c in zip(E5,base)}; m.update({(i,5):c for i,c in enumerate(P)}); return [m[e] for e in E6]
def autos(b,D):
    pts=[(float(x),float(y)) for x,y in b['pts']]; col=b['col']   # isometries of the base: colour (=length) preserving permutations
    return [p for p in itertools.permutations(range(5)) if all(col[idx[tuple(sorted((p[i],p[j])))]]==col[e] for e,(i,j) in enumerate(E5))]
def labels(eqpairs,olds,D):
    lab=[None]*5
    for i,c in olds: lab[i]=c
    n=D
    for i in range(5):
        if lab[i] is None:
            mate=next((j for a,b in eqpairs for i2,j in ((a,b),(b,a)) if i2==i and lab[j] is not None),None)
            if mate is not None: lab[i]=lab[mate]
            else: lab[i]=n; n+=1
    return tuple(lab)
def norm(lab,D):
    m={}; return tuple(c if c<D else m.setdefault(c,D+len(m)) for c in lab)
def main():
    fams=[]
    B=json.load(open('base53.json')); X={k:(l,s) for k,_,l,s in pickle.load(open('ext53.pkl','rb'))}
    for k,b in enumerate(B):
        A=autos(b,3); lines=X[k][0]; dbl={i for p in lines for i in p}; seen=set()
        L=[labels([E5[e]],[],3) for e in range(10) if e not in dbl]+[labels([],[(i,c)],3) for i in range(5) for c in range(3)]
        for lab in L:
            o=min(norm([lab[p[i]] for i in range(5)],3) for p in A)
            if o in seen: continue
            seen.add(o); fams.append(('53',k,o,canp(row(b['col'],o)),max(o)+1))
    B=json.load(open('base54.json'))
    for k,_,lines,s in pickle.load(open('ext54.pkl','rb')):
        if not lines: continue
        b=B[k]; A=autos(b,4); seen=set()
        for I,J in lines:
            lab=labels([E5[I],E5[J]],[],4); o=min(norm([lab[p[i]] for i in range(5)],4) for p in A)
            if o in seen: continue
            seen.add(o); fams.append(('54r',k,o,canp(row(b['col'],o)),max(o)+1))
    print(Counter((f[0],f[4]) for f in fams)); print('patterns',len({f[3] for f in fams}),'by base',{t:len({f[3] for f in fams if f[0]==t}) for t in ('53','54r')})
    pickle.dump(fams,open('fam34.pkl','wb'))
    # patterns with a flexible (5,4) base
    F=json.load(open('../../../../affinemess-website/tools/fixed-distances/cells/fam_5_4.json')); pats=defaultdict(list)
    for f in F:
        for lab in itertools.product(range(7),repeat=5):
            if len(set(lab)|set(range(4)))==7 and norm(lab,4)==lab: pats[canp(row(f['col'],lab))].append((f['idx'],lab))
    print('patterns over flexible (5,4) types:',len(pats)); json.dump(sorted(map(list,pats)),open('flex_pats.json','w'))
if __name__=='__main__': main()
