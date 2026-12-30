import csv,gzip,random,hashlib,sys
from pathlib import Path
def strata():
    C=set(Path('cohort.txt').read_text().splitlines())
    assert len(C)==9160
    G=[[],[]];n=0;z0=0;empty=0;prev=''
    for p,a,z,h,j in csv.reader(gzip.open('universe.csv.gz','rt')):
        assert prev<p
        n+=1;prev=p
        if p in C:C.remove(p);continue
        if h=='2':empty+=1;continue
        if z!='0':z0+=1;continue
        G[int(h)].append(p)
    assert not C and (n,empty,z0)==(579529,63857,2029)
    assert list(map(len,G))==[446806,57677]
    return G
def pick(G):
    for g,n in enumerate([1024,256]):
        for p in random.Random(672901+g).sample(G[g],n):
            yield g,p
if __name__=='__main__':
    G=strata()
    for g,p in (pick(G) if '--all' not in sys.argv else ((i,p) for i,L in enumerate(G) for p in L)):
        print(g,p)
