"""Recompute release subtotals. Use after extract.py has checked the digest."""
import gzip,csv,sys
from collections import Counter
C=set(open('cohort.txt').read().split())
G={p:('C' if p in C else 'E' if h=='2' else 'Z' if z!='0' else h)
   for p,a,z,h,j in csv.reader(gzip.open('universe.csv.gz','rt'))}
N=Counter();seen=set()
for line in gzip.open(sys.argv[1],'rt'):
    p=line[:15];N[G[p]]+=1;seen.add(p)
print('patterns',Counter(G.values()))
print('rows',N)
print('occupied',Counter(G[p]for p in seen))
assert N=={'0':1509456,'1':139556,'C':2668,'Z':2084}
