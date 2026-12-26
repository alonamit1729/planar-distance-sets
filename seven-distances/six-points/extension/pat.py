import itertools,numpy as np
E6=list(itertools.combinations(range(6),2)); I6={e:i for i,e in enumerate(E6)}
PERM=np.array([[I6[tuple(sorted((p[i],p[j])))] for i,j in E6] for p in itertools.permutations(range(6))])
def canp(col):
    A=np.asarray(col)[PERM]; n=A.max()+1
    # restricted-growth relabelling: first position of each colour
    first=np.stack([(A==c).argmax(1) for c in range(n)],1); r=np.argsort(np.argsort(first,1),1)
    B=np.take_along_axis(r,A,1); w=16**np.arange(14,-1,-1,dtype=object) if n>8 else 8**np.arange(14,-1,-1)
    return tuple(int(x) for x in B[(B@w).argmin()])
def fivemin(col): 
    return min(len({c for (i,j),c in zip(E6,col) if v not in (i,j)}) for v in range(6))
