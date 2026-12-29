#!/usr/bin/env python3
"""Exact finite sanity checks for Two-orientations.tex. No packages needed.
Run: python3 verify_cycles.py. These tests are not a proof for arbitrary stars.
"""
from itertools import product
from fractions import Fraction
if not __debug__:
    raise SystemExit("Run without -O.")

def parity(k):
    """Set E_0 and B_j to have the same source. Work in the free abelian
    group on target LABELS. On a cycle U_l-U_(l+1)=T(E_l)-T(B_l).
    Test arbitrary identifications of the 2k target labels over alphabet
    {0,1,2}, provided T(E_0) and T(B_j) have different labels.
    """
    cases=0
    for t in product(range(3),repeat=2*k):
        for j in range(k):
            if t[0]==t[2*j+1]:
                continue
            # The relation has T(E0)-T(Bj) on the left,
            # 2*(U0-U_(j+1)) on the right.
            v=[0,0,0]
            v[t[0]]+=1
            v[t[2*j+1]]-=1
            if j+1<=k-j-1:
                path,sign=range(j+1),1
            else:
                path,sign=range(j+1,k),-1
            for l in path:
                v[t[2*l]]-=2*sign
                v[t[2*l+1]]+=2*sign
            assert sum(v)==0
            assert sum(x%2 for x in v)==2
            assert 2<=sum(abs(x) for x in v)<=2*k+2
            cases+=1
    assert cases==k*2*3**(2*k-1)
    return cases

def check_grid(m):
    """Enumerate comparisons of directed unit-circle phases at a star.
    The integers represent exponents of exp(i*t), in units of half-angles.
    Partitioning the source and target into length classes can only
    remove edges, so allow all comparisons here.
    """
    # Distinct coordinates on the two sides are represented by integer
    # vectors. Linear independence is unnecessary for the equality tests.
    labels=[(1,i,i*i) for i in range(m)]
    def comb(x,y,s):
        return tuple(b+s*a for a,b in zip(x,y))
    edges={}
    for i,j in product(range(m),repeat=2):
        x,y=labels[i],labels[j]
        u=comb(x,y,-1)
        v=comb(x,y,1)
        assert tuple(b-a for a,b in zip(u,v))==tuple(2*t for t in x)
        assert tuple(b+a for a,b in zip(u,v))==tuple(2*t for t in y)
        assert (u,v) not in edges
        edges[u,v]=(i,j)
    return len(edges)

def forest_test(source,target):
    parent={}
    def root(x):
        parent.setdefault(x,x)
        while parent[x]!=x:
            parent[x]=parent[parent[x]]
            x=parent[x]
        return x
    cycles=0
    for s,t in product(source,target):
        x=root(('U',t-s)); y=root(('V',t+s))
        if x==y:
            cycles+=1
        else:
            parent[x]=y
    return cycles

def divisor_rank(n):
    """Full difference classes for p_i(t)=t^i. Instead of factoring over
    C use order at a primitive k-th root for each k and order at zero.
    For each i the columns are indexed by j != i."""
    def rank(rows):
        basis={}
        for row in rows:
            v=list(map(Fraction,row))
            for a in range(len(v)):
                if not v[a]:
                    continue
                if a not in basis:
                    basis[a]=[x/v[a] for x in v]
                    break
                v=[x-v[a]*y for x,y in zip(v,basis[a])]
        return len(basis)
    ranks=[]
    for i in range(n):
        js=[j for j in range(n) if j!=i]
        R=[[1]*len(js),[min(i,j) for j in js]]
        R += [[int(abs(i-j)%k==0) for j in js] for k in range(1,n)]
        v=rank(R)
        assert v>=max(i,n-1-i)
        ranks.append(v)
    return sum(ranks)

if __name__=='__main__':
    print("Parity tests by half-length")
    for k in range(1,7):
        print(k,parity(k))
    print("Phase identities checked on",check_grid(16),"comparisons")
    # A base much larger than maximal coefficient weight rules out short
    # integer relations including with the zero direction (balanced sums).
    A=[0]+[1000**i for i in range(15)]
    assert forest_test(A,A)==0
    # A cycle really is possible if angle relations are admitted.
    assert forest_test(range(3),range(3))>0
    print("A separated example is a forest; a 3-term progression has a cycle.")
    for n in (5,12,24,40):
        print('Monomial star rank sum including affine row:',n,divisor_rank(n))
    print('All exact checks passed.')
