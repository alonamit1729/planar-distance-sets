"""Number of colour patterns on n points with at most d colours, with no pruning at all:
set partitions of the C(n,2) pairs into at most d classes (this already identifies colourings that
differ by renaming colours), divided by n! for renumbering the points (Burnside: a lower bound,
accurate once most patterns have no symmetry)."""
from math import comb, factorial, log10
from functools import lru_cache
@lru_cache(None)
def S(m,k):
    if m==k: return 1
    if k==0 or m<k: return 0
    return k*S(m-1,k)+S(m-1,k-1)
def count(n,d): return sum(S(comb(n,2),k) for k in range(1,d+1))/factorial(n)
if __name__=='__main__':
    for n in range(4,21):
        print(n, ' '.join('%.2e'%count(n,d) for d in (6,7,8)), ' log10 d=8: %.1f'%log10(count(n,8)))
