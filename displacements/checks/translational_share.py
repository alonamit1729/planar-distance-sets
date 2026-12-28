# Translational share of distance energy in triangular-lattice discs: E(Y) vs Q(Y)=sum_l (#ordered pairs at length l)^2
import sys
from collections import Counter
from math import log
for R in [4,8,12,16,24,32]:
    P=[(a,b) for a in range(-2*R,2*R+1) for b in range(-2*R,2*R+1) if a*a+a*b+b*b<=R*R]
    m=len(P)
    D=Counter((a-c,b-d) for a,b in P for c,d in P)
    E=sum(v*v for v in D.values())
    L=Counter()
    for (x,y),v in D.items():
        L[x*x+x*y+y*y]+=v
    Q=sum(v*v for v in L.values())
    print(m,len(L)-1,f"E/m^3={E/m**3:.4f} Q/m^3={Q/m**3:.3f} 12E/Q={12*E/Q:.4f} sqrt(log m)={log(m)**.5:.3f}")
