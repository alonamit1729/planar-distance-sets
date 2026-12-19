#!/usr/bin/env python3
# N, phase 9: the explicit lower bound B(e,l,s) <= m_K^2 of Theorem N9.2 (l >= 1, kappa >= 2^-e, w_K = 2):
# B = (1/pi)(8/pi)^e 2^-l (2pi)^-s * (1/2)(6/pi)^(e+l)(72/pi^3)^s * 2^s sup_c (l asinh((2^-e (2cosh c)^(-2s))^(1/l)/2))^l c^s / l!
import math
def logB(e,l,s):
    best=-1e300
    cs=[0.0] if s==0 else [0.02*i for i in range(1,200)]
    for c in cs:
        x=0.5*math.exp((-e*math.log(2)-2*s*math.log(2*math.cosh(c)))/l)
        v=l*math.log(l*math.asinh(x))-math.lgamma(l+1)+(s*math.log(c) if s else 0.0)
        best=max(best,v)
    return (-math.log(math.pi)+e*math.log(8/math.pi)-l*math.log(2)-s*math.log(2*math.pi)-math.log(2)+(e+l)*math.log(6/math.pi)+s*math.log(72/math.pi**3)+s*math.log(2)+best)
T1=math.log(0.973**2); T2=math.log((0.7045/0.9)**2)
print("thresholds m_K^2 >=", 0.973**2, "and", (0.7045/0.9)**2)
for s in range(0,4):
    print(f"s={s}")
    for e in range(1,16):
        bad1=[l for l in range(1,400) if logB(e,l,s)<T1]; bad2=[l for l in range(1,400) if logB(e,l,s)<T2]
        mn=min(range(1,400), key=lambda l: logB(e,l,s))
        print(f"  e={e:2d}: min_l B = {math.exp(logB(e,mn,s)):.4g} at l={mn};  B<0.9467 for l in {('none' if not bad1 else (str(bad1) if len(bad1)<6 else f'{bad1[0]}..{bad1[-1]} ('+str(len(bad1))+' values, contiguous: '+str(bad1==list(range(bad1[0],bad1[-1]+1)))+')'))};  B<0.6127 for l in {('none' if not bad2 else (str(bad2) if len(bad2)<6 else f'{bad2[0]}..{bad2[-1]}'))}")
        if not bad1 and e>4+3*s: break
print("s=0 values B(e,l,0):")
for e in (1,2,3): print(" e=%d: "%e+" ".join(f"{math.exp(logB(e,l,0)):.3f}" for l in range(1,17)))
