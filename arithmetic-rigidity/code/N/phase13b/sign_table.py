# N phase 13b: B2(e,l,s) = (1/2pi)(48/pi^2)^e (3/pi)^l (72/pi^4)^s * 2 * sup_c c^s/l! * ( l*arsinh( (1/2)(2^-e (2cosh(c/2))^(-2s))^(1/l) ) )^l
# (Theorem 13b.1: sign sublattice Lambda_+ and N(t-2)); compare with phase 9 B(e,l,s).
import math
def B(e,l,s,new):
    pre=(1/(2*math.pi))*(48/math.pi**2)**e*(3/math.pi)**l*(72/math.pi**4)**s
    best=0
    cs=[0.0] if s==0 else [0.02*k for k in range(1,400)]
    for c in cs:
        h=c/2 if new else c
        lg=(-e*math.log(2)-2*s*math.log(2*math.cosh(h)))/l
        v=s*math.log(c) if s else 0.0
        v+=l*math.log(l*math.asinh(0.5*math.exp(lg)))-math.lgamma(l+1)
        best=max(best,math.exp(v))
    return pre*best*(2 if new else 1)
T=(0.9467,0.6127)
print("constants: 24/pi^2 =",24/math.pi**2," per complex place, closed form: old",max((72/math.pi**4)*0.9624*c/(2*math.cosh(c))**2 for c in [k/1000 for k in range(1,3000)])," new",max((72/math.pi**4)*0.9624*c/(2*math.cosh(c/2))**2 for c in [k/1000 for k in range(1,4000)]))
for s in range(0,5):
    print("s =",s)
    for e in range(1,16):
        old=[l for l in range(1,400) if B(e,l,s,False)<T[0]]
        new=[l for l in range(1,400) if B(e,l,s,True)<T[0]]
        new2=[l for l in range(1,400) if B(e,l,s,True)<T[1]]
        f=lambda L: "none" if not L else f"{L[0]}..{L[-1]}" + ("" if len(L)==L[-1]-L[0]+1 else " (gaps)")
        print(f"  e={e:2d}: uncovered l at 0.9467: phase 9 {f(old):>8}; now {f(new):>8}; at 0.6127 now {f(new2):>8};  min_l B2 = {min(B(e,l,s,True) for l in range(1,60)):.4f}")
        if not old and not new: break
