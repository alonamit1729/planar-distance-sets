# R phase 16: Corollary 15.4 of N-phase15 recomputed from the stated inputs, exact formulas.
#   kappa_K^2 = 4^l 36^s m_K^2 ;  thresholds 0.973^2 = 0.946729 (strong), 0.783^2 = 0.613089 (weak).
#   l = 0:  kappa^2 >= (1/(pi w)) (48/pi^2)^e (1296/pi^4)^s prod t' Reg^1
#           Reg^1 >= delta^s/s!   (Minkowski, l^1 ball),  delta <= log M(u) for all non-torsion u in U^1
#   t' >= 3*sqrt(3)/4 = 1.29904 for odd e (Lemma C), w <= max{w even: phi(w) | 2g, phi(w) < 2g}.
#   delta: log(1.17628) if 2g <= 20 [memory-quoted tables]; Voutier beyond, in two readings:
#          V1: log M > (1/4)(loglog d/log d)^3        V2: M > 1 + (1/4)(loglog d/log d)^3
from math import pi, log, sqrt, factorial
S=0.973**2; Wk=0.783**2
print("thresholds: strong %.6f weak %.6f"%(S,Wk))
def phi(n):
    r=n;p=2;m=n
    while p*p<=m:
        if m%p==0:
            while m%p==0:m//=p
            r-=r//p
        p+=1
    if m>1:r-=r//m
    return r
def wmax(deg): return max(w for w in range(2,40*deg+10,2) if deg%phi(w)==0 and phi(w)<deg)
A=48/pi**2; C=1296/pi**4; tp=3*sqrt(3)/4
def vout(D,form):
    y=0.25*(log(log(D))/log(D))**3
    return y if form==1 else log(1+y)
def delta(deg,form,tables=20):
    c=[log(1.17628)] if tables>=2 else []
    if deg>tables: c+= [vout(D,form) for D in range(max(tables+1,2),deg+1)]
    if tables<2: c=[vout(D,form) for D in range(3,deg+1)]
    return min(c)
def kap2(e,s,form=1,tables=20):
    deg=2*e+4*s
    return A**e*C**s*(tp if e%2 else 1.0)*delta(deg,form,tables)**s/factorial(s)/(pi*wmax(deg))
print("(a) l>=1: 0.1344*2.4317*4 = %.4f"%(0.1344*2.4317*4), " ; 36*0.15925 = %.4f"%(36*0.15925))
print("(b) l=0, s=1")
print("  e=1: w<=%d ; prefactor %.4f ; with M>=1.4013: %.4f ; with Lehmer 1.17628: %.4f ; needs M(u)>= %.4f (strong) %.4f (weak)"%(
   wmax(6),A*C*tp/(pi*6),A*C*tp/(pi*6)*log(1.4012683679),A*C*tp/(pi*6)*log(1.17628),
   2.718281828**(S/(A*C*tp/(pi*6))),2.718281828**(Wk/(A*C*tp/(pi*6)))))
print("  e=2: w<=%d ; prefactor %.4f ; with 1.17628: %.4f ; with 1.280638: %.4f; needs M(u)>= %.4f (strong) %.4f (weak)"%(
   wmax(8),A*A*C/(pi*12),A*A*C/(pi*12)*log(1.17628),A*A*C/(pi*12)*log(1.280638),2.718281828**(S/(A*A*C/(pi*12))),2.718281828**(Wk/(A*A*C/(pi*12)))))
for e in (3,4,5,6,7,8):
    deg=2*e+4; w=wmax(deg); t=tp if e%2 else 1
    pre=A**e*C*t/(pi*w)
    print("  e=%d: deg %d, w<=%d, prefactor %.2f; Lehmer: %.2f; needs log M >= %.5f ; Voutier V1 at d=%d: %.5f, V2: %.5f -> Voutier alone %s"%(
      e,deg,w,pre,pre*log(1.17628),S/pre,deg,vout(deg,1),vout(deg,2),"suffices" if min(vout(D,2) for D in range(3,deg+1))*pre>=S else "does NOT suffice"))
print("     (without t' at e=3: 36*2.197/6 = %.2f ; e=4: 36*13.50/18 = %.2f)"%(36*2.197/6,36*13.5/18))
print("(c) l=0, s>=2: kappa^2 lower bounds; open signatures (e,0,s)")
for form in (1,2):
    print(" Voutier reading V%d (tables for degree <= 20)"%form)
    for s in range(2,13):
        vals={e:kap2(e,s,form) for e in range(1,400)}
        openS=[e for e in vals if vals[e]<S]; openW=[e for e in vals if vals[e]<Wk]
        assert max(openS)<300
        def fmt(L):
            # compress to ranges
            out=[];i=0
            while i<len(L):
                j=i
                while j+1<len(L) and L[j+1]==L[j]+1: j+=1
                out.append(str(L[i]) if i==j else "%d-%d"%(L[i],L[j])); i=j+1
            return ",".join(out) if out else "none"
        print("  s=%2d  open at 0.973: e in {%s}   open at 0.783: e in {%s}"%(s,fmt(openS),fmt(openW)))
print(" values near the thresholds (V1):")
for (e,s) in ((1,2),(2,2),(3,2),(6,3),(7,3),(8,3),(10,4),(11,4),(12,5),(13,5),(13,6),(14,6)):
    print("   (e,0,s)=(%d,0,%d): deg %d, w<=%d, kappa^2 >= %.4f"%(e,s,2*e+4*s,wmax(2*e+4*s),kap2(e,s)))
print(" same with no tables at all (Voutier V1 only, all degrees >= 3):")
for s in range(1,7):
    vals={e:kap2(e,s,1,tables=0) for e in range(1,300)}
    print("   s=%d: closed at 0.973 for all e >= %d ; at 0.783 for all e >= %d"%(s,1+max([e for e in vals if vals[e]<S],default=0),1+max([e for e in vals if vals[e]<Wk],default=0)))
