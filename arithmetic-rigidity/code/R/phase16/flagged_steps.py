# R phase 16: the three flagged steps of Theorem 15.2 (N-phase15), checked independently.
from mpmath import mp, mpf, quad, acosh, sqrt, log, sinh, cosh, exp, factorial
mp.dps = 30
def I_def(k):
    f = lambda r: 16*r**3*acosh((1-(1+k*k)*r*r)/(2*k*r*r))
    b = 1/(1+k)
    return quad(f, [0, b/4, b/2, 3*b/4, 0.99*b, b])
def I_parts(k):
    p=(1+k)**2; r=(1-k)**2
    # substitute w=(1-v^2)/p to remove the endpoint singularity
    g = lambda v: 4*((1-v*v)/p)*(2*v/p)/(v*sqrt(1-r*(1-v*v)/p))
    return quad(g,[0,1])
def I_closed(k):
    x=-log(k)
    return 4*((1+k*k)*x-(1-k*k))/(1-k*k)**3
print("kappa   I_def            I_parts          I_closed         6*I/(1+k^-4)")
worst=0
for k in [mpf(s) for s in ('0.999','0.9','0.75','0.5','0.3','0.1','0.02','0.001')]:
    a,b,c=I_def(k),I_parts(k),I_closed(k)
    worst=max(worst,abs(a-c),abs(b-c))
    print(k, a, b, c, 6*c/(1+k**-4))
print("max abs deviation:",worst)
print("I(1) by Step 5 integral (should be 1/3):", quad(lambda r:16*r**3*acosh(1/(2*r*r)-1),[0,mpf(1)/4,mpf(1)/2]))
# one-set integral
print("int v sinh v/cosh^5 v =", quad(lambda v: v*sinh(v)/cosh(v)**5,[0,2,10,40]), " (1/6)")
# final function phi(x)=6 (x cosh x - sinh x)/(2 sinh^3 x cosh 2x) <= 1
m=0
for i in range(1,40001):
    x=mpf(i)/2000
    v=6*(x*cosh(x)-sinh(x))/(2*sinh(x)**3*cosh(2*x)); m=max(m,v)
print("sup over x in (0,20] of 6*min-bound/c^2:",m)
# series proof of 3(x cosh x - sinh x) <= sinh^3 x : coefficient of x^(2n+1)/(2n+1)!
#  lhs: 6n ; rhs: (3^(2n+1)-3)/4.  Need 24n+3 <= 3^(2n+1).
print("series coefficients (n, 6n, (3^(2n+1)-3)/4):",[(n,6*n,(3**(2*n+1)-3)//4) for n in range(1,7)])
assert all(24*n+3<=3**(2*n+1) for n in range(1,2000))
