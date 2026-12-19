# Two-set complex inequality, linear pairing q' = kappa q.
# I(kappa) = 4 int_0^{1/p} w dw / sqrt((1-p w)(1-r w)), p=(1+kappa)^2, r=(1-kappa)^2.
# Need f(kappa) = I(kappa)/(1+kappa^-4) <= 1/6 for all kappa>0 (equality at 1).
from mpmath import mp, quad, sqrt, mpf, acosh, log
mp.dps=30
def I(k):
    p=(1+k)**2; r=(1-k)**2
    # substitute w=(1-u^2)/p to remove endpoint singularity
    return 4*quad(lambda u: ((1-u*u)/p)*(2*u/p)/sqrt(u*u*(1-r*(1-u*u)/p)), [0,1])
def I2(k):  # direct definition, check
    return quad(lambda q: 16*q**3*acosh(max(1,(1-(1+k*k)*q*q)/(2*k*q*q))), [0,1/(1+k)])
for k in [0.01,0.05,0.1,0.2,0.3,0.5,0.7,0.8,0.9,0.95,0.99,1,1.01,1.05,1.1,1.25,1.5,2,3,5,10,100]:
    k=mpf(k); print(float(k), float(I(k)), float(I2(k)), float(I(k)/(1+k**-4)), float(6*I(k)/(1+k**-4)))
