import numpy as np
from scipy import integrate
from math import pi,sqrt,acos
# overlap fraction of unit 4-balls at center distance 2x: cap volume via slicing
def f_direct(x):
    # vol of {|y|<1,|y-2x e1|<1} / (pi^2/2): slices y1 in [2x-1,1] region where y1>=x uses ball1 cap
    g=lambda t:(4/3)*pi*(1-t*t)**1.5  # 3-ball slice volume at height t
    cap,_=integrate.quad(g,x,1)
    return 2*cap/(pi**2/2)
f=lambda x:2/(3*pi)*(3*acos(x)-x*sqrt(1-x*x)*(5-2*x*x))
print(max(abs(f(x)-f_direct(x)) for x in np.linspace(0,1,21)))
e4,_=integrate.quad(lambda x:64*x**3*f(x)**2,0,1); print('e4',e4,1-1024/(135*pi**2))
# 2D disc energy
f2=lambda x:(2/pi)*(acos(x)-x*sqrt(1-x*x))
e2,_=integrate.quad(lambda x:8*x*f2(x)**2,0,1); print('e2',e2,1-16/(3*pi**2))
Phi=lambda t:integrate.quad(lambda x:64*x**3*f(x),0,min(1,t**0.25/2))[0]
print('Phi4(4)',Phi(4),2.5-16/(3*pi),'Phi4(1)',Phi(1),1-9*sqrt(3)/(8*pi))
for t in [0.01,0.1,1,4,10,15.9]:
    print(t,Phi(t),t-0.4*t**1.25, t-32/(15*pi)*t**1.25)
# convexity f(x)<=1-x
print(min(1-x-f(x) for x in np.linspace(0,1,1001)))

# Popular displacements: share of pairs whose difference lies in the t*m most frequent vectors,
# for a full disc (Phi2) and for the four-ball (Phi4).  Proposition 6 of the note needs Phi2 > Phi4.
P4=lambda t:integrate.quad(lambda x:64*x**3*f(x),0,min(1,t**0.25/2))[0]
P2=lambda t:integrate.quad(lambda x:8*x*f2(x),0,min(1,t**0.5/2))[0]
ts=np.linspace(1e-4,15.999,4000)
g=[P2(t)-P4(t) for t in ts]
print('min Phi2-Phi4 on (0,16):',min(g))
print('largest gap:',max((P2(t)-P4(t),t) for t in [i/20 for i in range(1,320)]))
for t in [0.25,0.5,1,2,2.25,3,4,8]:
    print(t, round(P2(t),4), round(P4(t),4))
