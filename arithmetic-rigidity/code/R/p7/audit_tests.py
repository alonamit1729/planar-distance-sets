# Reviewer R, phase 7: own tests of D-phase6 sections 3-4.
import numpy as np, math, random, cmath
random.seed(7); np.random.seed(7)
def Phi(k):
    r=math.isqrt(k); out=[]
    for x in range(-r,r+1):
        y2=k-x*x; y=math.isqrt(y2)
        if y*y==y2:
            out.append(complex(x,y))
            if y: out.append(complex(x,-y))
    return out
def S(k,th): return sum(cmath.exp(2j*math.pi*(th*z.conjugate()).real) for z in Phi(k))
def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1
    if n>1: f[n]=f.get(n,0)+1
    return f
# ---- Test 1: identity (3.1) on random norms, random windows, random theta
print("TEST 1: S_n(theta) = (1/4) sum_{y in Phi_n2} S_n1(theta conj y), r(n)=r(n1)r(n2)/4")
bad=0; cnt=0; maxerr=0
while cnt<400:
    n=random.randint(2,3*10**6); f=factor(n)
    if any(p%4==3 and e%2 for p,e in f.items()): continue
    P1=random.choice([5,13,17,29]); P2=random.choice([40,100,300,10**4])
    n1=1
    for p,e in f.items():
        if p%4==1 and P1<=p<=P2: n1*=p**e
    if n1==1: continue
    n2=n//n1; th=complex(random.random(),random.random())
    if random.random()<0.3: th=complex(random.randint(0,6),random.randint(0,6))/complex(random.randint(1,4),random.randint(0,4))
    lhs=S(n,th); rhs=sum(S(n1,th*y.conjugate()) for y in Phi(n2))/4
    err=abs(lhs-rhs); maxerr=max(maxerr,err); cnt+=1
    if err>1e-6 or len(Phi(n))*4!=len(Phi(n1))*len(Phi(n2)): bad+=1
print(f"  {cnt} random (n, window, theta), n1 with repeated primes included; failures {bad}; max |lhs-rhs| = {maxerr:.2e}")
# the coprimality is needed: n1=5, n2=5
th=complex(2**.5,3**.5); print("  non-coprime split 25=5*5: S_25=%.4f, (1/4)sum=%.4f (differ, as expected)"%(S(25,th).real,(sum(S(5,th*y.conjugate()) for y in Phi(5))/4).real))
# ---- Test 2: Lemma R main term (4.4) for random sets Q and assorted a/q
print("TEST 2: |sum rho_Q(y) e(<a/q,y>)| / sum rho_Q   vs  prod_{pi|q}(N pi -1)^-1 (q squarefree product of primes above Q), else 0")
Y=2*10**6; R=math.isqrt(Y)
xs,ys=np.meshgrid(np.arange(-R,R+1),np.arange(-R,R+1),indexing='ij')
m=(xs*xs+ys*ys<=Y)&((xs!=0)|(ys!=0)); xs=xs[m]; ys=ys[m]; n=xs*xs+ys*ys
split=[p for p in range(5,200) if p%4==1 and all(p%d for d in range(2,int(p**.5)+1))]
gp={5:(2,1),13:(3,2),17:(4,1),29:(5,2),37:(6,1),41:(5,4)}
def gmul(a,b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
for trial in range(3):
    Q=[p for p in split if random.random()<0.5]
    rho=np.ones(len(n),bool)
    for p in Q: rho&=(n%p!=0)
    V=np.prod([(1-1/p)**2 for p in Q]); tot=rho.sum()
    print(f"  Q={Q}\n   count/(pi Y V_Q)={tot/(math.pi*Y*V):.4f}")
    X_=xs[rho].astype(float); Y_=ys[rho].astype(float)
    cases=[("pi5",[(gp[5],1)]),("5=pi5*conj",[(gp[5],1),((2,-1),1)]),("pi5^2",[(gp[5],2)]),("pi13",[(gp[13],1)]),("pi5*pi13",[(gp[5],1),(gp[13],1)]),
           ("pi5*pi17",[(gp[5],1),(gp[17],1)]),("3*pi5",[((3,0),1),(gp[5],1)]),("(1+i)*pi13",[((1,1),1),(gp[13],1)]),("pi29*pi37",[(gp[29],1),(gp[37],1)]),("7",[((7,0),1)]),("pi41",[(gp[41],1)])]
    for name,fac in cases:
        q=(1,0); pred=1.0
        for (g,e) in fac:
            for _ in range(e): q=gmul(q,g)
            N=g[0]**2+g[1]**2
            if N in Q and e==1: pred/= (N-1)
            else: pred=0.0
        qc=complex(*q); a=complex(1,0)   # a=1 is coprime to q
        thz=a/qc
        # <theta,y> = Re(theta conj(y)) = th.re*x + th.im*y
        val=abs(np.exp(2j*np.pi*((thz.real*X_)%1.0+(thz.imag*Y_)%1.0)).sum())/tot
        print(f"   q={name:12s} N(q)={q[0]**2+q[1]**2:6d}  ratio={val:.5f}  predicted={pred:.5f}")
    # transition in beta at q=1 and q=pi5: predicted V J(beta)/ (pi Y) * ratio ; J/(pi Y)=J1(2 pi t)/(pi t)
    from scipy.special import j1
    for t in (0.5,1,2,5,20):
        b=t/math.sqrt(Y)
        v1=abs(np.exp(2j*np.pi*(b*0.6*X_+b*0.8*Y_)).sum())/tot
        print(f"   q=1, |beta|sqrtY={t}: ratio={v1:.5f}  |J1(2 pi t)|/(pi t)={abs(j1(2*math.pi*t))/(math.pi*t):.5f}  bound t^-1.5/pi={t**-1.5/math.pi:.5f}")
# ---- Test 3: row-sum bound of section 4.2
print("TEST 3: |T(psi)| <= 3 rho min(3 rho, 1/(sqrt2 ||psi||)),  T = sum_{|y|<=rho} e(<psi,y>)")
worst=0
for _ in range(3000):
    rho_=random.uniform(1,60); psi=(random.random()**3*random.choice([1,-1]),random.random()**2*random.choice([1,-1]))
    r=int(rho_); g=np.arange(-r,r+1); A,B=np.meshgrid(g,g,indexing='ij'); mm=A*A+B*B<=rho_*rho_
    T=abs(np.exp(2j*np.pi*(psi[0]*A[mm]+psi[1]*B[mm])).sum())
    d=math.hypot(psi[0]-round(psi[0]),psi[1]-round(psi[1]))
    bound=3*rho_*min(3*rho_,1/(math.sqrt(2)*d) if d>0 else 1e18)
    worst=max(worst,T/bound)
print(f"  max of T/bound over 3000 random (rho,psi): {worst:.3f}  (must be <= 1)")
# ---- Test 4: Lemma X, Poisson tail of omega_W among norms
print("TEST 4: omega_W among norms n<=X")
X=10**7
isn=np.zeros(X+1,bool)
Rr=math.isqrt(X); a=np.arange(0,Rr+1)
for x in range(0,Rr+1):
    b=a[:math.isqrt(X-x*x)+1]; isn[x*x+b*b]=True
isn[0]=False
NX=isn.sum()
for (P1,P2) in [(5,100),(5,10**4),(13,10**6),(101,10**6)]:
    W=[p for p in range(P1,P2+1) if p%4==1 and all(p%d for d in range(2,int(p**.5)+1))] if P2<=10**4 else None
    if W is None:
        sv=np.ones(P2+1,bool); sv[:2]=False
        for i in range(2,int(P2**.5)+1):
            if sv[i]: sv[i*i::i]=False
        W=[p for p in np.nonzero(sv)[0] if p%4==1 and p>=P1]
    om=np.zeros(X+1,np.int16); sq=np.zeros(X+1,bool)
    for p in W:
        om[p::p]+=1
        if p*p<=X: sq[p*p::p*p]=True
    kap=sum(1/p for p in W)
    o=om[isn]
    lo=(o<=kap/4).mean(); hi=(o>=4*kap).mean(); s2=sq[isn].mean()
    print(f"  W=split primes in [{P1},{P2}]: kappa={kap:.3f}  P(omega<=kappa/4)={lo:.4f} [e^(-0.327 kappa)={math.exp(-0.327*kap):.4f}; Poisson(kappa) value {sum(math.exp(-kap)*kap**j/math.factorial(j) for j in range(int(kap/4)+1)):.4f}]  P(omega>=4kappa)={hi:.5f} [e^(-1.77 kappa)={math.exp(-1.77*kap):.4f}]  P(p^2|n)={s2:.4f} [1/P1={1/P1:.4f}]  mean omega={o.mean():.3f}")
