# Reviewer, phase 5. Brute force for g=1: integers represented by binary forms of disc D, versus
# S-type integers (even valuation at inert primes) and Theorem A's constant.
import numpy as np, sys, math
D = int(sys.argv[1]); X = int(float(sys.argv[2]))
def reduced_forms(D):
    out=[]
    a=1
    while 3*a*a <= -D:
        for b in range(-a+1, a+1):
            if (b*b-D) % (4*a)==0:
                c=(b*b-D)//(4*a)
                if c>=a and not (a==c and b<0) and math.gcd(math.gcd(a,abs(b)),c)==1:
                    out.append((a,b,c))
        a+=1
    return out
forms = reduced_forms(D)
print("D=",D,"X=",X,"reduced forms:",forms, flush=True)
def rep(a,b,c):
    R = np.zeros(X+1, dtype=bool)
    # a x^2 + b x y + c y^2 <= X ; y >= 0, x any
    ymax = int(math.isqrt(4*a*X//(-D)))+2
    for y in range(0, ymax+1):
        # x range: a x^2 + bxy + c y^2 <= X
        disc = b*b*y*y - 4*a*(c*y*y - X)
        if disc < 0: continue
        s = math.sqrt(disc)
        lo = int(math.floor((-b*y - s)/(2*a)))-1; hi = int(math.ceil((-b*y + s)/(2*a)))+1
        x = np.arange(lo, hi+1, dtype=np.int64)
        v = a*x*x + b*x*y + c*y*y
        v = v[(v>=1)&(v<=X)]
        R[v] = True
    return R
reps = [rep(*f) for f in forms if f[1]>=0]
fl = [f for f in forms if f[1]>=0]
# S-type: even valuation at inert primes; kronecker(D,p) = -1
sieve = np.ones(X+1, dtype=bool); sieve[:2]=False
for i in range(2, math.isqrt(X)+1):
    if sieve[i]: sieve[i*i::i] = False
primes = np.nonzero(sieve)[0]
def kron(D,p):
    if p==2:
        if D%2==0: return 0
        return 1 if D%8 in (1,7) else -1
    r = pow(D%p, (p-1)//2, p)
    return 0 if D%p==0 else (1 if r==1 else -1)
S = np.ones(X+1, dtype=bool); S[0]=False
for p in primes.tolist():
    if kron(D,p) != -1: continue
    par = np.zeros(X//p+1, dtype=bool)  # parity of v_p(m) for m = p*j : index j
    # v_p(p*j) odd iff v_p(j) even
    par[:] = True
    q = p
    sgn = False
    while q <= X//p:
        par[::q] = sgn
        sgn = not sgn
        q *= p
    S[::p][:len(par)] &= ~par
    # note index 0 untouched matter not
S[0]=False
union = np.zeros(X+1,dtype=bool)
for R in reps: union |= R
print("union of all forms == S-type integers:", bool(np.array_equal(union, S)), " (#S=%d, #union=%d)"%(S.sum(), union.sum()), flush=True)
pts = [10**k for k in range(4, int(math.log10(X))+1)]
pts += [3*p for p in pts if 3*p<=X]; pts=sorted(set(pts+[X]))
cS = np.cumsum(S); cR=[np.cumsum(R) for R in reps]
print("x, #S(x), #S sqrt(log x)/x, then for each form: count, count*sqrt(log x)/x")
for x in pts:
    L=math.sqrt(math.log(x))
    print(x, int(cS[x]), "%.5f"%(cS[x]*L/x), " ".join("%s:%d:%.5f"%(str(f),c[x],c[x]*L/x) for f,c in zip(fl,cR)))
# fits: f(x)=count*sqrt(log x)/x ~ b0 + b1/log x + b2/log^2 x
xs = np.unique(np.round(np.exp(np.linspace(math.log(1e4), math.log(X), 40))).astype(np.int64))
Lx = np.log(xs)
for name,c in [("S",cS)]+[(str(f),cc) for f,cc in zip(fl,cR)]:
    yv = c[xs]*np.sqrt(Lx)/xs
    for deg in (2,3):
        A = np.vstack([Lx**(-k) for k in range(deg+1)]).T
        co = np.linalg.lstsq(A, yv, rcond=None)[0]
        print("fit", name, "deg",deg, "extrapolated constant %.5f"%co[0], "coeffs", np.round(co,4))
np.save("/tmp/rep_%d.npy"%(-D), reps[0]); np.save("/tmp/S_%d.npy"%(-D), S)
