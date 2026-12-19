# Referee phase 12: independent checks of Lemma 3.3 (Lemma G), Lemma 3.4 (window identity),
# Lemma 4.1 (combinatorial sieve inequality) and the Ramanujan-type sum of Lemma R case (II).
import itertools, random, cmath, math
from collections import Counter
from sympy import factorint

def reps(a,b,c,N):
    cnt=Counter()
    L=int(math.isqrt(4*N))+3
    for x in range(-L,L+1):
        for y in range(-L,L+1):
            v=a*x*x+b*x*y+c*y*y
            if 0<v<=N: cnt[v]+=1
    return cnt

def test_field(D,forms,Gorder,N=6000,w=2):
    princ=reps(*forms[0],N)
    kron=lambda p: pow(D%p,(p-1)//2,p) if p>2 else None
    for f in forms:
        r=reps(*f,N)
        # window: split primes with principal prime factors (represented by principal form), p>=5
        W=[p for p in range(5,200) if all(p%q for q in range(2,int(p**.5)+1)) and D%p and kron(p)==1 and princ[p]>0][:4]
        badw=badg=tot=0
        for n,rn in r.items():
            fac=factorint(n)
            n1=1
            for p in W:
                if p in fac: n1*=p**fac[p]
            n2=n//n1
            tot+=1
            if n1>1 and rn*w!=princ[n1]*r[n2]: badw+=1
            oms=sum(1 for p in fac if p>2 and D%p and kron(p)==1)
            if D%8==1 and 2 in fac: oms+=1
            if rn < w*2.0**(oms-Gorder**2): badg+=1
        print(f"disc {D} form {f}: window primes {W}; norms {tot}; window identity violations {badw}; Lemma G violations {badg}")

test_field(-20,[(1,0,5),(2,2,3)],1)
test_field(-23,[(1,1,6),(2,1,3)],3)
test_field(-4,[(1,0,1)],1,w=4)

# Lemma comb
random.seed(1)
viol=0
for trial in range(400):
    r=random.randint(1,3)
    blocks=[];idx=0
    for j in range(r+1):
        s=random.randint(0,4); blocks.append(list(range(idx,idx+s))); idx+=s
    k=[len(blocks[0])+random.randint(0,1)]+[2*random.randint(0,2) for _ in range(r)]
    for mask in range(1<<idx):
        D=[i for i in range(idx) if mask>>i&1]
        om=[len([i for i in D if i in B]) for B in blocks]
        u=[sum((-1)**t*math.comb(om[j],t) for t in range(0,k[j]+1)) for j in range(r+1)]
        th=math.prod(u)
        E=sum(math.comb(om[l],k[l]+1)*math.prod(u[j] for j in range(r+1) if j!=l) for l in range(1,r+1))
        if not (0<=th-(1 if not D else 0)<=E) or min(u)<0: viol+=1
print("Lemma comb violations:",viol)

# Ramanujan-type sum, Z[i], a=O, a^*=(1/2)O, t=1/(2(2+i)) so f_a(t)=(2+i), M=5, Q={5}
def pair(t,y): return 2*(t*y.conjugate()).real
for (t,label) in [(1/(2*(2+1j)),"f=(2+i)"),(1/(2*(2-1j)),"f=(2-i)"),(1/(2*5),"f=(5)"),(1/(2*(2+1j)**2),"f=(2+i)^2, M=25")]:
    M=5 if "25" not in label else 25
    R=[complex(a,b) for a in range(M) for b in range(M) if (a+2*b)%5 and (a-2*b)%5]  # not in (2+i), (2-i): a+bi in (2-i) iff a+2b=0 mod 5
    c=sum(cmath.exp(2j*math.pi*pair(t,y)) for y in R)
    print(label,"|c_R|/|R| =",round(abs(c)/len(R),6)," |R|/M^2 =",len(R)/M**2,"(expect (1-1/5)^2=0.64)")
