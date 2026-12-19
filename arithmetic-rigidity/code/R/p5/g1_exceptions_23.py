# Reviewer: exact structure of the exceptional set for D=-23 (Lemma 3.7 mechanism):
# m in S not represented by x^2+xy+6y^2  <=>  exactly one split prime q in a nonprincipal class divides m, and q || m.
import numpy as np, math
X=10**8
rep=np.load("/tmp/rep_23.npy"); S=np.load("/tmp/S_23.npy")
sieve=np.ones(X+1,dtype=bool); sieve[:2]=False
for i in range(2,math.isqrt(X)+1):
    if sieve[i]: sieve[i*i::i]=False
primes=np.nonzero(sieve)[0]
nonpr = primes[S[primes] & ~rep[primes]]   # primes in S not represented by principal form: split, nonprincipal (23 is represented: 23 = N((1+sqrt-23)/2*... ) check)
print("23 represented:", bool(rep[23]), " #nonprincipal split primes:", len(nonpr), " first:", nonpr[:8])
P0=S.copy()
for q in nonpr.tolist(): P0[::q]=False     # S-integers with no nonprincipal split prime
E=np.zeros(X+1,dtype=bool)
for q in nonpr.tolist():
    idx=np.nonzero(P0[:X//q+1])[0]
    E[idx*q]=True
exc = S & ~rep
print("exceptions (S, not principal): %d ; predicted set: %d ; equal: %s"%(exc.sum(), E.sum(), np.array_equal(exc,E)))
for x in [10**4,10**5,10**6,10**7,10**8]:
    e=int(exc[:x+1].sum()); s=int(S[:x+1].sum())
    print(x, "exceptions/S = %.4f"%(e/s), " (log x)^(-1/3) = %.4f"%(math.log(x)**(-1/3)), " ratio*(log x)^(1/3)/loglog x = %.4f"%(e/s*math.log(x)**(1/3)/math.log(math.log(x))))
