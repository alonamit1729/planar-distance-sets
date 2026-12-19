# Relaxed symmetric extremal problem at a complex place (level-set form):
#   maximise J(p) = int_0^1 p(tau)^2 2 tau dtau
#   subject to p >= 0, p decreasing, p(tau)+p(ups) <= 1/(tau+ups) for tau,ups in (0,1).
# Diamond: p = 1 - tau, J = 1/6.  Heuristic: iterated linearisation (LP) from random starts.
import numpy as np, sys
from scipy.optimize import linprog
N=int(sys.argv[1]) if len(sys.argv)>1 else 40
rng=np.random.default_rng(1)
tau=(np.arange(N)+0.5)/N; w=2*tau/N
rows=[];rhs=[]
for i in range(N):
    for j in range(i,N):
        r=np.zeros(N); r[i]+=1; r[j]+=1; rows.append(r); rhs.append(1/(tau[i]+tau[j]))
for i in range(N-1):
    r=np.zeros(N); r[i]=-1; r[i+1]=1; rows.append(r); rhs.append(0)
A=np.array(rows); b=np.array(rhs)
def J(p): return float(np.sum(w*p*p))
best=0
starts=[1-tau, np.minimum(1/(4*tau),1.0)*0+0.25, 0.5/(tau+0.5)-0.25]
for k in range(40): starts.append(rng.random(N)*np.minimum(1/(2*tau),3))
for p in starts:
    p=np.array(p,float)
    for it in range(60):
        res=linprog(-(2*w*p), A_ub=A, b_ub=b, bounds=[(0,None)]*N, method='highs')
        q=res.x
        if it>0 and J(q)<=J(p)+1e-12: break
        p=q
    if J(p)>best+1e-9:
        best=J(p); print('J=%.5f'%best, np.round(p[::max(1,N//10)],3), flush=True)
print('best',best,'diamond',J(1-tau), 1/6)
