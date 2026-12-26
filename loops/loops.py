"""Follow every one-parameter family of the Fixed Distances table around its loop and test Theorems 1 and 2 of loops.pdf on it.
Floating point; needs numpy, node and a checkout of affinemess-website next to this repository. About 5 min on 4 cores.

    python3 loops.py > trace.log

For each family the curve is traced twice, with different step sizes, by the tracer of the website
(tools/fixed-distances/merge/paths.py: Newton's method onto the equations A d^2 = 0 at every step, straight on through
singular points). The six cards in EXACT and CUSP are left out: special.py treats them. On each loop:
  mergers   the states where points coincide, and which pairs do
  centres   centroids p of sets of points (one point included) at equal distance from two points i, j all along the loop (other than their midpoint);
            the degree of (z_i-p)/(z_j-p), a map from the loop to the unit circle
  mirror    does the loop contain the mirror image of its starting set, and if so, is it passed in the opposite sense?
            (then the loop contains two collinear sets)
and from these the reasons of Theorem 2 for a merger."""
import os, sys, json, itertools, subprocess, collections
os.environ.setdefault('OPENBLAS_NUM_THREADS','1')
from multiprocessing import Pool
import numpy as np
HERE=os.path.dirname(os.path.abspath(__file__)); FD=os.path.join(HERE,'..','..','affinemess-website','tools','fixed-distances')
sys.path[:0]=[FD,os.path.join(FD,'merge')]
import datautil, paths
def turn(A,B):                                          # as in paths.py, but defined also when the best turn is not unique
    z=((A[:,0]-1j*A[:,1])*(B[:,0]+1j*B[:,1])).sum(); return z/abs(z) if abs(z)>1e-9 else 1.
paths.turn=turn
EXACT=['5,5,393','6,6,44470','6,7,9','6,7,2305']; CUSP=['6,7,231','6,7,265']
def position(p,M):
    """index of the step of the closed path p on which the set M lies (up to a rotation), or None"""
    N=len(p)-1; Z=np.array(p)[:-1]; Z=Z[:,:,0]+1j*Z[:,:,1]; m=M[:,0]+1j*M[:,1]
    i=int(abs((Z.conj()*m).sum(1)).argmax())
    for a in (i-1,i):
        A=paths.rot(p[a%N],M); B=paths.rot(p[(a+1)%N],M); s=np.linalg.norm(B-A); u=np.clip((M-A).ravel()@(B-A).ravel()/s**2,0,1)
        if np.linalg.norm(A+u*(B-A)-M)<0.05*s: return (a+u)%N
def job(kv):
    k,v=kv; n=v['n']; f=paths.Fam(n,v['cls']); P=f.fix(np.array(v['P'])); r=dict(k=k,n=n,L=[]); best=None
    for h in (0.011,0.017):
        for s in (1,-1):
            p,st=paths.trace(f,P,s,h,Lmax=100,tmax=60)
            if st=='closed':
                G=paths.mergers(f,p); r['L'].append(paths.length(p))
                if best is None or len(G)>len(best[1]): best=p,G
                break
    if len(r['L'])<2: return r
    p,G=best; X=np.array(p); z=X[:,:,0]+1j*X[:,:,1]; pairs=list(itertools.combinations(range(n),2))
    r['mergers']=[[e for e in pairs if np.hypot(*(q[e[0]]-q[e[1]]))<1e-5] for _,q in G]; merged={e for g in r['mergers'] for e in g}
    near={e for e in pairs if abs(z[:,e[0]]-z[:,e[1]]).min()<0.02}
    one=set(); more=set(); deg=set(); three=[]; skip=0                          # pairs with a centre that is a point; any centre; degree not 0; triples
    for size in range(1,n):
        for S in itertools.combinations(range(n),size):
            w=z-z[:,S].mean(1)[:,None]; R=abs(w)
            for i,j in pairs:
                if abs(R[:,i]-R[:,j]).max()>1e-6 or R[:,i].max()<1e-3: continue
                q=w[:,i]*w[:,j].conj()
                if abs(q+abs(q)).max()<1e-6: continue                   # p is the midpoint of i and j: says nothing
                more.add((i,j)); one|={(i,j)} if size==1 else set(); t=np.angle(q[1:]*q[:-1].conj())
                if abs(t).max()>1: skip+=1; continue            # the centre passes too close to i and j to read the degree off the samples
                if round(t.sum()/2/np.pi): deg.add((i,j)); r.setdefault('deg1',size==1); r['deg1']|=size==1
            g=[[j for j in range(n) if abs(R[:,i]-R[:,j]).max()<1e-6 and R[:,i].max()>1e-3] for i in range(n)]
            for x in g:
                if len(x)>2 and (size==1,x) not in three: three.append((size==1,x))
    C={}
    for (i,j),c in zip(pairs,v['cls']): C[i,j]=C[j,i]=c
    kites=[(a,b,i,j) for i,j in pairs for a,b in pairs if len({a,b,i,j})==4 and C[a,i]==C[a,j] and C[b,i]==C[b,j]]
    fl=np.array([1,-1]); a,b=position(p,p[0]*fl),position(p,p[3]*fl); N=len(p)-1; r['mirror']=a is not None
    if a is not None: r['sense']=1 if (b-a)%N<N/2 else -1
    r.update(one=[any(e in one for e in g) for g in r['mergers']],more=[any(e in more for e in g) for g in r['mergers']],deg=len(deg))
    r['point3']=any(x[0] for x in three); r['three']=bool(three); r['kite']=bool(kites)
    # what Theorem 2 predicts must be there
    bad=[e for e in deg if e not in merged]
    if r['mirror']: bad+=[x for _,x in three if not any(e in merged for e in itertools.combinations(x,2))]+[x for x in kites if x[:2] not in merged and x[2:] not in merged]
    r['skip']=skip; r['bad']=[(b,all(e in near for e in [b]) if len(b)==2 else None) for b in bad]; return r
def families():
    D=datautil.load(os.path.join(FD,'data','applet_data.json'))['cats']
    J={f'{c},{i+1}':dict(cls=it['cls'],n=it['n']) for c in D for i,it in enumerate(D[c]['items']) if it.get('dim')==1}
    L=json.loads(subprocess.run(['node',os.path.join(FD,'collinear','loops.js'),json.dumps([list(map(int,k.split(','))) for k in J])],check=True,capture_output=True,text=True).stdout)
    for k in J: J[k]['P']=L[k][0]
    return J
if __name__=='__main__':
    J=families(); print(len(J),'one-parameter families;',len(EXACT+CUSP),'in special.py'); T=[x for x in J.items() if x[0] not in EXACT+CUSP]
    with Pool() as pool: R=list(pool.imap_unordered(job,sorted(T,key=lambda x:-x[1]['n']),chunksize=2))
    R.sort(key=lambda r:[int(x) for x in r['k'].split(',')]); c=lambda g:sum(1 for r in R if g(r))
    print('closed with both step sizes:',c(lambda r:len(r['L'])==2),'of',len(R),'  others:',[r['k'] for r in R if len(r['L'])<2])
    R=[r for r in R if len(r['L'])==2]
    print('largest relative difference of the two lengths:',max(abs(r['L'][0]-r['L'][1])/r['L'][0] for r in R))
    M=lambda r:len(r['mergers'])>0; F=lambda r:r['deg']>0; Q=lambda r:r['mirror'] and (r['three'] or r['kite'])
    print('loops with a merger:',c(M),'  without:',c(lambda r:not M(r)))
    print('merged states:',sum(len(r['mergers']) for r in R),' with a merging pair equidistant from a point:',sum(sum(r['one']) for r in R),' from a centroid:',sum(sum(r['more']) for r in R))
    print('loops containing their mirror image:',c(lambda r:r['mirror']),' through two collinear sets:',c(lambda r:r['mirror'] and r['sense']==-1),' none:',c(lambda r:r['mirror'] and r['sense']==1))
    print('Theorem 2 forces a merger: (a) degree',c(F),' (centre a point:',c(lambda r:r.get('deg1')),')  (b,c) mirror',c(Q),'  either',c(lambda r:F(r) or Q(r)))
    print('  degrees not decided, because the centre comes too close to i and j:',sum(r['skip'] for r in R),'on',c(lambda r:r['skip']>0),'loops')
    print('  (b) three points',c(lambda r:r['mirror'] and r['three']),' (c) kite',c(lambda r:r['mirror'] and r['kite']))
    print('predicted mergers not found by the tracer:',[(r['k'],r['bad']) for r in R if r['bad']])
    print('loops with a merger, not forced:',c(lambda r:M(r) and not F(r) and not Q(r)))
    print('mirror image on the loop, no merger:',[r['k'] for r in R if r['mirror'] and not M(r)])
    print('no mirror image on the loop, no merger:',[r['k'] for r in R if not r['mirror'] and not M(r)])
    if len(sys.argv)>1: json.dump(R,open(sys.argv[1],'w'),default=str)
