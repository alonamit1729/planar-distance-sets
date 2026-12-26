from compare import *
from pat import canp,fivemin
import pickle
H=pickle.load(open('flexhits.pkl','rb')); F34=pickle.load(open('fam34.pkl','rb'))
# the pentagon plus a generic point: one 2-parameter family
P5=[np.exp(2j*np.pi*k/5) for k in range(5)]+[0.137+0.291j]
def patof(P):
    d=np.array([abs(P[i]-P[j])**2 for i,j in E6]); s=np.sort(d); up=np.concatenate([[0],np.cumsum(np.diff(s)>1e-8*s[-1])]); r=np.empty(15,int); r[np.argsort(d)]=up; return canp(r),up[-1]+1
pent,n=patof(P5); print('pentagon distances',n)
M={}   # pattern -> (max dim, sources)
def add(k,d,s): a=M.setdefault(k,[0,set()]); a[0]=max(a[0],d); a[1].add(s)
add(pent,2,'52')
for f in F34: add(f[3],1,f[0])
for k,h in H.items(): add(k,max(x[2] for x in h),'54f')
print('patterns with a family and a 5-subset with <=4 distances:',len(M),Counter(v[0] for v in M.values()),Counter(tuple(sorted(v[1])) for v in M.values()))
L=[l.split() for l in gzip.open(T+'data/catalogs/d7/n6.txt.gz','rt') if l[0]=='F']
K={}
for l in L:
    k,n=patof([pt(l[1][4:] if l[1].startswith('fam') and False else ('table' if ':' in l[1] else l[1]),s) for s in l[2:]]); K[k]=max(K.get(k,0),int(l[0][1]))
    assert n==7,(l,n)
c=Counter((fivemin(k),k in M) for k in K); print('known family patterns',len(K),'(fewest distances in a 5-subset, in our list):',sorted(c.items()))
print('dimension disagreements',Counter((K[k],M[k][0]) for k in K if k in M))
json.dump({'known_m5':[list(k) for k in K if k not in M]},open('knownfam_rest.json','w')); pickle.dump(M,open('families.pkl','wb'))
print([ (k,K[k]) for k in K if fivemin(k)<=4 and k not in M][:5]); print([(k,K[k],M[k]) for k in K if k in M and K[k]!=M[k][0]][:4])
print('2-dim of ours not known',[ (k,M[k][1]) for k in M if M[k][0]==2 and k not in K][:9])
