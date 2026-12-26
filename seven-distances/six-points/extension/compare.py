import pickle,json,gzip,itertools,math,sys
import numpy as np
from collections import Counter,defaultdict
from dedupe import canon,ranks,E6
T='../../../../affinemess-website/tools/fixed-distances/'
E5=list(itertools.combinations(range(5),2))
def pt(src,s):
    if src.startswith('tri'): a,b=map(int,s.split(',')); return complex(a+b/2,b*math.sqrt(3)/2)
    if src.startswith('sq'): a,b=map(int,s.split(',')); return complex(a,b)
    if src.startswith('cyc'):
        M=int(src[3:]); return 0j if s=='o' else sum(np.exp(2j*np.pi*int(k)/M) for k in s.split('+'))
    a,b=map(float,s.split(',')); return complex(a,b)
S=pickle.load(open('classes.pkl','rb')); mine=defaultdict(list)
for i,(c,g) in enumerate(S): mine[c].append((np.array(g['v']),i))
# canonical 5-point data of the 468
P5=[[IDX for IDX in range(0)]]
idx5={e:i for i,e in enumerate(E5)}
PERM5=np.array([[idx5[tuple(sorted((p[i],p[j])))] for i,j in E5] for p in itertools.permutations(range(5))])
def key5(d):
    s=np.sort(d); up=np.concatenate([[0],np.cumsum(np.diff(s)>1e-7*s[-1])]); r=np.empty(10,int); r[np.argsort(d)]=up
    n=up[-1]+1; vals=[s[np.where(up==c)[0][0]]/s[0] for c in range(1,n)]
    w=8**np.arange(10); return n,(int((r[PERM5]@w).min()),),np.array(vals)
rig=defaultdict(list)
for D in (3,4):
    for b in json.load(open(f'base5{D}.json')):
        p=[(float(a),float(c)) for a,c in b['pts']]; n,k,v=key5(np.array([(p[i][0]-p[j][0])**2+(p[i][1]-p[j][1])**2 for i,j in E5])); assert n==D; rig[k].append(v)
def hasrigid(P):
    """does the six-point set contain a rigid five-point set with 3 or 4 distances;  also whether it contains a 4-distance member of a family"""
    r=f=0
    for o in range(6):
        Q=[P[i] for i in range(6) if i!=o]; n,k,v=key5(np.array([abs(Q[i]-Q[j])**2 for i,j in E5]))
        if n<=4:
            if n==2 : f=2
            elif any(abs(v-u).max()<1e-6 for u in rig.get(k,[])): r=1
            else: f=1
    return r,f
def test(name,sets,tol=1e-9):
    A=np.array(sets); d=np.array([[abs(A[:,i]-A[:,j])**2 for i,j in E6]])[0].T
    R,gap,s,first=ranks(d,1e-8); code=canon(R); nd=R.max(1)+1
    c=Counter(); hit=set(); rows=[]
    for i in range(len(A)):
        r,f=hasrigid(A[i]); vals=s[i][first[i]]; v=vals[1:]/vals[0]
        m=[j for u,j in mine.get(int(code[i]),[]) if len(u)==len(v) and (abs(u-v)/v).max()<1e-6]
        c[(int(nd[i]),'rigid sub' if r else 'no rigid sub','family sub' if f==1 else 'pentagon' if f==2 else '-','found' if m else 'NOT FOUND')]+=1
        hit|=set(m)
        rows.append((r,f,bool(m)))
    print(name,'gap %.1e'%gap); [print('   ',k,v) for k,v in sorted(c.items())]
    print('    distinct classes of ours hit',Counter(S[j][1]['n'] for j in hit)); return hit,rows
if __name__=='__main__':
    for D in (4,5): test(f'(6,{D})',[[complex(*p) for p in x['pts']] for x in json.load(open(T+f'cells/rigid_6_{D}.json'))])
    from datautil import load
    a=load(T+'data/applet_data.json'); c=a['cells']['6,6']; it=c.get('items') or c; print(c.keys()); print(json.dumps(it[0])[:300],len(it))
    test('(6,6)',[[complex(*p) for p in (x.get('pts') or x['points'])] for x in it if x.get('dim',0)==0])
