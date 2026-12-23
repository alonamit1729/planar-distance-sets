import pickle,math,collections,sys
from itertools import combinations
def fp(h):
    A,B,C=h[-1]; d=sorted(A*(p[0]-q[0])**2+2*C*(p[0]-q[0])*(p[1]-q[1])+B*(p[1]-q[1])**2 for p,q in combinations(h[:-1],2))
    c=[[d[0],1]]
    for x in d[1:]:
        if x-c[-1][0]<1e-8*x: c[-1][1]+=1
        else: c.append([x,1])
    return tuple((round(x/c[0][0],5),k) for x,k in c)
if __name__=='__main__':
    o=pickle.load(open('low.pkl','rb')); H=o[0][1]
    n=collections.Counter(map(fp,H)); print(len(n)); [print(v,k) for k,v in n.items()]
    print([h for h in H[:1]])
