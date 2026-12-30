"""Fail closed on any missing, duplicate, unknown or unmatched sample row."""
import json,sys,statistics as st,math,collections,os
from algebra import require
from generate import chart
def load(name):
    A={}
    for row in map(json.loads,open(name)):
        require(row[1] not in A,'duplicate '+row[1]);A[row[1]]=row
    return A
def main():
    S={p:int(g)for g,p in map(str.split,open('sample.txt'))}
    require(collections.Counter(S.values())=={0:1024,1:256})
    P=load('proof.jsonl')
    A=load(sys.argv[1] if len(sys.argv)>1 else 'verified.jsonl')
    require(P.keys()==A.keys()==S.keys(),'sample coverage')
    L=collections.Counter(l[:15] for l in open('release.txt'))
    require(set(L)<=set(S))
    for p,g in S.items():
        require(P[p][0]==A[p][0]==g and P[p][-1] is not None and A[p][2] and A[p][7],p)
        require(A[p][2]==chart(p,P[p][2][-1][0])[0])
        require(sorted(j[0]for w,r,j in A[p][6])==list(range(L[p])),p)
    if len(sys.argv)>1:
        ref=load('verified.jsonl')
        for p,r in A.items():
            require(r[:3]+r[4:8]==ref[p][:3]+ref[p][4:8],p)
    tot=[0]*4;variance=0
    for g,N in enumerate([446806,57677]):
        keys=[p for p in S if S[p]==g]
        n=len(keys)
        print('group',g,'population',N,'sample',n)
        print('attempt histogram',sorted(collections.Counter(len(P[p][2])for p in keys).items()))
        print('empty complex, finite nonempty, occupied',sum(not A[p][4][0]for p in keys),
              sum(bool(A[p][4][0])for p in keys),sum(bool(L[p])for p in keys))
        print('complex, real, negative, positive indefinite, collinear, accepted',
              [sum(v)for v in zip(*(A[p][4] for p in keys))])
        print('orbits, matched rows, maximum support',sum(len(A[p][6])for p in keys),
              sum(L[p]for p in keys),max(A[p][4][0]for p in keys))
        sec=[[P[p][3]]+A[p][3][:3]for p in keys]
        for i,(label,times) in enumerate(zip(['generate','replay','roots+keys','compare','end-to-end'],
                                      list(zip(*sec))+[list(map(sum,sec))])):
            h=N*st.mean(times)/3600
            if i<4:tot[i]+=h
            else:variance+=N*N*(1-n/N)*st.variance(times)/n/3600**2
            print(label,'mean, median, p95, max CPU-sec, projected CPU-h',
                  *(round(x,5) for x in (st.mean(times),st.median(times),sorted(times)[math.ceil(.95*n)-1],max(times),h)))
        print('recipe mean bytes',round(st.mean(len(json.dumps(P[p],separators=(',',':')))+1 for p in keys),1))
    print('CPU hours by stage',*[round(v,3)for v in tot])
    print('total CPU-h',round(sum(tot),3),'sampling SE under fixed costs',round(math.sqrt(variance),3))
    print('ideal 8/32/64 core hours elapsed',*[round(sum(tot)/n,3)for n in (8,32,64)])
    if os.path.exists('portable.jsonl'):
        B=load('portable.jsonl')
        require(set(B)==set(open('portable.txt').read().split()))
        for p,r in B.items():
            require(r[2] and r[7] and r[8] is not None and r[:3]+r[4:8]==A[p][:3]+A[p][4:8],p)
        print('portable patterns, classes, CPU sec additional',len(B),sum(len(r[8])for r in B.values()),
              round(sum(r[3][-1]for r in B.values()),4))
        print('repeated spectra',[(p,len(r[8])) for p,r in B.items()if len({str(K)for w,K,j in r[8]})<len(r[8])])
if __name__=='__main__':main()
