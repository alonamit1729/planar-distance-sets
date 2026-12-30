from catalog import *
from generate import chart
import sys, multiprocessing as mp, time, traceback, argparse, signal
def limit(*args):raise TimeoutError('checking cap')
def job(data):
    row,rows,portable=data
    g,p,tr,cost,rec=row
    start=time.process_time()
    signal.signal(signal.SIGALRM,limit)
    signal.alarm(100)
    try:
        require(rec is not None,'unresolved search')
        q,_=chart(p,tr[-1][0])
        _,r,f,W=eliminate(q,*rec)
        require(r==rec[1])
        a=time.process_time()
        counts,items,labels=fast(q,r[1],f,W)
        require(counts[4]==0,'collinear requires family handling')
        b=time.process_time()
        ok,cands=compare_fast(items,rows)
        end=time.process_time()
        extra=None
        if portable:
            cnt,J,lab=catalogue(q,r[1],f,W)
            valid,match=compare(J,rows)
            require(cnt==counts and len(J)==len(items) and ok==valid)
            require(sorted((x[0],z) for x,z in zip(items,cands))==sorted((x[0],z) for x,z in zip(J,match)))
            extra=[[x[0],x[1],z] for x,z in zip(J,match)]
        return [g,p,q,[round(x,6) for x in (a-start,b-a,end-b,time.process_time()-end)],
                counts,labels,[[w,j,v]for (w,j,R,U),v in zip(items,cands)],ok,extra]
    except Exception as e:
        return [g,p,None,round(time.process_time()-start,6),traceback.format_exc()]
    finally:signal.alarm(0)
def prepare(args):
    S={p:int(g) for g,p in map(str.split,open(args.keys))}
    rows=defaultdict(list)
    for line in open(args.release):
        p,*r=line.split()
        require(p in S and len(r)==8)
        rows[p].append(r)
    targets=set(open(args.portable).read().split()) if args.portable else set()
    require(targets<=set(S))
    for data in map(json.loads,open(args.proof)):
        g,p=data[:2];require(S.pop(p)==g)
        yield data,rows[p],p in targets
    require(not S or args.partial,'missing proofs')
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    for k,d in [('keys','sample.txt'),('proof','proof.jsonl'),('release','release.txt'),('portable','')]:
        parser.add_argument('--'+k,default=d)
    parser.add_argument('--partial',action='store_true')
    parser.add_argument('-j',type=int,default=8)
    args=parser.parse_args()
    jobs=list(prepare(args))
    w=time.monotonic()
    with mp.Pool(args.j) as pool:
        for row in pool.imap_unordered(job,jobs):print(json.dumps(row,separators=(',',':')),flush=True)
    print('elapsed',time.monotonic()-w,file=sys.stderr)
