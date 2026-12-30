import multiprocessing as mp, sys, signal, resource, time, random, json, subprocess
from algebra import *
def chart(p,seed):
    v=list(range(6))
    if seed:random.Random(seed).shuffle(v)
    mapping={}
    q=''.join(str(mapping.setdefault(p[E.index(tuple(sorted(e)))],len(mapping))) for e in it.combinations(v,2))
    return q,[int(k) for k in mapping]
def cpu():
    r=resource.getrusage(resource.RUSAGE_CHILDREN)
    return time.process_time()+r.ru_utime+r.ru_stime
def alarm(*a):raise TimeoutError()
def job(item):
    g,p=item
    signal.signal(signal.SIGALRM,alarm)
    start=cpu();trials=[]
    for seed,sec in [(0,6),(42,8),(517,14),(9876,28)]:
        q,M=chart(p,seed)
        signal.alarm(sec)
        try:
            proof,r,f,W=eliminate(q,timeout=sec)
            if f.degree():validate(q,r[1],f,W)
            trials.append([seed,'ok'])
            return [g,p,trials,round(cpu()-start,6),[proof,r]]
        except (TimeoutError,subprocess.SubprocessError,ValueError) as e:
            trials.append([seed,type(e).__name__,str(e)[:80]])
        finally:signal.alarm(0)
    return [g,p,trials,round(cpu()-start,6),None]
if __name__=='__main__':
    jobs=[(int(g),p)for g,p in map(str.split,open(sys.argv[1]))]
    w=time.monotonic()
    with mp.Pool(int(sys.argv[2]))as pool:
        for row in pool.imap_unordered(job,jobs):print(json.dumps(row,separators=(',',':')),flush=True)
    print('elapsed',time.monotonic()-w,file=sys.stderr)
