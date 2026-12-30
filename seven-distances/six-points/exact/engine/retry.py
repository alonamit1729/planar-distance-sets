"""Retry capped searches, retaining earlier CPU and attempts."""
from generate import *
def retry(row):
    if row[4]:return row
    g,p,trials,cost,_=row
    signal.signal(signal.SIGALRM,alarm)
    start=cpu()
    for seed,sec in [(614,12),(67,12),(456,12),(13,22),(819,45),(103,90)]:
        q,M=chart(p,seed)
        signal.alarm(sec)
        try:
            proof,r,f,W=eliminate(q,timeout=sec)
            if f.degree():validate(q,r[1],f,W)
            trials.append([seed,'ok'])
            return [g,p,trials,round(cost+cpu()-start,6),[proof,r]]
        except (TimeoutError,subprocess.SubprocessError,ValueError) as e:
            trials.append([seed,type(e).__name__,str(e)[:80]])
        finally:signal.alarm(0)
    return [g,p,trials,round(cost+cpu()-start,6),None]
if __name__=='__main__':
    for row in map(json.loads,open(sys.argv[1])):
        print(json.dumps(retry(row),separators=(',',':')),flush=True)
