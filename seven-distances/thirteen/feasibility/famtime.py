"""famtime.py JOBS LIMIT NSAMPLE OUT [idx...]: symbolic step of each family in full, then a random sample of its special values."""
import sys,json,time,random,signal,multiprocessing as mp,os
os.environ.setdefault('X','')
import ext7, sv
from ext7 import fo,fd,ff,Timeout,_alarm
def one(a):
    r,limit,ns=a; signal.signal(signal.SIGVTALRM,_alarm); signal.setitimer(signal.ITIMER_VIRTUAL,limit)
    o=dict(cell=r['cell'],idx=r['idx'],stage='param',t_ext=[],degs=[],hits=0,shapes=0,members=0); T=time.process_time
    try:
        p=tuple(r['pattern']); t=T()
        L,missed,note=fo.parametrise(p,r['basis']); o['note']=note; o['missed']=len(missed)
        K=fd.place(p,L); o['maxline']=max(map(len,fo.lines_of(K)))
        o['stage']='special'; F,g=fo.special_values(p,L); o['t_special']=T()-t
        F=sorted(F,key=str); o["generic"]=g; o.update(sv.STAT); o['nf']=len(F); o['alldegs']=sorted(f.degree() for f in F)
        o['stage']='extend'
        for f in random.Random(5).sample(F,min(ns,len(F))):
            t=T(); s=ff.at_value(p,L,f); o['degs'].append(f.degree())
            if s is not None and s.embeddings:
                o['members']+=1; sh,h,_=fo.extend(s); o['hits']+=h; o['shapes']+=len(sh)
            o['t_ext'].append(T()-t)
        o['stage']='done'
    except Timeout: o['stage']+=' TIMEOUT'
    except Exception as e: o['stage']+=' ERROR '+repr(e)[:160]
    signal.setitimer(signal.ITIMER_VIRTUAL,0); return o
if __name__=='__main__':
    jobs,limit,ns=map(int,sys.argv[1:4]); out=sys.argv[4]; ids=set(map(int,sys.argv[5:]))
    B=[r for r in json.load(open('bases.json')) if not ids or r['idx'] in ids]
    with open(out,'w') as fh, mp.Pool(jobs) as P:
        for o in P.imap_unordered(one,[(r,limit,ns) for r in B]):
            fh.write(json.dumps(o)+'\n'); fh.flush()
            m=sum(o['t_ext'])/max(1,len(o['t_ext']))
            print(o['cell'],o['idx'],o['stage'],'line',o.get('maxline'),'special %.0fs'%o.get('t_special',-1),'generic',o.get('generic'),'nf',o.get('nf'),'maxdeg',max(o.get('alldegs',[0])),'members',o['members'],'/',len(o['t_ext']),'mean ext %.1f'%m,'max %.1f'%max(o['t_ext'],default=0),'shapes',o['shapes'],'hits',o['hits'],flush=True)
