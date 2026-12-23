"""famtime with families taken from famsol.json (conic families only). usage JOBS LIMIT NS OUT ids..."""
import sys,json,multiprocessing as mp,famtime
from famtime import one
from ext7 import fd,R
if __name__=='__main__':
    jobs,limit,ns=map(int,sys.argv[1:4]); L7=fd.load_patterns(R+'/certificates/L7.json')
    D=json.load(open('famsol.json')); T=[]
    for i in sys.argv[5:]:
        T.append((dict(cell='d%d'%(max(L7[int(i)])+1),idx=int(i),pattern=L7[int(i)],basis=[b.replace('^','**') for b in D[i][0][1]]),limit,ns))
    with open(sys.argv[4],'w') as fh, mp.Pool(jobs) as P:
        for o in P.imap_unordered(one,T):
            fh.write(json.dumps(o)+'\n'); fh.flush(); m=sum(o['t_ext'])/max(1,len(o['t_ext']))
            print(o['cell'],o['idx'],o['stage'],'line',o.get('maxline'),'irr',o.get('irr'),o.get('irrgen'),'special %.0fs'%o.get('t_special',-1),'generic',o.get('generic'),'nf',o.get('nf'),'maxdeg',max(o.get('alldegs',[0])),'members',o['members'],'/',len(o['t_ext']),'mean ext %.1f'%m,'max %.1f'%max(o['t_ext'],default=0),'shapes',o['shapes'],'hits',o['hits'],flush=True)
