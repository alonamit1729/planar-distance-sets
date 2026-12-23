"""Solve all L7 patterns with Singular: all 3x3 Gram minors, saturate by every nondegeneracy factor, minimal primes, lex bases."""
import sys,json,time,subprocess,multiprocessing as mp
import ext7, sympy as sp
from ext7 import fd,R
L7=fd.load_patterns(R+'/certificates/L7.json')
def chunk(a):
    c,limit=a
    s='LIB "primdec.lib"; LIB "elim.lib"; short=0; option(redSB); int t0;\n'
    for i in c:
        p=L7[i]; xs,eqs=fd.planarity_equations(p,"all"); st=lambda e:str(sp.fraction(sp.together(e))[0].expand()).replace('**','^')
        v=','.join(map(str,xs))
        s+=f'ring r{i}=0,({v}),dp; short=0; ideal I={(","+chr(10)).join(map(st,eqs))}; I=std(I);\n'
        for f in fd._nondegeneracy_factors(p): s+=f'I=sat(I,ideal({st(f)}));\n'
        s+=f'''t0=timer; print("P {i}"); if(dim(I)<0){{print("EMPTY");}} else {{ list l=minAssGTZ(I); int j; for(j=1;j<=size(l);j++){{ ideal q=std(l[j]); int dd=dim(q); print("D "+string(dd)); 
ring s{i}=0,({v}),lp; short=0; ideal q=std(imap(r{i},q)); print("B "+string(q)); setring r{i}; kill s{i}; kill q; kill dd; }} kill l; kill j; }} kill r{i};\n'''
    s+='quit;\n'
    o=subprocess.run(['Singular','-q','--ticks-per-sec=100'],input=s,capture_output=True,text=True,timeout=limit)
    res={};cur=None; txt=o.stdout.replace(',\n',',')
    for l in txt.splitlines():
        l=l.strip()
        if l.startswith('P '): cur=int(l[2:]); res[cur]=[]
        elif l.startswith('D '): res[cur].append([int(l[2:]),None])
        elif l.startswith('B '): res[cur][-1][1]=l[2:].split(',')
        elif l.startswith('EMPTY'): pass
        elif '?' in l: res.setdefault('err',[]).append(l)
    return res,c
if __name__=='__main__':
    ids=list(range(len(L7))) if len(sys.argv)<3 else json.load(open(sys.argv[1]))
    ch=[ids[k::max(1,len(ids)//12)] for k in range(max(1,len(ids)//12))]
    t=time.time(); al={}; err=[]
    with mp.Pool(4) as P:
        for r,c in P.imap_unordered(chunk,[(c,3000) for c in ch]):
            err+=r.pop('err',[]); al.update(r); miss=[i for i in c if i not in r]
            if miss: err.append(('missing',miss))
            json.dump({str(k):v for k,v in al.items()},open(sys.argv[2] if len(sys.argv)>2 else 'sol7.json','w'))
            print(len(al),round(time.time()-t),err[:3],flush=True)
