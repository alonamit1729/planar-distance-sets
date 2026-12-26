"""Patterns over the flexible (5,4) types with no sampled member: decompose (base prime + minors) and list the non-degenerate primes."""
import sys,os,json,time,itertools,subprocess
sh=int(sys.argv[1]); LIM=float(sys.argv[2])
sys.path[:0]=['fd/cells','fd/g7fin/gen','fd/g7count']; os.environ['GEN_TMPDIR']='fd/tmp'
from collections import defaultdict
from fam34 import row,norm
from pat import canp
src=open('fd/cells/cellcert.py').read(); sys.argv=['x','6','7','flex_pats',str(sh),'4']; __file__='fd/cells/cellcert.py'
exec(src[:src.index("TMO=int")])
FB=json.load(open('flexbase.json')); left=set(map(tuple,json.load(open('flex_left.json')))); rep={}
for f in FB:
    for lab in itertools.product(range(7),repeat=5):
        if len(set(lab)|set(range(4)))==7 and norm(lab,4)==lab:
            k=canp(row(f[1],lab))
            if k in left and k not in rep: rep[k]=(f,lab)
O=f'out/left_{sh}.json'; R=json.load(open(O)) if os.path.exists(O) else {}
facs=[f's{a}-s{b}' for a,b in itertools.combinations(range(1,7),2)]+[f's{c}-1' for c in range(1,7)]+[f's{c}' for c in range(1,7)]
t0=time.time()
for i,k in enumerate(sorted(rep)):
    if i%4!=sh or str(k) in R: continue
    if time.time()-t0>LIM: break
    f,lab=rep[k]; col=row(f[1],lab); V,polys=system_gram(6,col); r=[]; t=time.time()
    for ci,g in enumerate(f[2]):
        # quick test: saturate by the inequation factors one at a time
        scr=('ring r=0,(s1,s2,s3,s4,s5,s6),dp; LIB "elim.lib"; option(redSB); ideal I=std(ideal('+','.join(g+polys[:-1])+')); int c;\n'
             +''.join(f'I=sat_with_exp(I,ideal({x}))[1]; ' for x in facs)+'\nprint(dim(I)); print("G"); print(I); quit;\n')
        try: out=subprocess.run([SG,'-q'],input=scr,capture_output=True,text=True,timeout=20).stdout.split('G\n'); r.append((ci,out[0].strip()[-200:],out[1] if len(out)>1 else ''))
        except subprocess.TimeoutExpired: r.append((ci,'timeout',''))
    R[str(k)]=dict(idx=f[0],lab=lab,col=col,res=r,sec=time.time()-t)
    json.dump(R,open(O,'w'))
print(sh,len(R),'of',sum(1 for i in range(len(rep)) if i%4==sh))
