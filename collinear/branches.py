"""Eight family cards of the Fixed Distances table whose drawing cannot be flexed into a collinear set: exact checks for
branches.pdf.

For the seven one-parameter families: the solution set of the pattern (squared distances s0 = 1, s1, ...; the 3x3 minors
of the Gram matrix vanish; no s_i is zero) is decomposed into irreducible components with Singular. On the component of
the drawing a relation (s_a - s_b)^2 = s_u s_v is checked by reduction, with s_a - s_b of opposite signs at the drawing
and at the line; the real points it shares with the other components are isolated with msolve: only the line.
For (6,7) card 28 the proof is by hand; here only the coordinates c, e of the drawing and of the line are printed.
branches.json holds the pattern, the drawing (squared distances, 12 digits) and the positions on the line.
Usage: python3 branches.py > branches-check.log   (needs Singular and msolve; about 20 s)"""
import itertools, json, math, os, re, subprocess, tempfile
from fractions import Fraction as F
from multiprocessing import Pool
HERE=os.path.dirname(os.path.abspath(__file__)); DATA=json.load(open(os.path.join(HERE,'branches.json')))
L8='ABCDEFGH'
REL={'4,3,5':(1,2,0,2),'5,4,483':(1,3,0,2),'5,5,269':(3,4,0,2),'5,5,395':(1,3,2,4),'6,5,3099':(3,4,0,2),'7,7,5':(1,4,2,5),'8,7,5':(5,6,0,1)}
def singular(s):
    r=subprocess.run(['Singular','-q'],input='option(noredefine);LIB "primdec.lib";LIB "elim.lib";'+s+'\nquit;\n',capture_output=True,text=True,timeout=100)
    assert ' ? ' not in r.stdout,r.stdout[-300:]
    return '\n'.join(l for l in r.stdout.split('\n') if not l.startswith('//')).strip()
def real_points(names,eqs):
    with tempfile.TemporaryDirectory() as t:
        a,o=os.path.join(t,'a'),os.path.join(t,'o'); open(a,'w').write(','.join(names)+'\n0\n'+',\n'.join(eqs)+'\n')
        subprocess.run(['msolve','-p','128','-f',a,'-o',o],check=True,capture_output=True); x=open(o).read()
    x=x.replace('\n','').strip().rstrip(':')
    if x.startswith('[-1]'): return []
    v=eval(re.sub(r'(-?\d+)\s*/\s*2\^(\d+)',r'F(\1,2**\2)',x),{'F':F}); assert v[0]==0
    return [[(F(a),F(b)) for a,b in s] for s in v[1][1]]
def check(key):
    d=DATA[key]; pat=d['pattern']; card=d['card']; x=d['line']; n=len(x); E=list(itertools.combinations(range(n),2)); m=max(pat)+1
    q=[None]*m
    for c,(i,j) in zip(pat,E):
        v=F((x[i]-x[j])**2); assert q[c] in (None,v); q[c]=v
    line=[v/q[0] for v in q]; assert len(set(line))==m
    if key not in REL: return key,None
    names=[f's{i}' for i in range(1,m)]; D={}
    for c,(i,j) in zip(pat,E): D[i,j]=D[j,i]=f's{c}'
    G=[('0' if i==j else f'({D[0,i]}+{D[0,j]}-{D[i,j]})') if i!=j else f'2*{D[0,i]}' for i in range(1,n) for j in range(1,n)]
    ring=f"ring r=0,({','.join(names)}),dp; poly s0=1; matrix G[{n-1}][{n-1}]={','.join(G)}; "
    out=singular(ring+f"ideal I=sat(ideal(minor(G,3)),ideal({'*'.join(names)})); list L=minAssGTZ(I); int i; for(i=1;i<=size(L);i++){{print(\"PRIME\");print(interred(L[i]));}}")
    primes=[[p.strip() for p in b.replace('\n','').split(',')] for b in out.split('PRIME')[1:]]
    at=lambda p,v: eval(p.replace('^','**'),{f's{i}':t for i,t in enumerate(v)})
    err=[max(abs(at(p,card))/max(card)**2 for p in P) for P in primes]; k=err.index(min(err))
    assert err[k]<1e-9 and all(e>1e-3 for i,e in enumerate(err) if i!=k),err
    a,b,u,v=REL[key]; rel=f'(s{a}-s{b})^2-s{u}*s{v}'
    assert singular(ring+f"ideal P={','.join(primes[k])}; P=std(P); print(reduce({rel},P));")=='0'
    f0=card[a]-card[b]; f1=line[a]-line[b]; assert f0*f1<0
    msg=[f'({key}): {len(primes)} component(s); the drawing lies on number {k+1} (residual {err[k]:.0e}): '+'; '.join(primes[k]),
         f'   there {rel} = 0; s{a}-s{b} is {f0:.4f} at the drawing, {f1} at the line']
    for i,P in enumerate(primes):
        if i==k: continue
        both=singular(ring+f"ideal I=sat(ideal({','.join(P+primes[k])}),ideal({'*'.join(names)})); option(redSB); I=std(I); print(I);")
        pts=[] if both=='1' else real_points(names,[p.strip() for p in both.replace('\n','').split(',')]); assert all(lo<=l<=hi for s in pts for (lo,hi),l in zip(s,line[1:])),pts
        msg.append(f'   component {i+1} ('+'; '.join(P)+f') meets it in {len(pts)} real point(s) with distinct points: the line')
    return key,'\n'.join(msg)
if __name__=='__main__':
    with Pool(4) as p:
        for key,m in p.imap(check,DATA):
            if m: print(m,flush=True)
    s=DATA['6,7,28']['card']; x=DATA['6,7,28']['line']          # classes: 1 AB, 6 CD, 5 AD=BC, 3 AE=BF, 0 EF
    A2=s[1]/4                                                     # |AB| = 2 in the note's scale
    print('(6,7,28): |AD|^2-|AC|^2 = 4c, |AF|^2-|AE|^2 = 4e: drawing c = %.4f, e = %.4f; line c = %s, e = %s'%((s[5]-s[6])/A2/4,(s[1]-s[3])/A2/4,F(x[2]*2-x[0]-x[1],x[0]-x[1]),F(x[4]*2-x[0]-x[1],x[0]-x[1])))
