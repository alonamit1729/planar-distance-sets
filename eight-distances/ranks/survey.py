"""The realisations of one rank pattern, for the 14-point question (README): dimension, degree and components.
All 3x3 minors of the Gram matrix; a Groebner basis from msolve first, and only then the saturation by the conditions that the distances
are different and not zero (Singular).  With the principal minors alone, as in ../../seven-distances/eleven/convex.py, many patterns ran out of time.
A curve is projected generically to the plane; the irreducible factors over Q of the image are its components, with degree and genus (60 s).
python3 survey.py PATTERN      appends to survey-7.jsonl.  A survey, not part of any proof."""
import sys,time,random,subprocess,os,json,tempfile
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0,os.path.join(HERE,'..','..','seven-distances'))
import fewdist as fd, sympy as sp
c=sys.argv[1]; v=[int(x) for x in c]; d=list(dict.fromkeys(v)); p=tuple(d.index(x) for x in v)
xs,eq=fd.planarity_equations(p,'all'); st=lambda e:str(sp.fraction(sp.together(e))[0].expand()).replace('**','^').replace(' ','')
P=sorted(set(map(st,eq))); X=list(map(str,xs)); D=os.path.join(tempfile.gettempdir(),'survey-'+c)
def ms(V,Q,args,T=600):
    open(D+'.in','w').write(','.join(V)+'\n0\n'+',\n'.join(Q)+'\n')
    if os.path.exists(D+'.out'): os.remove(D+'.out')
    subprocess.run(['msolve','-f',D+'.in','-o',D+'.out','-t','1']+args,capture_output=True,timeout=T)
    o=open(D+'.out').read(); b=o[o.index('['):].strip().rstrip(':').strip()[1:-1]; return [g.strip().replace(' ','') for g in b.replace('\n','').split(',') if g.strip()]
def sing(s,T=600): return [l.strip() for l in subprocess.run(['Singular','-q'],input=s,capture_output=True,text=True,timeout=T).stdout.splitlines() if l.strip() and l[:2]!='//']
t0=time.time(); say=lambda *a: print(c,round(time.time()-t0,1),*a,flush=True)
try:
    say('unknowns',len(X),'minors',len(P)); G=ms(X,P,['-g','2']); say('GB',len(G))
    R=f'ring r=0,({",".join(X)}),dp;short=0;'
    k=sing(R+f'ideal g=std(ideal({",".join(G)}));print(dim(g));print(mult(g));quit;'); say('dim, degree of minors ideal',k)
    F=[st(f) for f in fd._nondegeneracy_factors(p)]; rng=random.Random(1)
    s='LIB "elim.lib";option(redSB);'+R+f'ideal I=std(ideal({",".join(G)}));'
    for f in F: s+=f'I=sat(I,ideal({f}));'
    s+='print("N "+string(dim(I))+" "+string(mult(I)));print("I "+string(I));quit;'
    o=''.join(sing(s,200)); i=o.index('I ',o.index('N ')+2); dd=o[o.index('N ')+2:i].split(); I=o[i+2:].split(','); d0=int(dd[0]); say('nondegenerate dim, degree',dd)
    out=dict(p=c,dim=d0,deg=int(dd[1]),comps=[])
    if d0==1:
        Y=['y0','y1']
        E=ms(X+Y,I+[y+'-('+'+'.join(f'{rng.randint(1,30)}*{x}' for x in X)+')' for y in Y],['-e',str(len(X)),'-g','2'],100)
        f=0
        for g in E: f=sp.gcd(f,sp.sympify(g.replace('^','**')))
        for g,e in sp.factor_list(f)[1]:
            try: ge=sing('LIB "normal.lib";ring r=0,(y0,y1),dp;print("g "+string(genus(ideal('+st(g)+'))));quit;',60)[-1]
            except subprocess.TimeoutExpired: ge='genus timeout'
            out['comps'].append((sp.Poly(g,*sp.symbols('y0,y1')).total_degree(),ge))
    out['sec']=round(time.time()-t0,1); open(os.path.join(HERE,'survey-7.jsonl'),'a').write(json.dumps(out)+'\n'); say(out)
except subprocess.TimeoutExpired: say('TIMEOUT 600')
except Exception as e: say('ERR',repr(e)[:300])
