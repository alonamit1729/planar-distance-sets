import json,subprocess
D=json.load(open('famsol.json')); s='LIB "normal.lib"; LIB "primdec.lib";LIB "paraplanecurves.lib"; short=0;\n'
for i in ['417','567','4516','715','4408','502']:
    for j,(d,B) in enumerate(D[i]):
        s+=f'ring r=0,(x1,x2,x3,x4,x5),dp; ideal I={(","+chr(10)).join(B)}; I=std(I); print("== {i}.{j} deg "+string(mult(I))+" geometric genus "+string(genus(I))); list a=absPrimdecGTZ(I); def R=a[1]; setring R; int k; for(k=1;k<=size(absolute_primes);k++){{print("abs comps "+string(absolute_primes[k][2])+" minpoly "+string(absolute_primes[k][1][size(absolute_primes[k][1])]));}} setring r; kill R; kill a; kill k; kill r;\n'
o=subprocess.run(['Singular','-q'],input=s+'quit;\n',capture_output=True,text=True,timeout=100); print('\n'.join(l for l in o.stdout.splitlines() if not l.startswith('//'))[-6000:])
