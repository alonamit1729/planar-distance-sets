\\ classify.gp: reads INFILE (lines "c1 ... cg"), for each reciprocal P of degree 2g:
\\ irreducible? trace polynomial Q (P = x^g Q(x+1/x)); e = #roots of Q in (-2,2), l = #real roots with |t|>2, s = (g-e-l)/2;
\\ Mahler measure M(P). Prints the irreducible non-cyclotomic ones with M <= BMAX, sorted by M:  M e l s P
default(realprecision,50);
{classify(INFILE,BMAX)=my(v=readvec(INFILE),out=List(),g,c,P,Q,D0,D1,D2,e,l,s,M,r,tot);
  \\ readvec reads whitespace separated numbers line by line as expressions: we instead read strings
  0}
{run(INFILE,g,BMAX)=my(L=readstr(INFILE),out=List(),c,P,Q,Dm,Dc,Dn,e,l,s,M,r,tot);
  for(i=1,#L, c=eval(concat(["[",strjoin(strsplit(L[i]," "),","),"0]"])); c=concat([1],c[1..g]);
    P=sum(j=0,g,c[j+1]*(x^(2*g-j)+if(j<g,x^j,0)));
    if(!polisirreducible(P),next);
    if(poliscyclo(P),next);
    Dm=2;Dc=t;Q=c[g+1]+c[g]*Dc; for(j=2,g,Dn=t*Dc-Dm;Dm=Dc;Dc=Dn;Q+=c[g+1-j]*Dc);
    tot=polsturm(Q); e=polsturm(Q,[-2,2]); l=tot-e; s=(g-e-l)/2;
    r=polroots(P); M=prod(j=1,#r,max(1,abs(r[j])));
    if(M<=BMAX, listput(out,[M,e,l,s,P])));
  out=vecsort(Vec(out),1);
  for(i=1,#out,print(precision(out[i][1],12)," (e,l,s)=(",out[i][2],",",out[i][3],",",out[i][4],") ",out[i][5]));
  print("count ",#out);}
