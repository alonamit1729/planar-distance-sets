\\ N phase 8: targeted scan (e,l,s)=(1,0,1): K = F(sqrt(-m)), m in {1,2,3,7,11,15}, F complex cubic, |d_F| <= 4000 (one field per polynomial found).
default(realprecision, 30); default(parisize, 1500000000);
resid(bnf) = { my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc))); }
Efac(F, rnf, B) = { my(E=1.); forprime(p=2,B, my(prs=idealprimedec(F,p)); for(i=1,#prs, my(pr=prs[i], dec=rnfidealprimedec(rnf,pr), N=idealnorm(F,pr));
   if(#dec==1, if(dec[1].e==pr.e, E*=1/(1-1./N^2), E*=1/(1-1./N))))); E; }
one(bF, q, B=800) = { my(F=bF.nf, relpol, rnf, r, E, bK, sg, e, l, s, beta, mK, abspol);
  relpol = x^2 + q;
  rnf = rnfinit(F, relpol); abspol = polredbest(rnf.polabs);
  bK = bnfinit(abspol, 1);
  r = #idealfactor(F, rnf.disc[1])[,1];
  E = Efac(F, rnf, B);
  beta = 2.^(1-r)*sqrt(resid(bK)*E/Pi)/resid(bF);
  mK = beta*(2/Pi)*(2*Pi)^(-1)*sqrt(abs(bK.nf.disc)/abs(F.disc));
  [mK, abspol, bK.nf.disc, F.disc, r, bK.no, bF.no, bK.reg, bF.reg, bK.tu[1], E];
}
{ my(seenF=Map(), Fl=List(), ms=[1,2,3,7,11,15], best=vector(#ms, i, [10.^9]), cnt=0);
  forvec(c=[[0,1],[-14,14],[-20,20]], my(p=y^3+c[1]*y^2+c[2]*y+c[3]); if(!polisirreducible(p), next);
     my(d=nfdisc(p)); if(d>0 || d<-4000, next); my(k=polredabs(p)); if(mapisdefined(seenF,k), next); mapput(seenF,k,1); listput(Fl, k));
  print("# complex cubic fields: ", #Fl);
  for(i=1,#Fl, my(pol=subst(Fl[i],x,y), bF=bnfinit(pol,1), v);
    for(j=1,#ms, v=one(bF, ms[j]); if(v[1] < 1.45, printf("m=%d  m_K=%.4f dF=%d dK=%d r=%d hK=%d hF=%d RK=%.3f RF=%.3f w=%d E=%.3f  %s\n", ms[j], v[1], v[4], v[3], v[5],v[6],v[7],v[8],v[9],v[10],v[11], v[2])); if(v[1]<best[j][1], best[j]=v)));
  for(j=1,#ms, print("# min over F for K=F(sqrt(-", ms[j], ")): m_K=", precision(best[j][1],9), " dF=", best[j][4], " pol=", best[j][2]));
}
quit
