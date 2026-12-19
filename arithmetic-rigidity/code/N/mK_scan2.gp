\\ N phase 8: wider scan of m_K. (A) sextic, F complex cubic (e,l,s)=(1,0,1), |d_F|<=BF; (B) octic over mixed quartic F (signature (2,1)).
\\ q runs over elements c1 + c2 y + c3 y^2 (+ c4 y^3) with small coefficients, positive at >= 1 real place.
default(realprecision, 30); default(parisize, 1500000000);
resid(bnf) = { my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc))); }
Efac(F, rnf, B) = { my(E=1.); forprime(p=2,B, my(prs=idealprimedec(F,p)); for(i=1,#prs, my(pr=prs[i], dec=rnfidealprimedec(rnf,pr), N=idealnorm(F,pr));
   if(#dec==1, if(dec[1].e==pr.e, E*=1/(1-1./N^2), E*=1/(1-1./N))))); E; }
one(bF, q, B=800) = { my(F=bF.nf, relpol, rnf, r, E, bK, sg, e, l, s, beta, mK, abspol);
  if(q==0, return(0)); relpol = x^2 + q;
  if(#nffactor(F, relpol)[,1] > 1, return(0));
  sg = nfeltsign(F, q); e = sum(i=1,#sg, sg[i]>0); l = #sg - e; s = F.r2;
  if(e < 1 || l + s < 1, return(0));
  rnf = rnfinit(F, relpol); abspol = polredbest(rnf.polabs);
  bK = bnfinit(abspol, 1);
  r = #idealfactor(F, rnf.disc[1])[,1];
  E = Efac(F, rnf, B);
  beta = 2.^(1-r)*sqrt(resid(bK)*E/Pi)/resid(bF);
  mK = beta*(2/Pi)^e*2.^(-l)*(2*Pi)^(-s)*sqrt(abs(bK.nf.disc)/abs(F.disc));
  [mK, abspol, bK.nf.disc, F.disc, e, l, s, r, bK.no, bF.no, bK.reg, bF.reg, bK.tu[1], E];
}
report(L, title) = { L=vecsort(Vec(L),1); print("# ", title, ": ", #L, " fields;  m_K, pol, dK, dF, (e,l,s), r, hK, hF, RK, RF, w, E");
  for(i=1,min(#L,25), printf("%.4f %s dK=%d dF=%d (e,l,s)=(%d,%d,%d) r=%d hK=%d hF=%d RK=%.4f RF=%.4f w=%d E=%.3f\n", L[i][1],L[i][2],L[i][3],L[i][4],L[i][5],L[i][6],L[i][7],L[i][8],L[i][9],L[i][10],L[i][11],L[i][12],L[i][13],L[i][14])); }
{ \\ (A) complex cubic fields with |d| <= 600
  my(seenF=Map(), Fl=List(), L=List(), seen=Map());
  forvec(c=[[-6,6],[-8,8],[-8,8]], my(p=y^3+c[1]*y^2+c[2]*y+c[3]); if(c[1]<0||c[1]>1, next); if(!polisirreducible(p), next);
     my(d=nfdisc(p)); if(d>0 || d<-600, next); if(mapisdefined(seenF,d), next); mapput(seenF,d,1); listput(Fl, polredabs(p)));
  print("# complex cubic fields found: ", #Fl);
  for(i=1,#Fl, my(pol=subst(Fl[i],x,y), bF=bnfinit(pol,1), v, q, key);
    forvec(c=[[-2,3],[-2,2],[-1,1]], q=Mod(c[1]+c[2]*y+c[3]*y^2, pol);
      v=one(bF, q); if(v===0, next); key=v[2]; if(mapisdefined(seen,key), next); mapput(seen,key,1); listput(L, v)));
  report(L, "sextic over complex cubic F, |d_F|<=600");
}
{ \\ (B) octic over quartic F of signature (2,1)
  my(pols=[y^4-y^3+2*y-1, y^4-y-1, y^4-y^3-y^2+y+1, y^4-y^2-1, y^4-2*y^3+y^2-2*y+1, y^4-2*y^3+2*y^2-y-1, y^4-y^3-y^2-y+1, y^4-y^3+y^2+y-1, y^4-2*y^2-1, y^4-2], L=List(), seen=Map());
  for(i=1,#pols, my(bF=bnfinit(pols[i],1), v, q, key);
    forvec(c=[[-1,2],[-1,1],[-1,1],[-1,1]], q=Mod(c[1]+c[2]*y+c[3]*y^2+c[4]*y^3, pols[i]);
      v=one(bF, q, 300); if(v===0, next); key=v[2]; if(mapisdefined(seen,key), next); mapput(seen,key,1); listput(L, v)));
  report(L, "octic over quartic F of signature (2,1)");
  L=vecsort(Vec(L),1); for(sgn=1,2, my(t=[[2,0,1],[1,1,1]][sgn]); for(i=1,#L, if([L[i][5],L[i][6],L[i][7]]==t, printf("# min for (e,l,s)=%s: m_K=%.4f %s\n", t, L[i][1], L[i][2]); break)));
}
quit
