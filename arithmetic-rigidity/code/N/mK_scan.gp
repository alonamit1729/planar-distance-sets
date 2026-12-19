\\ Investigator N, phase 8.  Heuristic dense-subset constant m_K for non-CM conjugation-stable fields.
\\ m_K = beta * (2/Pi)^e * 2^-l * (2 Pi)^-s * sqrt(|d_F| N(d_{K/F})),  beta = 2^(1-r) sqrt(rho_K E/Pi)/rho_F
\\ quartic case: K = Q[x]/(x^4 + a x^2 - b), b>0  (K = F(sqrt(-q)), q in F=Q(sqrt(a^2+4b)), N(q) = -b < 0).
\\ Run: gp -q mK_scan.gp > mK_scan.log
default(realprecision, 30); default(parisize, 400000000);
resid(bnf) = { my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc))); }
\\ Euler factor E over primes of F above p <= B, given rnf
Efac(F, rnf, B) = { my(E=1.); forprime(p=2,B, my(prs=idealprimedec(F,p)); for(i=1,#prs, my(pr=prs[i], dec=rnfidealprimedec(rnf,pr), N=idealnorm(F,pr));
   if(#dec==1, if(dec[1].e==pr.e, E*=1/(1-1./N^2), E*=1/(1-1./N))))); E; }
\\ quartic: pol = x^4+a x^2-b irreducible, returns [dK, dF, r, hK, hF, RK, RF, E, mK, cbox]
quart(a, b, B=3000) = { my(pol=x^4+a*x^2-b, D=a^2+4*b, dF, bF, F, bK, relpol, rnf, r, E, beta, mK, yy);
  if(!polisirreducible(pol), return(0)); if(issquare(D), return(0));
  dF = quaddisc(D); bF = bnfinit(y^2-D, 1); F = bF.nf;
  bK = bnfinit(pol, 1); if(bK.nf.r1 != 2, return(0));
  \\ relative: X^2 + q, q = (a + sqrt D)/2 or (a - sqrt D)/2  (x^2 = (-a +- sqrt D)/2)
  relpol = x^2 + (a + y)/2; rnf = rnfinit(F, relpol);
  r = #idealfactor(F, rnf.disc[1])[,1];
  E = Efac(F, rnf, B);
  beta = 2.^(1-r)*sqrt(resid(bK)*E/Pi)/resid(bF);
  mK = beta*(2/Pi)*(1/2)*sqrt(abs(bK.nf.disc)/dF);
  [bK.nf.disc, dF, r, bK.no, bF.no, bK.reg, bF.reg, E, mK, 4*mK];
}
{ my(seen=Map(), L=List(), v, key);
  for(a=-40,40, for(b=1,120, v=quart(a,b); if(v===0, next);
     key=polredabs(x^4+a*x^2-b); if(mapisdefined(seen,key), next); mapput(seen,key,1);
     listput(L, concat([v[9], key, a, b], v))));
  L = vecsort(Vec(L), 1);
  print("# sorted by m_K: m_K, polredabs, a, b, dK, dF, r, hK, hF, RK, RF, E, m_K, c_box(=4 m_K)");
  for(i=1,min(#L,60), printf("%.4f  %-28s a=%d b=%d dK=%d dF=%d r=%d hK=%d hF=%d RK=%.4f RF=%.4f E=%.4f cbox=%.3f\n", L[i][1], L[i][2], L[i][3], L[i][4], L[i][5], L[i][6], L[i][7], L[i][8], L[i][9], L[i][10], L[i][11], L[i][12], L[i][14]));
  print("# number of fields: ", #L, ";  min m_K = ", L[1][1]);
  \\ smallest discriminants
  L = vecsort(L, (u,w)->sign(abs(u[5])-abs(w[5])));
  print("# sorted by |dK|");
  for(i=1,min(#L,40), printf("dK=%d dF=%d m_K=%.4f %s\n", L[i][5], L[i][6], L[i][1], L[i][2]));
}
