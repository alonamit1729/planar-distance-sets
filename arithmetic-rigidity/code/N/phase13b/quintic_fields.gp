\\ N phase 13b: exact filter for quintic_hunter.py output.  Usage: gp -q -D parisize=1G quintic_fields.gp  with INFILE, X set by the caller.
\\ For each candidate: irreducible, 5 real roots, field discriminant <= X.  Distinct fields by polredabs.
\\ Then rigorous lower bound for Psi_F = sqrt(d)/rho_F from xi_F(1) <= xi_F(sigma) with the true Euler factors at p <= PB.
default(realprecision, 19);
PB = 100; sig = [2., 1.9, 1.8, 1.7, 1.6, 1.5, 1.4]; g = 5;
gam(s) = Pi^(-s/2)*gamma(s/2);
pref = vector(#sig, i, 1/(sig[i]*(sig[i]-1)*gam(sig[i])^g*zeta(sig[i])^g));
psilow(pol) = { my(nf=nfinit(pol), d=nf.disc, best=0., cor=vector(#sig,i,1.));
  forprime(p=2, PB, my(dec=idealprimedec(nf,p)); for(i=1,#sig, my(c=(1-p^(-sig[i]))^(-g)); for(j=1,#dec, c*=(1-p^(-sig[i]*dec[j].f))); cor[i]*=c));
  for(i=1,#sig, best=max(best, d^(1-sig[i]/2)*pref[i]*cor[i])); best; }
{ my(v=readvec(INFILE), M=Map(), n=0, t=getwalltime());
  for(k=1,#v, my(p=Pol(v[k]), D, d);
    if(!polisirreducible(p), next);
    D = nfdisc([p, 1000]);                       \\ disc of an order maximal at primes <= 1000: d_F * (index)^2, index prime to p<=1000
    if(D > X && D < 14641*10^6, next);           \\ then d_F >= D/l^2 > X unless l>1000, which needs D >= 14641*10^6
    if(polsturm(p) != 5, next);
    d = nfdisc(p); if(d > X, next);
    my(q=polredabs(p)); if(!mapisdefined(M,q), mapput(M,q,d); n++));
  my(K=Vec(M), L=vector(#K, i, [mapget(M,K[i]), K[i]])); L=vecsort(L,1);
  print("X = ", X, "  candidates ", #v, "  fields ", #L, "  time ms ", getwalltime()-t);
  print("smallest discriminants: ", vector(min(#L,40), i, L[i][1]));
  my(mn=10.^9, low=List());
  for(i=1,#L, my(b=psilow(L[i][2])); if(b<mn, mn=b; print("new min Psi bound ", b, " d=", L[i][1], " ", L[i][2])); if(b<60, listput(low,[b,L[i][1],L[i][2]])));
  print("min rigorous Psi bound over the ", #L, " fields: ", mn);
  print("fields with bound < 60: ", #low); low=vecsort(Vec(low),1); for(i=1,min(#low,30), print(low[i]));
  print("tail: d >= X: Psi >= ", vecmax(vector(#sig,i,X^(1-sig[i]/2)*pref[i])), "   (Lemma 9.5: ", pref[1], ")");
  for(c=1,5, my(Y=c*10^6); if(Y<=X, print("fields with d <= ", Y, ": ", sum(i=1,#L, L[i][1]<=Y))));
}
quit
