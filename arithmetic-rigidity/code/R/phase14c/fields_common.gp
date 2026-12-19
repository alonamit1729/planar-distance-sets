\\ R phase 14c: independent filter + Psi bound.  Variables set by wrapper: INFILE, X, g, DMIN, XS (vector of count thresholds), OUT
default(realprecision, 19);
PB = 100; sig = [2., 1.95, 1.9, 1.85, 1.8, 1.75, 1.7, 1.65, 1.6, 1.5, 1.4];
gam(s) = Pi^(-s/2)*gamma(s/2);
pref = vector(#sig, i, 1/(sig[i]*(sig[i]-1)*gam(sig[i])^g*zeta(sig[i])^g));
psilow(pol) = { my(nf=nfinit(pol), d=nf.disc, best=0., cor=vector(#sig,i,1.));
  forprime(p=2, PB, my(dec=idealprimedec(nf,p)); for(i=1,#sig, my(c=(1-p^(-sig[i]))^(-g)); for(j=1,#dec, c*=(1-p^(-sig[i]*dec[j].f))); cor[i]*=c));
  for(i=1,#sig, best=max(best, d^(1-sig[i]/2)*pref[i]*cor[i])); best; }
tailb(Y) = vecmax(vector(#sig,i,Y^(1-sig[i]/2)*pref[i]));
filt(INFILE, X) = { my(v=readvec(INFILE), M=Map(), n=0);
  for(k=1,#v, my(p=Pol(v[k]), D, d);
    if(!polisirreducible(p), next);
    D = nfdisc([p, 1000]);
    if(D > X && D < DMIN*10^6, next);
    if(polsturm(p) != g, next);
    d = nfdisc(p); if(d > X, next);
    my(q=polredabs(p)); if(!mapisdefined(M,q), mapput(M,q,d); n++));
  print("candidates ", #v, " fields ", n); M };
report(M, XS) = { my(K=Vec(M), L=vector(#K, i, [mapget(M,K[i]), K[i]])); L=vecsort(L,1);
  print("total fields ", #L); print("smallest: ", vector(min(#L,30), i, L[i][1]));
  for(j=1,#XS, my(mn=10.^9, c=0); for(i=1,#L, if(L[i][1]<=XS[j], c++; mn=min(mn,psilow(L[i][2]))));
     print("d <= ", XS[j], ": fields ", c, "  min Psi bound ", mn, "  tail bound at this d: ", tailb(XS[j])));
  L };
