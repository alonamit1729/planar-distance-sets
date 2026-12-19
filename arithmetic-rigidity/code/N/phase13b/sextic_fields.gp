\\ N phase 13b: all totally real sextic fields with d_F <= X, and a rigorous lower bound for Psi_F.
\\ Primitive fields: Hunter search (sextic_hunter.py, file INFILE).  Imprimitive fields (a quadratic or cubic subfield):
\\ nflist, transitive groups 6T1..6T11 and 6T13 (the primitive groups are 6T12, 6T14, 6T15, 6T16).
default(realprecision, 19);
PB = 100; sig = [2., 1.95, 1.9, 1.85, 1.8, 1.75, 1.7, 1.6, 1.5]; g = 6; DMIN = 300125;
gam(s) = Pi^(-s/2)*gamma(s/2);
pref = vector(#sig, i, 1/(sig[i]*(sig[i]-1)*gam(sig[i])^g*zeta(sig[i])^g));
psilow(pol) = { my(nf=nfinit(pol), d=nf.disc, best=0., cor=vector(#sig,i,1.));
  forprime(p=2, PB, my(dec=idealprimedec(nf,p)); for(i=1,#sig, my(c=(1-p^(-sig[i]))^(-g)); for(j=1,#dec, c*=(1-p^(-sig[i]*dec[j].f))); cor[i]*=c));
  for(i=1,#sig, best=max(best, d^(1-sig[i]/2)*pref[i]*cor[i])); best; }
{ my(M=Map(), n=0, t=getwalltime(), nh=0, ni=0, v);
  v=readvec(INFILE);
  for(k=1,#v, my(p=Pol(v[k]), D, d);
    if(!polisirreducible(p), next);
    D = nfdisc([p, 1000]);
    if(D > X && D < DMIN*10^6, next);
    if(polsturm(p) != g, next);
    d = nfdisc(p); if(d > X, next);
    my(q=polredabs(p)); if(!mapisdefined(M,q), mapput(M,q,d); nh++));
  print("Hunter: candidates ", #v, "  fields with d <= X: ", nh, "  time ms ", getwalltime()-t);
  v=0;
  for(k=1,11, my(w=nflist([6,k],[1,X],0)); for(i=1,#w, my(q=polredabs(w[i])); if(poldegree(q)!=6 || polsturm(q)!=6, error("bad")); if(!mapisdefined(M,q), mapput(M,q,nfdisc(q)); ni++)));
  print("nflist (groups 6T1..6T11): new fields ", ni);
  my(K=Vec(M), L=vector(#K, i, [mapget(M,K[i]), K[i]])); L=vecsort(L,1);
  print("X = ", X, "  total fields ", #L, "  time ms ", getwalltime()-t);
  print("smallest discriminants: ", vector(min(#L,30), i, L[i][1]));
  my(mn=10.^9, low=List());
  for(i=1,#L, my(b=psilow(L[i][2])); if(b<mn, mn=b; print("new min Psi bound ", b, " d=", L[i][1], " ", L[i][2])); if(b<100, listput(low,[b,L[i][1],L[i][2]])));
  print("min rigorous Psi bound over the ", #L, " fields: ", mn);
  print("fields with bound < 100: ", #low); low=vecsort(Vec(low),1); for(i=1,min(#low,30), print(low[i]));
  print("tail: d >= X: Psi >= ", vecmax(vector(#sig,i,X^(1-sig[i]/2)*pref[i])), "   (Lemma 9.5: ", pref[1], ")");
  forstep(Y=10^7, X, 10^7, print("fields with d <= ", Y, ": ", sum(i=1,#L, L[i][1]<=Y)));
}
quit
