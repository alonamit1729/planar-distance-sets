\\ N phase 13b: rigorous lower bounds for Psi_F = sqrt(d_F)/rho_F over all totally real quartic fields with d_F <= X.
\\ xi_F(1) <= xi_F(sigma)  =>  Psi_F >= d^(1-sigma/2) / ( sigma(sigma-1) gam(sigma)^4 zeta_F(sigma) ),  gam(s)=Pi^(-s/2)Gamma(s/2),
\\ zeta_F(sigma) <= zeta(sigma)^4 * prod_{p<=PB} (1-p^-sigma)^4 / prod_{P|p}(1-NP^-sigma)   (primes above PB bounded by the split case).
default(realprecision, 19); default(parisize, 3000000000);
X = 3*10^6; PB = 60; sig = [2., 1.8, 1.65, 1.5, 1.4];
gam(s) = Pi^(-s/2)*gamma(s/2);
pref = vector(#sig, i, 1/(sig[i]*(sig[i]-1)*gam(sig[i])^4*zeta(sig[i])^4));
psilow(pol) = { my(nf=nfinit(pol), d=nf.disc, best=0., cor=vector(#sig,i,1.));
  forprime(p=2, PB, my(dec=idealprimedec(nf,p)); for(i=1,#sig, my(c=(1-p^(-sig[i]))^(-4)); for(j=1,#dec, c*=(1-p^(-sig[i]*dec[j].f))); cor[i]*=c));
  for(i=1,#sig, best=max(best, d^(1-sig[i]/2)*pref[i]*cor[i])); [best, d]; }
{ my(t=getwalltime(), n=0, mn=10.^9, low=List(), hist=vector(8));
  foreach(["C4","V4","D4","A4","S4"], G, my(v=nflist(G,[1,X],0)); n+=#v;
    for(k=1,#v, my(r=psilow(v[k])); if(r[1]<mn, mn=r[1]; print("new min ", r, " ", v[k]));
      if(r[1]<40, listput(low,[r[1],r[2],v[k]])); for(j=1,8, if(r[1]>=5*j+5, hist[j]++))));
  print("fields: ", n, "  min rigorous Psi bound: ", mn, "  time ms ", getwalltime()-t);
  print("number of fields with bound >= 10,15,20,...,45: ", hist);
  low=vecsort(Vec(low)); print("fields with bound < 40: ", #low); for(i=1,min(#low,60), print(low[i]));
  print("tail: for d >= X, Psi >= max_sigma d^(1-sigma/2)*pref = ", vecmax(vector(#sig,i,X^(1-sig[i]/2)*pref[i])));
}
quit
