\\ N phase 13b: totally real sextic fields with group 6T13 (not reached by the Hunter search: imprimitive), d <= X13, via nflist.
default(realprecision, 19);
PB = 100; sig = [2., 1.95, 1.9, 1.85, 1.8, 1.75, 1.7, 1.6, 1.5]; g = 6;
gam(s) = Pi^(-s/2)*gamma(s/2);
pref = vector(#sig, i, 1/(sig[i]*(sig[i]-1)*gam(sig[i])^g*zeta(sig[i])^g));
psilow(pol) = { my(nf=nfinit(pol), d=nf.disc, best=0., cor=vector(#sig,i,1.));
  forprime(p=2, PB, my(dec=idealprimedec(nf,p)); for(i=1,#sig, my(c=(1-p^(-sig[i]))^(-g)); for(j=1,#dec, c*=(1-p^(-sig[i]*dec[j].f))); cor[i]*=c));
  for(i=1,#sig, best=max(best, d^(1-sig[i]/2)*pref[i]*cor[i])); best; }
{ my(lo=1); foreach([2*10^6, 4*10^6, 8*10^6, 15*10^6, 30*10^6], hi,
    my(t=getwalltime(), v=nflist([6,13],[lo,hi],0), mn=10.^9);
    for(i=1,#v, mn=min(mn, psilow(v[i])));
    print("6T13, totally real, ", lo, " <= d <= ", hi, ": fields ", #v, "  min rigorous Psi bound ", mn, "  ms ", getwalltime()-t);
    lo=hi+1); }
quit
