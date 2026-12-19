g=6; DMIN=300125; read("/home/user/planar-distance-sets/arithmetic-rigidity/code/R/phase14c/fields_common.gp");
{ my(X=15*10^6, w, mn=10.^9, t=getwalltime()); w=nflist([6,13],[1,X],0);
  for(i=1,#w, if(polsturm(w[i])!=6, error("bad")); mn=min(mn,psilow(w[i])));
  print("6T13 totally real d<=", X, ": fields ", #w, " min Psi bound ", mn, " ms ", getwalltime()-t);
  for(k=1,16, my(c=0); if(k!=13 && k<12, next); ); }
quit
