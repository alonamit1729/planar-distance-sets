g=6; DMIN=300125; read("/home/user/planar-distance-sets/arithmetic-rigidity/code/R/phase14c/fields_common.gp");
{ my(X=15*10^6, M=filt("/tmp/r14/q6_15e6.txt", X), ni=0, n13=0, w);
  for(k=1,11, w=nflist([6,k],[1,X],0); for(i=1,#w, my(q=polredabs(w[i])); if(polsturm(q)!=6, error("bad")); if(!mapisdefined(M,q), mapput(M,q,nfdisc(q)); ni++)));
  print("nflist 6T1..6T11: total new ", ni);
  report(M, [10^7, 15*10^6]); }
quit
