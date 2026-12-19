g=5; DMIN=14641; read("/home/user/planar-distance-sets/arithmetic-rigidity/code/R/phase14c/fields_common.gp");
{ my(v=readvec("/tmp/r14/q5all.txt"), M=Map());
  for(i=1,#v, mapput(M, v[i][2], v[i][1]));
  report(M, [10^6,2*10^6,3*10^6,4*10^6,5*10^6,8*10^6,10^7,2*10^7]);
  \\ Galois groups among d <= 8e6
  my(K=Vec(M), cnt=Map()); for(i=1,#K, if(mapget(M,K[i])<=8*10^6, my(t=polgalois(K[i])[3]); mapput(cnt,t, if(mapisdefined(cnt,t), mapget(cnt,t)+1, 1))));
  print("Galois groups (5Tk: count) for d <= 8e6: ", Mat(cnt));
  my(n=0); foreach(["C5","D5","F5"], G, my(w=iferr(nflist(G,[1,8*10^6],0), E, [])); for(i=1,#w, n++; if(!mapisdefined(M, polredabs(w[i])), print("MISSING from Hunter list: ", w[i])))); print("nflist C5,D5,F5 totally real d<=8e6: ", n, " fields, all checked against the Hunter list"); }
quit
