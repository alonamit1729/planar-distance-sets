g=5; DMIN=14641; read("/home/user/planar-distance-sets/arithmetic-rigidity/code/R/phase14c/fields_common.gp");
{ my(M=filt("/tmp/r14/q5_2e7.txt", 2*10^7), L);
  L=report(M, [10^6,2*10^6,3*10^6,4*10^6,5*10^6,8*10^6,10^7,2*10^7]);
  write("/tmp/r14/q5_fields.txt", L); }
quit
