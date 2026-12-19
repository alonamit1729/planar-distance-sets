\\ R phase 14c: Psi_F for totally real quartic (rerun of quartic_psi), cubic and quadratic fields; closes (1,2) and (1,1) at 0.9467 without N1/N3.
DMIN=1;
doall(gg, X, groups) = { g = gg; read("/home/user/planar-distance-sets/arithmetic-rigidity/code/R/phase14c/fields_common.gp");
  my(n=0, mn=10.^9, mnt=10.^9, t=getwalltime());
  foreach(groups, G, my(v=nflist(G,[1,X],0)); n+=#v;
    for(k=1,#v, mn=min(mn, psilow(v[k])); if(g<=3, my(F=bnfinit(v[k],1)); mnt=min(mnt, sqrt(F.disc)/(2^g*F.no*F.reg/(2*sqrt(F.disc)))))));
  print("degree ", g, ": totally real fields with d <= ", X, ": ", n, "; min Psi lower bound ", mn, if(g<=3, Str("; min true Psi (bnfinit) ", mnt), ""), "; tail bound for d >= X: ", tailb(X), "; Lemma 9.5: ", pref[1], "  ms ", getwalltime()-t); }
doall(2, 1000, ["C2"]);
doall(3, 40000, ["C3","S3"]);
doall(4, 3*10^6, ["C4","V4","D4","A4","S4"]);
quit
