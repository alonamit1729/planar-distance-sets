read("chev.gp");
\\ scan(list of base polynomials, coefficient bound, certify)
mins = Map(); cnts = Map(); bad = 0; tot = 0; chevtab = Map(); minslack = Map();
upd(M, key, val, info) = { my(z); if (!mapisdefined(M, key, &z) || val < z[1], mapput(M, key, [val, info])); }
inc(M, key) = { my(z = 0); mapisdefined(M, key, &z); mapput(M, key, z + 1); }
scan(pols, B, certify = 0) = {
  my(nF, n, zk, dpol, v, seen);
  for (ip = 1, #pols,
    nF = nfinit(pols[ip]); n = poldegree(pols[ip]); zk = nF.zk; seen = Map();
    forvec(c = vector(n, i, [-B, B]),
      dpol = lift(sum(i = 1, n, c[i]*zk[i])); if (dpol == 0, next);
      v = iferr(alarm(60, one(pols[ip], dpol, certify)), E, print("ERR ", pols[ip], " ", dpol, " ", E); -1);
      if (v === 0, next); if (type(v) != "t_VEC", print("TIMEOUT/ERR ", pols[ip], " ", dpol); bad++; next);
      if (mapisdefined(seen, [v[4], v[16]]), next); mapput(seen, [v[4], v[16]], 1);
      tot++;
      my(sig = [v[1], v[2], v[3]], fail = 0);
      if (!v[12], fail = 1; print("CHEVALLEY FAILS"));
      if (!v[14], fail = 1; print("LEMMA CHEV FAILS"));
      if (v[18] < 1, fail = 1; print("KAPPA BOUND FAILS"));
      if (abs(v[19] - 1) > 1e-15, fail = 1; print("CNF1 / LEMMA REG FAILS"));
      if (v[20] < 1 - 1e-15, fail = 1; print("(23) FAILS"));
      if (v[21] < 1, fail = 1; print("RESIDUE BOUND FAILS"));
      if (!v[22], fail = 1; print("XI FAILS"));
      if (v[24] < 1, fail = 1; print("PACKING/MINKOWSKI BOUND FAILS"));
      if (fail, bad++; print(pols[ip], " ", dpol, " ", v));
      upd(mins, sig, v[16], [pols[ip], dpol, v[4], v[18], v[5], v[6], v[7]]);
      upd(minslack, sig, v[23], 0);
      inc(cnts, sig);
      inc(chevtab, [v[8], v[9], v[5] > 1]);   \\ (t, unit index, h_F>1)
      write(LOGF, pols[ip], " ", dpol, " ", precision(v, 9));
    ));
}
report() = {
  my(K = Mat(mins)[,1], z, c, sl);
  print("fields: ", tot, "   failures: ", bad);
  print("sig(e,l,s) | #fields | min kappa^2 | proved bound | ratio | F, d, disc K, hF, hK, r | min slack in Lemma chev");
  for (i = 1, #K, z = mapget(mins, K[i]); c = mapget(cnts, K[i]); sl = mapget(minslack, K[i]);
    print(K[i], " | ", c, " | ", precision(z[1], 9), " | ", precision(z[1]/z[2][4], 9), " | ", precision(z[2][4], 9), " | ", z[2][1], ", ", z[2][2], ", ", z[2][3], ", ", z[2][5], ", ", z[2][6], ", ", z[2][7], " | ", sl[1]));
  K = Mat(chevtab)[,1]; print("Chevalley formula verified: (t, unit norm index, h_F>1) : count");
  for (i = 1, #K, print(K[i], " : ", mapget(chevtab, K[i])));
}
