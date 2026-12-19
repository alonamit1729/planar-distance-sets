\\ R phase 12: find a non-CM K/F with r = 0: F totally real cubic, K/F unramified at all finite primes, ramified at exactly two real places.
default(parisize, 400000000);
{
my(found = 0);
forstep(Dmax = 5000, 60000, 5000,
  my(L = concat(nflist("S3", [Dmax-4999, Dmax], 0), nflist("C3", [Dmax-4999, Dmax])));
  for(i = 1, #L, my(F = bnfinit(subst(L[i], x, y), 1), nar = bnfnarrow(F));
    if(F.r1 != 3 || nar[1] == F.no, next);
    for(j = 1, 3, my(inf = vector(3, k, k != j), bnr = bnrinit(F, [1, inf]), sub);
      if(bnr.no % 2, next);
      sub = subgrouplist(bnr, [2], 1);     \\ index-2 subgroups with conductor exactly the modulus
      for(s = 1, #sub, if(matdet(sub[s]) != 2, next);
        my(R = rnfkummer(bnr, sub[s]));
        print("F: ", L[i], " d_F=", F.disc, " h=", F.no, " h+=", nar[1], " Lorentzian place ", j, " K/F: ", R); found++;
        if(found >= 3, return())))));
}
