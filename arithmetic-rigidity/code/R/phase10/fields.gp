\\ small-discriminant base fields F by signature, from nflist (PARI 2.15), reduced with polredbest
getf(grps, X, s, n) = { my(L = [], D, perm); for(i = 1, #grps, L = concat(L, iferr(nflist(grps[i], [1, X], s), E, [])));
  D = apply(p -> abs(nfdisc(p)), L); perm = vecsort(D, , 1); L = vecextract(L, perm);
  apply(p -> subst(polredbest(p), x, y), L[1..min(n, #L)]) };
