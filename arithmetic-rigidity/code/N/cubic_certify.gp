\\ N phase 8: bnfcertify for all cubic fields used in sextic_proof2 (set KIND, LO, HI before loading). Prints the number certified.
default(parisize, 2000000000);
{ my(L, n=0); if(KIND==1, L = nflist("S3", [LO, HI], 1), L = concat(nflist("S3", [LO, HI], 0), nflist("C3", [LO, HI])));
  for(i=1,#L, if(bnfcertify(bnfinit(L[i],1)) == 1, n++, print("NOT CERTIFIED ", L[i])));
  print("# KIND=", KIND, " [", LO, ",", HI, "]: ", #L, " cubic fields, ", n, " certified"); }
quit
