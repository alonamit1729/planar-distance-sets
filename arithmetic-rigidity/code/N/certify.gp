\\ N phase 8: unconditional certification (bnfcertify) of the class groups and units used in quartic_min.log, and of the two smallest sextic fields.
{ my(P=[x^4-x^3+2*x-1, x^4-x^2-1, x^4-2*x^3+x^2-2*x+1, x^4-2*x^2-4*x-2, x^4-2*x^3-2*x+1, x^4-3*x^2-6*x-3, x^4-x^3-x^2-x+1, x^4-x^3-2*x^2-x+1, x^4-3*x^2-2,
        x^6-x^5+4*x^4-4*x^3+5*x^2-3*x+1, x^6-3*x^5+5*x^3-3*x+1]);
  for(i=1,#P, my(b=bnfinit(P[i],1)); print(P[i], "  disc=", b.nf.disc, " h=", b.no, " reg=", precision(b.reg,9), "  bnfcertify=", bnfcertify(b))); }
print("version ", version()); print(#nflist("S3", [1, 1000], 1), " complex cubic fields with |d| <= 1000 (nflist)");
quit
