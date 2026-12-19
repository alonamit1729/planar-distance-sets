\\ R phase 14c: filter chunks of Hunter candidates (quintic, X = 2e7); write [disc, polredabs] per field found.  CH = list of chunk files, OUTF
g=5; DMIN=14641; X=2*10^7;
{ for(c=1,#CH, my(v=readvec(CH[c]), M=Map());
    for(k=1,#v, my(p=Pol(v[k]), D, d);
      if(!polisirreducible(p), next);
      D = nfdisc([p, 1000]);
      if(D > X && D < DMIN*10^6, next);
      if(polsturm(p) != g, next);
      d = nfdisc(p); if(d > X, next);
      my(q=polredabs(p)); if(!mapisdefined(M,q), mapput(M,q,d); write(OUTF, [d, q])));
    v=0; print("chunk ", CH[c], " done")); }
quit
