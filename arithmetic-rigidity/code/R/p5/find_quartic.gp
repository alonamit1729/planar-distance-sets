{forstep(d=5,40,1, if(!isfundamental(d),next); my(polF=if(d%4==1,y^2-y-(d-1)/4,y^2-d/4), bF=bnfinit(polF,1), rt=polroots(polF));
 for(a=1,12,for(b=-5,5, my(al=a+b*y); if(real(subst(al,y,rt[1]))<=0||real(subst(al,y,rt[2]))<=0,next);
   my(rnf=rnfinit(bF.nf,x^2+Mod(al,polF)), polK=rnf.polabs); if(!polisirreducible(polK),next);
   my(bK=bnfinit(polK,1), fa=idealfactor(bF.nf,rnf.disc[1]));
   if(bK.no/bF.no>=3 && abs(bK.nf.disc)<60000, print([d,al,abs(bK.nf.disc),bK.cyc,bF.no,#fa[,1],bK.tu[1], #nfgaloisconj(bK.nf)])))))}
quit
