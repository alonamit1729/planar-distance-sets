\\ Reviewer: trend of A'(X)/prediction for square boxes X=(t,t), t up to T (no enumeration of z)
default(realprecision,38);
read("quartic_brute.gp");
trend(polF,al,T)={my(bF=bnfinit(polF,1),F=bF.nf,rnf=rnfinit(F,x^2+Mod(al,polF)),bK=bnfinit(rnf.polabs,1),rF=F.roots,om=F.zk[2],
  o1=subst(lift(om),y,rF[1]),o2=subst(lift(om),y,rF[2]),det=o2-o1,fa=idealfactor(F,rnf.disc[1]),ram=fa[,1],r=#ram,bb=betaK(bF,rnf,bK),L=List());
  my(vmax=ceil(2*T/abs(det))+1);
  for(v=-vmax,vmax, my(lo=max(-v*o1,-v*o2), hi=min(T-v*o1,T-v*o2)); for(u=floor(lo)+1,floor(hi), my(d1=u+v*o1,d2=u+v*o2);
     if(d1<=0||d2<=0||d1>T||d2>T,next);
     if(nfhilbert(F,u+v*om,-al)==1, listput(L,max(d1,d2)))));
  my(W=vecsort(Vec(L)));
  printf("F: %Ps alpha=%Ps beta=%.5f\n",polF,al,bb[2]);
  forstep(k=4,2*log(T)/log(10)+0.001,0.5, my(x=10.^k,t=sqrt(x),c=vecsearch_le(W,t), pred=bb[2]*x/(sqrt(abs(F.disc))*sqrt(log(x))));
     printf("  x=10^%.1f  A'=%d  A'/pred=%.4f   (A'/pred-1)*log x = %.3f\n",k,c,c/pred,(c/pred-1)*log(x)));}
vecsearch_le(W,t)={my(lo=0,hi=#W); while(lo<hi, my(m=(lo+hi+1)\2); if(W[m]<=t,lo=m,hi=m-1)); lo}
trend(y^2-3,1,4000);
trend(y^2-y-4,2*y+5,4000);
trend(y^2-y-3,2,4000);
quit
