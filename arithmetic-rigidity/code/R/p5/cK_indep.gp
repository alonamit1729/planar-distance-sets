\\ Reviewer phase 5: independent c_K. L(1,chi) = Res zeta_K / Res zeta_F from lfun (no class numbers, regulators or unit indices);
\\ splitting by the quadratic residue symbol of -alpha in the residue field (rnfidealprimedec only at primes dividing 2*alpha*disc).
default(realprecision,30);
res1(pol)={ if(poldegree(pol)==1, return(1.)); my(L=lfuncreate(pol)); polcoef(lfun(L,1+x+O(x^2)),-1) }
cK(polF,al,B=200000)={my(F=nfinit(polF),g=poldegree(polF),rnf=rnfinit(F,x^2+Mod(al,polF)),polK=rnf.polabs,dK=abs(nfdisc(polK)),dF=abs(F.disc),ND=dK/dF^2,
   bad=2*ND*abs(norm(Mod(al,polF))), r=0, E=1., rhoF=res1(polF), rhoK=res1(polK), Elow);
  forprime(p=2,B, my(prs=idealprimedec(F,p)); for(i=1,#prs, my(pr=prs[i],N=idealnorm(F,pr),typ);
     if(bad%p==0, my(dec=rnfidealprimedec(rnf,pr)); typ=if(#dec==2,1,if(dec[1].e==pr.e,-1,0)),
        my(modpr=nfmodprinit(F,pr), t=nfmodpr(F,-al,modpr)); typ=if(t^((N-1)/2)==1,1,-1));
     if(typ==0, r++; E*=1/(1-1./N)); if(typ==-1, E*=1/(1-1./N^2))));
  Elow=E; E*=exp(g/(2.*B*log(B)));  \\ crude upper estimate of the tail of the inert product: sum_{p>B} g/p^2 /2 ~ g/(2 B log B)
  my(L1=rhoK/rhoF, c2=4.^(1-r)*(2/Pi)^(2*g)*dF*ND*L1*Elow/(Pi*rhoF));
  [g,dF,ND,r,L1,sqrt(c2),sqrt(c2*E/Elow), 2.^(1-r)*sqrt(L1*Elow/(Pi*rhoF))];}
row(name,polF,al)={my(v=cK(polF,al)); printf("%-22s g=%d dF=%-5d Ndisc=%-4d r=%d  L(1,chi)=%.6f  beta_K=%.5f  %.5f <= c_K <~ %.5f\n",name,v[1],v[2],v[3],v[4],v[5],v[8],v[6],v[7]);}
{
row("Q(sqrt-3)",y,3); row("Q(i)",y,1); row("Q(sqrt-7)",y,7); row("Q(sqrt-5)",y,5); row("Q(sqrt-23)",y,23); row("Q(sqrt-15)",y,15);
row("Q(zeta12)",y^2-3,1); row("Q(zeta5)",y^2-y-1,y+2); row("Q(zeta8)",y^2-2,1);
row("Q(sqrt-3,sqrt5)",y^2-y-1,3);
row("Q(sqrt13,sqrt-2) h=3",y^2-y-3,2);
row("Q(sqrt17,sqrt-(2y+5)) h=4",y^2-y-4,2*y+5);
row("Q(sqrt2,sqrt-3)",y^2-2,3); row("Q(sqrt13,sqrt-3)",y^2-y-3,3);row("Q(sqrt17,sqrt-3)",y^2-y-4,3);
row("Q(zeta7)",y^3+y^2-2*y-1,7); row("Q(zeta9)",y^3-3*y+1,3);
row("Q(zeta7)+(sqrt-3)",y^3+y^2-2*y-1,3); row("Q(zeta9)+(i)",y^3-3*y+1,1);row("Q(zeta7)+(i)",y^3+y^2-2*y-1,1);
row("Q(zeta16)",polsubcyclo(16,4,y)[1],1);
row("Q(zeta15)",y^4-y^3-4*y^2+4*y+1,3); row("Q(zeta20)",y^4-5*y^2+5,1); row("Q(zeta24)",y^4-4*y^2+1,1);
}
quit
