\\ Reviewer's independent computation of c_K (derived before reading C's notes).
\\ c_K = 2^(1-r) (2/pi)^g sqrt(d_F N(d_{K/F})) sqrt(L(1,chi) E/(pi rho_F))
default(realprecision,30); default(parisize,"2G");
res1(bnf)= my(n=bnf.nf); 2^n.r1*(2*Pi)^n.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(n.disc)));
cK(polK,polF,B=10^6)={
  my(K=bnfinit(polK,1),F=bnfinit(polF,1),g=poldegree(polF),dK=abs(K.disc),dF=F.disc,Nd=dK/dF^2,L,E=1.,r=0,dec,decK);
  L=res1(K)/res1(F);
  forprime(p=2,B,
    dec=idealprimedec(F,p); decK=idealprimedec(K,p);
    \\ for each prime P of F above p decide split/inert/ramified in K via counting primes of K above p with compatible (e,f)
    foreach(dec,P,
      my(NP=p^P.f, typ=0);
      \\ find type: use relative: primes of K above p; a prime Q above P has f(Q) in {f, 2f}, e(Q) in {e,2e}
      \\ robust way: factor polK's relative behaviour through ideal norm counting
      my(cand=select(Q->(Q.f%P.f==0)&&(Q.e%P.e==0),decK));
      \\ decide by membership: Q lies over P iff P's uniformizer generator pair is in Q: test idealval(K, embedding...) -- done below via rnf
      0));
  0;
}
\\ simpler: use rnf machinery
cK2(polF,relpol,B=10^5)={
  my(F=bnfinit(subst(polF,x,y),1),rnf=rnfinit(F,relpol),K=bnfinit(rnf.polabs,1),g=poldegree(polF),dF=F.disc,dK=abs(K.disc),Nd=dK/dF^2,L,E=1.,r=0,dec,fa);
  L=res1(K)/res1(F);
  forprime(p=2,B,
    dec=idealprimedec(F,p);
    foreach(dec,P,
      my(NP=p^P.f*1.);
      if(NP>B^2,next);
      fa=rnfidealprimedec(rnf,P);
      if(#fa==2, , if(fa[1].e > P.e, r++; E*=1/(1-1/NP), E*=1/(1-1/NP^2)))));
  my(c=2^(1-r)*(2/Pi)^g*sqrt(dF*Nd)*sqrt(L*E/(Pi*res1(F))));
  [g,dF,Nd,r,K.no,F.no,L,E,c];
}
print("Q(i)      ",cK2(x-1,x^2+1));
print("Q(sqrt-3) ",cK2(x-1,x^2+3));
print("Q(sqrt-7) ",cK2(x-1,x^2+7));
print("Q(sqrt-2) ",cK2(x-1,x^2+2));
print("Q(zeta12) ",cK2(x^2-3,x^2+1));
print("Q(zeta5)  ",cK2(x^2-5,x^2+(5+y)/2));
print("Q(zeta8)  ",cK2(x^2-2,x^2+1));
