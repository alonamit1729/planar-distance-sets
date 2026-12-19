default(realprecision,30);
\\ (A) exact finite identity: #{delta in O_F tot.pos. in box, inert primes to even power} == D_box from r_enum.py
crit(polF,relpol,X1,X2)={
  my(F=nfinit(subst(polF,x,y)),rnf=rnfinit(F,relpol),w=F.zk,r1=F.roots[1],r2=F.roots[2],cnt=0,M,B,ty=Map());
  \\ enumerate a+b*w2 with both embeddings in (0,X1] x (0,X2]
  my(e1=subst(lift(F.zk[2]),y,r1),e2=subst(lift(F.zk[2]),y,r2),z1=subst(lift(F.zk[1]),y,r1));
  if(abs(z1-1)>1e-9,error("basis"));
  \\ b = (d1-d2)/(e1-e2), range
  my(bmax=ceil(max(X1,X2)/abs(e1-e2))+1);
  for(b=-bmax,bmax, my(lo=max(-b*e1,-b*e2),hi=min(X1-b*e1,X2-b*e2));
    for(a=floor(lo)+1,floor(hi+1e-12),
      my(d1=a+b*e1,d2=a+b*e2); if(d1<=1e-12||d2<=1e-12,next);
      my(fa=idealfactor(F,[a,b]~),ok=1);
      for(i=1,#fa[,1], if(fa[i,2]%2, my(P=fa[i,1],key=[P.p,P.gen[2]],t);
         if(mapisdefined(ty,key,&t),,t=#rnfidealprimedec(rnf,P)+ (rnfidealprimedec(rnf,P)[1].e>P.e); mapput(ty,key,t));
         if(t==1,ok=0;break)));
      cnt+=ok));
  cnt;
}
\\ physical embedding = root where delta<=4R^2; either order gives the same count by symmetry of the set of fields
print("zeta12 R=40 r=1: criterion count ",crit(x^2-3,x^2+1,6400,4), "   (D_box = 2846)");
print("zeta12 R=80 r=1: criterion count ",crit(x^2-3,x^2+1,25600,4), "   (D_box = 10498)");
print("zeta5  R=40 r=1: criterion count ",crit(x^2-5,x^2+(5+y)/2,6400,4), "   (D_box = 3535)");
print("zeta5  R=80 r=1: criterion count ",crit(x^2-5,x^2+(5+y)/2,25600,4), "   (D_box = 13064)");
\\ (B) lens inequality lambda(1-tau) >= tau^(3/2)
lam(t)=2/Pi*(acos(t)-t*sqrt(1-t^2));
my(m=10);for(k=1,100000,my(tau=k/100000.);m=min(m,lam(1-tau)/tau^1.5));print("min lambda(1-tau)/tau^1.5 on grid = ",m);
\\ (C) independent rerun of the quartic bound
t(N)=min(1,sqrt(N)/(4*(1-1/N)));
{my(worst=10^9,wd=0,cnt=0);
for(d=5,500,if(!isfundamental(d),next);cnt++;
  my(bq=bnfinit(x^2-d),hR=bq.no*bq.reg,X=32*d/(Pi^3*hR),Tm=4.,T3=4.);
  bnfcertify(bq);
  forprime(p=3,13,my(dec=idealprimedec(bq,p),tt=prod(i=1,#dec,t(p^dec[i].f)));Tm*=tt;if(p==3,T3*=tt));
  my(L=X*min(Tm/4,min(1/2,T3/12)));if(L<worst,worst=L;wd=d));
print("quartic bound: ",cnt," fields, min L = ",worst," at d=",wd);
\\ Hua check numerically: max of L(1,chi_d)/(log(d)/2+1) for fundamental d<=20000
my(mx=0,md=0);for(d=5,20000,if(!isfundamental(d),next);my(L1=2*qfbclassno(d)*quadregulator(d)/sqrt(d),q=L1/(log(d)/2+1));if(q>mx,mx=q;md=d));
print("max L(1,chi_d)/(log(d)/2+1), d<=20000: ",mx," at d=",md);
print("tail at 500: ",(t(3)*t(5)*t(7)*t(11)*t(13))^2*128*sqrt(500)/(Pi^3*(log(500)+2)));
}
