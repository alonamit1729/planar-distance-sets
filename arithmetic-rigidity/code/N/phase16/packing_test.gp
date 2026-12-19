\\ packing_test.gp: numerical test of Theorem 16.1 on explicit fields K = F(sqrt(-q)), l = 0.
\\ For each (F,q) (F = Q[y]/f, q in F positive at all real places): U^1 = {u unit of K: u tau(u) = 1}, basis mod torsion,
\\ Lambda = {(log|sigma_rho u|)_rho complex place of F}, covol(Lambda), w_K,
\\ bound = w (1/2)^e (r^2/2)^s, r = asinh(2^(-1-e/(2s))),
\\ and the smallest value of Phi(u) = prod_Eucl 2|sin(theta/2)| prod_cx (2cosh a - 2cos phi) over u = zeta^j prod u_i^{n_i}, |n_i|<=3, u != 1.
\\ bnfinit is not certified (flag in the notes).
default(realprecision,38);
{test(f,q)=my(F,r1,r2,rq,K0,pol,a,k,K,bnf,fu,r,N,ker,U,w,z,emb,ro,Lam,cov,e,s,rr,bd,minPhi,u,ex,cnt,tu,taua,ok,seenE,seenC,al,found,tau,val,Phi);
  F=nfinit(f); r1=F.r1; r2=F.r2; if(r2==0,return(0));
  rq=nfeltembed(F,q); for(i=1,r1,if(real(rq[i])<=0,return(0)));
  K0=rnfequation(F,x^2+q,1); pol=K0[1]; a=K0[2]; k=K0[3];
  bnf=bnfinit(pol,1); K=bnf.nf; if(K.r1>0,return(0));
  taua=Mod(-x+2*k*lift(a),pol);                 \\ tau(theta) = -theta + 2k alpha
  tau=(v->subst(lift(v),x,taua));
  fu=bnf.fu; r=#fu; tu=bnf.tu; w=tu[1]; z=Mod(lift(tu[2]),pol);
  N=matrix(r,r); for(i=1,r, ex=bnfisunit(bnf,Mod(lift(fu[i]),pol)*tau(Mod(lift(fu[i]),pol))); for(j=1,r,N[j,i]=ex[j]));
  ker=matkerint(N); s=#ker; if(s!=r2,print("rank mismatch ",f," ",q," ",s," ",r2);return(0));
  U=vector(s,j,prod(i=1,r,Mod(lift(fu[i]),pol)^ker[i,j]));
  ro=polroots(pol); emb=List(); seenE=List(); seenC=List();
  for(i=1,#ro, al=subst(lift(a),x,ro[i]);
     if(abs(imag(al))<1e-20,
        found=0; for(j=1,#seenE,if(abs(seenE[j]-real(al))<1e-15,found=1)); if(!found,listput(seenE,real(al));listput(emb,[ro[i],0])),
        if(imag(al)>0, found=0; for(j=1,#seenC,if(abs(seenC[j]-al)<1e-15,found=1)); if(!found,listput(seenC,al);listput(emb,[ro[i],1])))));
  e=#seenE; if(e!=r1||#seenC!=r2,print("place mismatch");return(0));
  val=((u,i)->subst(lift(u),x,emb[i][1]));
  Phi=(u->prod(i=1,#emb, my(m=val(u,i)); if(emb[i][2]==0, abs(m-1), abs(m-1)^2/abs(m))));
  for(j=1,s, if(U[j]*tau(U[j])!=1, print("u tau u != 1: ",U[j]*tau(U[j]))));
  Lam=matrix(s,s,i,j, my(c=0,ii=0); for(m=1,#emb,if(emb[m][2]==1,ii++;if(ii==i,c=log(abs(val(U[j],m)))))); c);
  cov=abs(matdet(Lam));
  rr=asinh(2^(-1-e/(2*s))); bd=w*(1/2)^e*(rr^2/2)^s;
  minPhi=10^9; cnt=0;
  forvec(n=vector(s,i,[-3,3]), u=prod(i=1,s,U[i]^n[i]); for(j=0,w-1, my(uu=u*z^j); if(uu!=1, cnt++; minPhi=min(minPhi,Phi(uu)))));
  ok=(cov>=bd)&&(minPhi>=1-1e-9);
  print(if(ok,"ok  ","FAIL")," (e,s)=(",e,",",s,") w=",w," covol=",precision(cov,9)," bound=",precision(bd,9)," ratio=",precision(cov/bd,6)," minPhi=",precision(minPhi,9)," [",cnt," units]  F:",f," q=",q);
  1}
{fs=[y^3-2,y^3-y-1,y^3+y-1,y^3-y^2+1,y^3-3,y^3+2*y-1,y^3-y^2+y+1,
     y^4-y-1,y^4-2,y^4-y^3-1,y^4-2*y-1,y^4+y^2-y-1,
     y^5-y-1,y^5-y^3-y^2+y+1,y^5-y^4+y^2-y+1,y^5-2,y^5+y^3-1,y^5-y^3+1,
     y^6-y-1,y^6-2,y^6-y^5+y^3-y^2-1,y^6-y^2-1,
     y^7-y-1,y^7-2,y^7+y^2-1];
 qs=[1,2,3,5,7,11,y^2+1,y^2+y+1,y^2+2];
 for(i=1,#fs, if(polisirreducible(fs[i]), for(j=1,#qs, iferr(test(fs[i],qs[j]),E,print("err ",fs[i]," ",qs[j]," ",E)))));}
