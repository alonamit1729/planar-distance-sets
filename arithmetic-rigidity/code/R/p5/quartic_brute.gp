\\ Reviewer phase 5: brute-force test of Theorem A for a quartic CM field K = F(sqrt(-alpha)), a = O_K.
\\ A  = { N_{K/F}(z) : z in O_K, |sigma_j z|^2 <= X_j }   (enumeration of z by qfminim)
\\ A' = { delta >> 0 in O_F cap B(X) : delta in N(K^*) }  (Hilbert symbols), S-box = same with only "even valuation at inert primes"
default(realprecision,38);
betaK(bF,rnf,bK,B=200000)={my(F=bF.nf,fa=idealfactor(F,rnf.disc[1]),r=#fa[,1],E=1.,rhoF,rhoK);
  rhoF=2^F.r1*bF.no*bF.reg/(2*sqrt(abs(F.disc))); rhoK=(2*Pi)^(bK.nf.r2)*bK.no*bK.reg/(bK.tu[1]*sqrt(abs(bK.nf.disc)));
  for(i=1,r,E*=1/(1-1./idealnorm(F,fa[i,1])));
  forprime(p=2,B,my(prs=idealprimedec(F,p));for(i=1,#prs,my(dec=rnfidealprimedec(rnf,prs[i])); if(#dec==1&&dec[1].e==prs[i].e,E*=1/(1-1./idealnorm(F,prs[i])^2))));
  [r, 2.^(1-r)*sqrt(rhoK/rhoF*E/(Pi*rhoF))];}
test(polF,al,X1,X2)={my(bF=bnfinit(polF,1),F=bF.nf,rnf=rnfinit(F,x^2+Mod(al,polF)),polK=rnf.polabs,bK=bnfinit(polK,1),K=bK.nf,
   rF=F.roots, om=F.zk[2], zk=K.zk, rK=K.roots, emb, fa=idealfactor(F,rnf.disc[1]), ram=fa[,1], r=#ram, bb=betaK(bF,rnf,bK));
  \\ theta_F as element of K (root of polF in K), to order the embeddings of K consistently with those of F
  my(th=nfisincl(polF,polK)[1], o1=subst(lift(om),y,rF[1]), o2=subst(lift(om),y,rF[2]), s=vector(2), X=[X1,X2]);
  for(j=1,2, my(v=subst(th,x,rK[j])); s[j]=if(abs(v-rF[1])<abs(v-rF[2]),1,2));
  if(s[1]==s[2],error("embedding order"));
  emb=matrix(2,4,j,k,subst(lift(zk[k]),x,rK[j]));  \\ row j: embedding rK[j], lying over real place s[j]
  my(G=matrix(4,4,a,b,sum(j=1,2,real(conj(emb[j,a])*emb[j,b])/X[s[j]])));
  my(res=qfminim(G,2.0000001,10^8,2), V=res[3], n=0, Aset=List(), det=o2-o1);
  for(i=1,#V, my(z=V[,i], n1=norml2(emb[1,]*z), n2=norml2(emb[2,]*z), d=vector(2)); d[s[1]]=n1; d[s[2]]=n2;
    if(d[1]<=X1*(1+1e-12) && d[2]<=X2*(1+1e-12), n+=2; my(v=round((d[2]-d[1])/det), u=round(d[1]-v*o1));
      if(abs(u+v*o1-d[1])>1e-6||abs(u+v*o2-d[2])>1e-6,error("rounding"));
      listput(Aset,[u,v])));
  n++; \\ z = 0
  my(A=Set(Vec(Aset)), nA=#A, nAp=0, nS=0, nbox=0, missing=0, sub=1);
  \\ loop over totally positive delta = u + v*om in the box
  my(vmax=ceil((X1+X2)/abs(det))+1, Ap=List());
  for(v=-vmax,vmax, my(lo=max(-v*o1,-v*o2), hi=min(X1-v*o1,X2-v*o2)); for(u=floor(lo)+1,floor(hi), my(d1=u+v*o1,d2=u+v*o2);
     if(d1<=0||d2<=0||d1>X1||d2>X2,next); nbox++;
     my(del=u+v*om, f=idealfactor(F,del), inS=1, loc=1);
     for(i=1,#f[,1], my(h=nfhilbert(F,del,-al,f[i,1])); if(h==-1, loc=0; my(isram=0); for(k=1,r,if(f[i,1]==ram[k],isram=1)); if(!isram, inS=0)));
     for(k=1,r, if(nfhilbert(F,del,-al,ram[k])==-1, loc=0));
     if(inS,nS++); if(loc, nAp++; listput(Ap,[u,v]))));
  my(Aps=Set(Vec(Ap))); sub=(#setminus(A,Aps)==0);
  my(x=X1*X2, pred=bb[2]*x/(sqrt(abs(F.disc))*sqrt(log(x))));
  printf("F: %Ps alpha=%Ps  dK=%d Cl_K=%Ps hF=%d r=%d w=%d  beta_K=%.5f c_K=%.5f\n", polF, al, K.disc, bK.cyc, bF.no, r, bK.tu[1], bb[2], bb[2]*(2/Pi)^2*sqrt(abs(K.disc)/abs(F.disc)));
  printf("  box X=(%d,%d) x=%.3e: #z in O_K = %d (vol/covol = %.0f);  lattice pts delta>>0 in box = %d (x/sqrt dF = %.0f)\n", X1,X2,x,n,Pi^2*x*4/sqrt(abs(K.disc)),nbox,x/sqrt(abs(F.disc)));
  printf("  #S-box = %d   #A' (norms from K^*) = %d   A'/S = %.4f (2^(1-r) = %.4f; exact when r<=1)\n", nS, nAp, nAp/nS, 2.^(1-r));
  printf("  #A (norms from O_K, brute force) = %d   A subset of A': %d   A/A' = %.4f\n", nA, sub, nA/nAp);
  printf("  prediction beta x/(sqrt(dF) sqrt(log x)) = %.0f ;  A'/pred = %.4f,  A/pred = %.4f\n", pred, nAp/pred, nA/pred);
}
