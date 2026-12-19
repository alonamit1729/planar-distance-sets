\\ Referee test of Theorem 3.2 (norms by type), independent of code/N/phase13/eq_check.gp
\\ run: gp -q eqtest.gp < /dev/null
default(parisize, 2000000000);
\\ --- constants ---
resid(bnf)= my(nf=bnf.nf); 2^nf.r1*(2*Pi)^nf.r2*bnf.no*bnf.reg/(bnf.tu[1]*sqrt(abs(nf.disc)));
setup(pol, Dpol, P)=
{ my(bF=bnfinit(pol,1), nf=bF.nf, rnf=rnfinit(nf, 'x^2-Dpol), bK=bnfinit(rnf.polabs,1),
     E=1., r=0, rho=resid(bF), L=resid(bK)/rho, beta);
  forprime(p=2,P, my(dec=idealprimedec(nf,p)); for(i=1,#dec, my(pr=dec[i], up=rnfidealprimedec(rnf,pr), q=idealnorm(nf,pr));
     if(#up==2, , if(up[1].e>pr.e, r++; E*=1/(1-1./q), E*=1/(1-1./q^2)))));
  beta=2^(1-r)*sqrt(L*E/(Pi*rho));
  [nf, rnf, bF.no, bK.no, r, beta, sqrt(abs(nf.disc))/2^nf.r2];
}
\\ --- count: cell = vector over places (real: [lo,hi]; complex: [r1,r2,a1,a2]), X = scale per place
\\ returns list of norms nu (column vectors) with t=rho(nu)/X in cell
incell(v, X, cell, r1)=
{ for(j=1,#v, my(t=v[j]/X[j]);
    if(j<=r1, t=real(t); if(t<=cell[j][1] || t>cell[j][2], return(0)),
      my(a=abs(t), th=arg(t)); if(a<=cell[j][1]||a>cell[j][2], return(0));
      my(w=th-cell[j][3]); w-=2*Pi*floor(w/(2*Pi)); if(w==0 || w>cell[j][4]-cell[j][3], return(0))));
  1;
}
wt(v,r1)= my(n=prod(j=1,#v, if(j<=r1, abs(real(v[j])), norm(v[j])))); if(n<3, 1., 1/sqrt(log(n)));
lebcell(cell,r1)= prod(j=1,#cell, if(j<=r1, cell[j][2]-cell[j][1], (cell[j][2]^2-cell[j][1]^2)*(cell[j][4]-cell[j][3])/2));
enumcell(nf, Dpol, X, cell)=
{ my(M=nf[5][1], g=poldegree(nf.pol), r1=nf.r1, np=#X, B=vector(np,j, X[j]*if(j<=r1, max(abs(cell[j][1]),abs(cell[j][2])), cell[j][2])),
     Mf, Mi, bd, out=List(), tot=0, wsum=0., D=Mod(Dpol,nf.pol), Mr=precision(M,19));
  \\ real 2g x g matrix for bounds
  Mf=matrix(g,g,i,j, if(i<=r1, real(Mr[i,j]), my(k=r1+(i-r1+1)\2); if((i-r1)%2==1, real(Mr[k,j]), imag(Mr[k,j]))));
  Mi=Mf^(-1);
  bd=vector(g,i, floor(sum(j=1,g, abs(Mi[i,j])*B[if(j<=r1,j,r1+(j-r1+1)\2)])));
  if(g==2,
    for(a=-bd[1],bd[1], for(b=-bd[2],bd[2], my(c=[a,b]~, v=Mr*c); if(incell(v,X,cell,r1), tot++; wsum+=wt(v,r1); if(nfhilbert(nf,nfbasistoalg(nf,c),D)==1, listput(out,c))))),
    for(a=-bd[1],bd[1], for(b=-bd[2],bd[2], for(cc=-bd[3],bd[3], my(c=[a,b,cc]~, v=Mr*c); if(incell(v,X,cell,r1), tot++; wsum+=wt(v,r1); if(nfhilbert(nf,nfbasistoalg(nf,c),D)==1, listput(out,c)))))));
  [tot, Vec(out), wsum];
}
\\ tally by valuation at pr and by class of units mod pr^k (valuation 0 only)
tally(nf, L, pr, k)=
{ my(bid=idealstar(nf, idealpow(nf,pr,k), 2), val=vector(4), cls=Map(), n=#L);
  for(i=1,n, my(a=nfeltval(nf,L[i],pr)); val[min(a,3)+1]++;
     if(a==0, my(key=ideallog(nf,L[i],bid), z); if(mapisdefined(cls,key,&z), mapput(cls,key,z+1), mapput(cls,key,1))));
  [val/n*1., bid.no, cls];
}
report(name, pol, Dpol, lam, shapes, cells, prs)=
{ my(S=setup(pol,Dpol,3000), nf=S[1], rnf=S[2], beta=S[6], cov=S[7]);
  print("== ",name,": F=",pol,", D=",Dpol,"  h_F=",S[3]," h_K=",S[4]," r=",S[5]," beta=",beta," covol(O_F)=",cov);
  for(ic=1,#cells, my(X=lam*shapes[ic], x=prod(j=1,#X, X[j]^if(j<=nf.r1,1,2)), cell=cells[ic], R=enumcell(nf,Dpol,X,cell), L=R[2],
      pred=lebcell(cell,nf.r1)*beta/cov*x/sqrt(log(x)));
    print(" cell ",ic,": X=",precision(X*1.,9)," x=",precision(x*1.,9)," Leb=",precision(lebcell(cell,nf.r1)*1.,9), "  lattice pts=",R[1]," (pred ",round(lebcell(cell,nf.r1)*x/cov),")  norms=",#L,"  pred=",round(pred),"  ratio=",precision(#L/pred*1.,5),"  local-density ratio=",precision(#L/(beta*R[3])*1.,5));
    for(ip=1,#prs, my(dec=idealprimedec(nf,prs[ip][1]), pr=dec[prs[ip][2]], k=prs[ip][3], up=rnfidealprimedec(rnf,pr),
        typ=if(#up==2,"split",if(up[1].e>pr.e,"ram","inert")), q=idealnorm(nf,pr), T=tally(nf,L,pr,k),
        dpred=vector(4,a, if(typ=="inert", if((a-1)%2==0, q^(1.-a)*(1-1./q^2),0), q^(1.-a)*(1-1./q))));
      dpred[4]=1-dpred[1]-dpred[2]-dpred[3];
      my(cnt=Mat(T[3])[,2], nc=#cnt, n0=vecsum(cnt));
      print("   p|",prs[ip][1]," N=",q," ",typ,": val props obs ",precision(T[1],4)," pred ",precision(dpred,4));
      print("     unit classes mod p^",k,": group order ",T[2],", classes seen ",nc," (pred ",if(typ=="ram",T[2]/2,T[2]),"), share min/max*classes = ",precision(vecmin(cnt)*nc/n0*1.,4)," / ",precision(vecmax(cnt)*nc/n0*1.,4)));
  );
}
\\ B: F=Q(sqrt2), K=F(sqrt(1+sqrt2)): (e,l,s)=(1,1,0); roots ordered -sqrt2 (Euclidean), +sqrt2 (Lorentzian)
{report("B l=1", y^2-2, 1+y, 1500, [[2,1/2], [1/3,3]],
  [ [[0,1],[0,1]], [[0.2,1],[-1,-0.3]] ],
  [[2,1,5],[7,1,1],[7,2,1],[3,1,1],[17,1,1]]);}
