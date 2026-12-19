read("cK_indep_funcs.gp");
print(polsubcyclo(16,4,y), "  signatures: ", apply(p->polsturm(p), polsubcyclo(16,4,y)));
row("Q(zeta16) [F=y^4-4y^2+2]",y^4-4*y^2+2,1);
row("Q(zeta11)",polsubcyclo(11,5,y),11);
quit
