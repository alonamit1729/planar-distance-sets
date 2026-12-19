\\ Investigator C, phase 2: table of formula constants. Run: gp -q -s 400000000 cK_formula.gp > cK_formula.log
read("cK_core.gp");
{
show("Q(sqrt-3)", x^2+x+1); show("Q(i)", x^2+1); show("Q(sqrt-7)", x^2+x+2); show("Q(sqrt-2)", x^2+2);
show("Q(sqrt-11)", x^2+x+3); show("Q(sqrt-15) r=2", x^2+x+4); show("Q(sqrt-5) r=2", x^2+5); show("Q(sqrt-23) h=3", x^2+x+6);
show("Q(zeta12)", polcyclo(12)); show("Q(zeta8)", polcyclo(8)); show("Q(zeta5)", polcyclo(5));
show("Q(sqrt-3,sqrt5)", x^4-x^3+2*x^2+x+1); show("Q(i,sqrt5)", x^4+3*x^2+1); show("Q(sqrt-3,sqrt2)", x^4-2*x^2+4);
show("Q(sqrt-3,sqrt-7)", x^4-x^3-x^2-2*x+4); show("Q(i,sqrt-7)", polcompositum(x^2+1, x^2+x+2)[1]);
show("Q(sqrt-3,sqrt13)", x^4-x^3+7*x^2-18*x+12);
show("nonCM x^4-2", x^4-2); show("nonCM x^4+2x^2-1", x^4+2*x^2-1); show("nonCM x^4+x^2-1", x^4+x^2-1);
show("Q(zeta7)", polcyclo(7)); show("Q(zeta9)", polcyclo(9));
show("Q(zeta15)", polcyclo(15)); show("Q(zeta16)", polcyclo(16)); show("Q(zeta20)", polcyclo(20)); show("Q(zeta24)", polcyclo(24));
}
quit
