\\ R phase 12: Lemma Theta and Proposition R in K1 = Q(u), u^4-u^3-u^2-u+1 (h_K=1, k=1).
default(parisize, 400000000); default(realprecision, 38);
K = bnfinit(x^4-x^3-x^2-x+1, 1);
F = bnfinit(y^2-y-3, 1);
auts = nfgaloisconj(K); tau = if(auts[1] == x, auts[2], auts[1]);
print("automorphisms: ", auts, "  tau = ", tau, " h_K=", K.no, " sign=", K.sign);
emb(z) = nfeltembed(K, z);           \\ [real1, real2, complex]
T(z) = nfgaloisapply(K, tau, z);
\\ check tau swaps the two real embeddings and is complex conjugation at the complex one
{ my(e1 = emb(x), e2 = emb(tau)); print("x -> ", e1, "\ntau x -> ", e2); }
rel(z) = nfeltmul(K, z, T(z));       \\ N_{K/F}(z) as element of K
pos(s) = log(abs(emb(s)[1]));
\\ U^1 and Lambda
{ my(fu = K.fu, v = vector(#fu, i, emb(rel(fu[i]))));
  print("N(fu) embeddings: ", v);
  \\ find kernel generator: u = x has u*tau(u) = 1 ?
  print("N(x) = ", rel(x)); }
\\ is U^1 = <-1, x>?  index of <x> : check x is not a proper power times root of unity in U^1: use bnfisunit exponents
print("x in terms of fu: ", bnfisunit(K, x), "   N(fu1), N(fu2) as F-units: ", vector(2, i, lift(rel(K.fu[i]))));
lam = pos(x); LAM = abs(lam);
print("Lambda generator candidate |pos(x)| = ", LAM);
\\ Theta(P) for split primes
Theta(P) = { my(g = bnfisprincipal(K, P)[2], s); s = nfeltdiv(K, g, T(g)); frac(pos(s)/LAM) };
\\ --- Lemma Theta: Weyl sums over degree-1 primes of K above primes of F split in K
{
my(H = 6, W = vector(H), cnt = 0, hist = vector(10), th, dec, B = 60000);
forprime(p = 2, B,
  dec = idealprimedec(K, p);
  for(i = 1, #dec, my(P = dec[i]);
    \\ P above split prime of F  <=>  tau(P) != P and P unramified
    my(TP = idealhnf(K, T(P.gen[2]), p)); TP = idealadd(K, p, T(P.gen[2]));
    if(idealhnf(K, P) == TP, next);
    if(P.f > 1 && p^P.f > B, next);
    th = Theta(P); cnt++; hist[1 + floor(10*th)]++;
    for(h = 1, H, W[h] += exp(2*Pi*I*h*th))));
print("Lemma Theta: primes P of K over split primes of F, N P <= ", B, ": ", cnt);
print("  histogram of Theta/|Lambda| in 10 bins: ", hist, "  (uniform: ", cnt/10., ")");
print("  Weyl sums |W_h|/count, h=1..6: ", vector(H, h, abs(W[h])/cnt), "   1/sqrt(count) = ", 1/sqrt(cnt));
}
\\ --- Proposition R mechanism: the fibre of nu = N(d0) modulo U^1
fibre(d0) = {
  my(nu = rel(d0), B0 = idealhnf(K, d0), fa = idealfactor(K, B0), sp = List(), res = List(), p0);
  my(p0 = d -> frac((log(abs(emb(d)[1])) - log(abs(emb(rel(d))[1]))/2)/LAM));
  \\ split primes dividing B0 or tau B0
  my(pr = Map(), keys = List());
  for(i = 1, #fa~, my(P = fa[i,1], hT = idealadd(K, P.p, T(P.gen[2])), TP = 0, dd = idealprimedec(K, P.p));
    if(idealhnf(K, P) == hT, next);
    for(j = 1, #dd, if(idealhnf(K, dd[j]) == hT, TP = dd[j]));
    listput(sp, [P, TP, fa[i,2], idealval(K, B0, TP)]));
  \\ merge pairs (P,TP) and (TP,P)
  my(pairs = List(), seen = List());
  for(i = 1, #sp, my(hP = idealhnf(K, sp[i][1]), hT = idealhnf(K, sp[i][2]), dup = 0);
    for(j = 1, #seen, if(seen[j] == hP || seen[j] == hT, dup = 1));
    if(!dup, listput(seen, hP); listput(pairs, sp[i])));
  \\ enumerate: for each pair with exponents (a,b), k=a+b, new exponent of P: i in 0..k
  my(np = #pairs, ks = vector(np, i, pairs[i][3] + pairs[i][4]), tot = prod(i = 1, np, ks[i] + 1), positions = List(), ok = 1);
  my(ths = vector(np, i, Theta(pairs[i][1])), pd0 = p0(d0));
  forvec(e = vector(np, i, [0, ks[i]]),
    my(B = B0, pred = pd0);
    for(i = 1, np, my(sh = e[i] - pairs[i][3]);    \\ multiply by (P/TP)^sh
      B = idealmul(K, B, idealpow(K, idealdiv(K, pairs[i][1], pairs[i][2]), sh)); pred += sh*ths[i]);
    my(d = bnfisprincipal(K, B)[2], q = nfeltdiv(K, rel(d), nu), eps);
    \\ q is a unit of F, positive at the Euclidean place; find unit eps of K with N(eps) = 1/q
    my(sol = 0, b = round(-log(abs(emb(q)[1]))/log(abs(emb(rel(K.fu[2]))[1]))));
    eps = nfeltpow(K, K.fu[2], b);
    if(nfbasistoalg(K, nfeltmul(K, rel(eps), q)) == 1, sol = eps);
    if(sol == 0, ok = 0; print("   no unit: q=", emb(q)); next);
    d = nfeltmul(K, d, sol);
    if(nfbasistoalg(K, rel(d)) != nfbasistoalg(K, nu) || denominator(content(nfalgtobasis(K, d))) != 1, ok = 0);
    my(pp = p0(d), df = frac(pp - pred + 0.5) - 0.5);
    if(abs(df) > 1e-20, ok = 0; print("   MISMATCH ", e, " ", pp, " ", frac(pred)));
    listput(positions, pp));
  my(v = vecsort(Vec(positions)), gap = 1 - v[#v] + v[1]);
  for(i = 2, #v, gap = max(gap, v[i] - v[i-1]));
  print("  nu=N(d0), N_{K/Q}(d0)=", abs(nfeltnorm(K, d0)), ": split primes of F dividing m (with mult): ", ks, ", fibre size mod U^1 = ", #v, ", all in O_K with norm nu and position = p(d0)+sum sh*Theta(P): ", ok, ", distinct positions: ", #Set(round(v*10^12)), ", largest gap on R/Lambda: ", precision(gap, 9));
  gap
};
print("Proposition R mechanism (positions in units of |Lambda|):");
setrand(12345);
{ for(trial = 1, 14, my(d0 = 0);
    while(d0 == 0 || abs(nfeltnorm(K, d0)) < 10, d0 = sum(i = 0, 3, random([-30*trial, 30*trial])*x^i));
    fibre(d0)); }
\\ products of many split primes
{ my(L = List(), d0 = 1);
  forprime(p = 2, 400, my(dec = idealprimedec(K, p)); for(i = 1, #dec, my(P = dec[i], TP = idealadd(K, p, T(P.gen[2])));
     if(idealhnf(K, P) != TP && P.f == 1, listput(L, P); break)));
  for(n = 2, 12, d0 = 1; for(i = 1, n, d0 = nfeltmul(K, d0, bnfisprincipal(K, L[i])[2])); fibre(d0)); }
