# Referee P: audit of Price 2612.03581v1, §§23-25 (sec:discriminant, sec:characters, sec:first-box), lines 6731-7472

Status: IN PROGRESS (written progressively, 19 Dec 2026). Line numbers = /tmp/price/src/89-proof.tex.
Tags: VERIFIED / PLAUSIBLE / GAP / ERROR.

## 1. §23 "Two number field estimates" (`sec:discriminant`, l. 6731-6920)

Notation: K number field of degree d, D_K = |disc K|, H = log D_K; tau an involution of K with fixed field F
(degree m = d/2); "rotation" = u in K with u tau(u) = 1; N = absolute norm.

### 1.1 Lemma `thm:discriminant` (l. 6738-6767): reciprocal sum of prime ideals -- VERIFIED

Statement: if B >= A >= 1 and A >= c(d + log D_K) then  sum_{A < log N p <= B} 1/Np <= log(B/A) + O_c(1)
(sum over all prime ideals of K; the O_c(1) does not depend on d or D_K).

Re-derivation. For real 1 < s <= 2 the Hadamard/explicit formula gives
 -zeta_K'/zeta_K(s) = 1/(s-1) + 1/s - sum_rho Re 1/(s-rho) + (1/2) log D_K + (Gamma-terms = O(d)),
and Re 1/(s-rho) > 0 for every nontrivial zero. So  -zeta_K'/zeta_K(s) <= 1/(s-1) + (1/2)log D_K + O(d).
**Only this one-sided bound is used: no zero-free region, no prime ideal theorem, no Siegel-zero issue.** It is
the standard Stark / Lagarias-Odlyzko lemma and is uniform in K. (i) s = 1+1/V and positivity give
sum_{log Np <= V} log Np / Np <= e(V + O(V/c)) for V >= A. (ii) Integrating over [1+1/B, 1+1/A]:
sum_p (1/Np)(e^{-y/B} - e^{-y/A}) <= log zeta_K(1+1/B) - log zeta_K(1+1/A) <= log(B/A) + O_c(1), y = log Np.
(iii) For A < y <= B: 1 - (e^{-y/B} - e^{-y/A}) <= y/B + e^{-y/A}; the first error sums to O_c(1) by (i) with V = B,
the second by (i) on dyadic blocks [2^j A, 2^{j+1} A] against e^{-2^j}. Checked line by line.

Use: for pairs {p, tau p} of distinct degree-one primes above a rational prime p, each pair contributes 2/p to
the sum over all prime ideals, hence sum over pairs of 1/p <= (1/2) log(B/A) + O_c(1). "Leading coefficient one
independent of the degree" is correct: it is the residue of the simple pole of zeta_K. The price is the lower
cut-off A >= c(d + log D_K) (this is why §25 must split into large/small discriminant). An *upper* bound for the
reciprocal sum is exactly what a *lower* bound omega >> sqrt(X/L) for the product of (1 - 1/p) needs.

Citation: [kadiri] §2.1.2 (see §5 below for existence check). The formula used is textbook in any case.

Sanity: K = Q(i): split pairs = primes p = 1 mod 4, sum_{X < log p <= Y} 1/p = (1/2) log(Y/X) + o(1): equality case.
K = Q(zeta_12): rational primes p = 1 mod 12 carry 2 exchanged pairs each, density 1/4, so pair-sum = (1/2) log;
p = 5 mod 12 (decomposition group not containing tau ... degree-2 primes) contribute nothing of degree one. OK.

### 1.2 Lemma `thm:discriminant-2` (l. 6777-6856): rotations with prescribed orders -- VERIFIED

Statement: prescribe v_p(u) for all primes above a set S of rational primes, and intervals of length b >= 1 for
log|sigma u| at every embedding sigma. Q(u) = norm of the denominator of u off S. For x >= 10 d (H + d^2 + 1), the
number of rotations with x <= log Q(u) <= x + b is <= exp( x - (H - log D_F)/2 + O(d b + d log(2+H+d) + l) ),
l = number of primes of F ramified in K.

Checked: u = z/tau z with z = 1+u; factorisation (z) = b (a O_K) c with N_K c = Q(u), b in <= 2^l classes;
Minkowski in a^{-1} (F-lattice) to make a integral with N_F a <= 4^m sqrt(D_F) and
B_rho <= 4 (D_F N b Q)^{1/d} (I re-did the exponents: (sqrt(D_F) (N b Q)^{1/2})^{1/m} = (D_F N b Q)^{1/d});
number of integral a <= exp((1/2) log D_F + O(d log(2+H+d))) via Rankin with zeta_F(s) <= zeta(s)^m;
binning of log B_rho (sum >= 0, each <= log 4 + (log D_F + b)/d): exp(O(d log(2+H+d+b))) bins;
in a bin all z lie in a box with V = prod radii / N(A) in [e^x, e^{x+O(db)}]; lattice count
<= V e^{-H/2 + O(d log 2d)} by separation V^{-1/d} (degenerate span) or by Voronoi cells (full span); the
degenerate case needs x/d >= H/2 + O(d log d): given. Heuristic check: the bound is
(number of F-ideal classes ~ sqrt(D_F)) x (lattice points e^x / sqrt(D_K)); for Q(i) it reads O(e^x): correct order.
Note K need not be CM (sigma tau != conj sigma in general) and the proof does not assume it.

### 1.3 §23.3 preamble and Lemma `thm:discriminant-3` (l. 6858-6920) -- VERIFIED

Regime: R -> infinity, d = R^{o(1)}, R^{0.8} <= H <= exp(R^{0.01}). l = o(H): correct (<= m sqrt(H) primes above
p <= sqrt H; the others have norm > sqrt H and divide the relative discriminant, so <= 2H/log H). log D_F <= H/2.
So `eq:discriminant-2` saves H/4 - o(H) >= H/5 when d b = o(H).

Statement: for a set of rotations with prescribed orders on S and unit archimedean log-intervals, whose
denominators off S are squarefree products of <= b_0 <= R^{0.005} degree-one primes over distinct rational primes,
with R <= log Q(u) <= R^C:  sum_u 1/Q(u) <= exp(-R^{0.5}).

Checked: (1) per denominator ideal at most e^{O(d^2)} rotations (units with all log-conjugates in a bounded
window); (2) mass through a fixed rational prime p is <= p^{-1} exp(R^{0.01}); (3) if a bin [x,x+1) had mass
> exp(-2 R^{0.5}): k = ceil(30 d (H+d^2+1)/x) factors, selected with no repeated large prime (log p > R^{0.65});
>= exp(k(x - 3R^{0.5})) ordered tuples; the product determines the union of the large denominators (no
cancellation because the numerator of each factor lives over the same rational primes as its denominator and
the large rational primes are distinct across factors), so each product has <= exp(k R^{0.66}) preimages:
>= exp(kx - k R^{0.68}) distinct products; (4) they satisfy the prescriptions of Lemma 1.2 with
x' = kx - kR^{0.67} >= 10 d(H+d^2+1), b' = k(1+R^{0.67}), and d b' = o(H) (I checked both k = 1 and k >= 2,
using x >= R-1, H >= R^{0.8}, d = R^{o(1)}), so their number is <= exp(kx - H/5); and k R^{0.68} = o(H):
contradiction. Sum over <= R^C bins. All exponents re-computed; margins are comfortable (0.68 vs 0.8).

The "multiplying rotations" trick is sound: it is a way to reach the range x >= 10 d H where the lattice count
is valid, from a range (x >= R, possibly << H) where it is not.

Uses of §23 later: `thm:discriminant` in §25.4 (l. ~7300-7350, omega), §27-33 (terminal count, Part IV);
`thm:discriminant-3` in §25.3 (large discriminant).

## 2. §24 "Congruence sums up to nearly the size of the set" (`sec:characters`, l. 6922-7106)

Setting = output of `thm:heights` (`eq:heights-1`): P in O_K integral, kappa = log-doubling, proper progression
B = {sum x_i beta_i, |x_i| <= M_i} in 2U (U = P-P), P in A+2B, H_* >= L bounds log|sigma z| on P.
Parameters lambda -> infinity, s >= 0, integer b >= 1, Y = |B| e^{-20 r lambda} > e^lambda, and
kappa + s + log(2Lr) + (b+1) log(2 d H_*) = o(lambda).
Moduli: products b of <= b degree-one unramified primes over distinct rational primes p >= e^lambda at which
beta_1 is a unit; q_b = N b, r_b = |P mod b|, c_b(V,W) = collision probability mod b.

Lemma `thm:characters`: (24.1) sum_{q_b <= Y} |c_b(V,W) - 1/q_b| <= e^{-lambda/3} for V, W in P of mass >= e^{-s};
(24.2) a good/bad classification with sum_{bad, r_b <= Y} c_b(P) <= e^{-lambda/3}, and for good b:
q_b <= e^{5 kappa} r_b, |U cap b| <= n e^{8 kappa}/q_b; same for a family of single prime powers p^{j(p)}.

Verdict: **VERIFIED** (every step re-derived):
- l. 6971-6977: |B_j| >= |B| (3M^j)^{-r}; M_1 >= M^3; beta_1 generates O_K/b additively (cyclic quotient). OK.
- l. 6979-6988: class size <= n e^kappa / r_b; |2U mod b| <= e^{5 kappa} r_b (Pluennecke |2U+P| <= e^{5kappa} n);
  good := B_2 surjects. Good bounds follow. OK.
- l. 6990-7012 (bad moduli): shortest-path/disjoint-translates argument gives M |B_3 mod b| / 3 <= e^{5kappa} r_b;
  1/|B_3 mod b| <= c_b(B_3); diagonal negligible because |B_3| >= Y e^{10 r lambda}; divisor bound
  (a nonzero difference has O(d H_*) prime ideal factors) converts the sum over bad b into e^{-2 lambda + o(lambda)}.
  c_b(V,W) <= e^{kappa+s}/r_b. OK.
- l. 7014-7052 (clusters): near-equidistribution (24.4) of B, B_1 mod good b; at most one "close" psi per b;
  sum_{close} 1/q_b <= e^{-lambda+o(lambda)} -- checked including the count of q_a-th roots of unity within
  e^{-3 lambda/2} of 1 (needs q_a >= e^lambda: given).
- l. 7054-7105 (character matrix): Gram entries |F_B|^4 >= 0, Schur test, large-sieve/duality step with
  |P - 8U| <= e^{17 kappa} n, and the final expansion by exact support. OK.

This is an "additive large sieve" for a set of small doubling; I see no hidden use of D(P). It does not use the
field degree beyond d^b = e^{o(lambda)} and (b+1) log(2 d H_*) = o(lambda). **D(P) does not enter §24.**
Used later: §25.1 (l. 7150-7180, parameters lambda = L^{0.9}..., see below), §25.2, §25.5.

## 3. §25 "The first box" (`sec:first-box`, l. 7108-7469) = proof of Assertion B

Parameters (l. 7112-7117): delta < 0.01, a = delta/100, R = L^a, eta = a/10^5, X = L^{1-eta}, rho < eta/10^4
(so L^rho <= R^{10^-9}); H_* = exp(2 L^rho); d <= 200 W^2 = R^{o(1)}; log M_1 >= L^{1-2 rho}.
Input: `thm:heights` (P integral in O_K, progression data `eq:heights-1`), §21.5 (wide ratios generate K).
Output: hypotheses of Prop. `thm:rotation-model` in two cases.

### 3.0 Opening (l. 7110-7132) -- VERIFIED (given `thm:heights`)
`eq:rotation-model-1` holds: kappa <= L^rho <= R^{0.005}, r + |log(|B|/n)| + log 2|A| <= L^rho <= R^{0.01}. OK.
"The distance hypothesis persists" (l. 7120): D(P') <= D(P), n' = (1-o(1)) n: true if D(P) <= c_1 n/sqrt L with any
fixed c_1 < 1 (or o). **This is the only use of the "o" in §25.**

### 3.1 §25.1 preliminary restrictions (l. 7134-7212) -- VERIFIED
- log D_K <= H_*^2 (monomial basis determinant): OK, with large room. |S_0| <= H_*^3: OK (d! << H_*).
- p not in S_0: the d embeddings reduce to d distinct maps O_K -> F_p-bar, separated by wide ratios: OK.
- Transfer from boxes to segments with factor exp(O(L^rho)): OK.
- Item 1 (S_0): cost O(d H_*^3 e^{-R^{0.025}}) and 2 (O(d log L))^{b_1}/b_1!, b_1 = R^{0.015}: re-derived (CRT
  independence, widths >= e^{R^{0.05}} >> product of b_1 primes <= e^{R^{0.04}}). List of order vectors on S_0
  of log-size o(R^{0.09}): OK.
- Item 2 (p <= e^R off S_0, at most R^{0.01} hit primes): OK; list sizes R^{1.03}, R^{0.13}, o(R^{0.09}): OK.
- Item 3 (no hits at degree >= 2 ideals, no two ideals over one p, for log p > R^{0.1}, p not in S_0): the
  argument via sigma(v/beta_1) - sigma'(v/beta_1) (independent of x_1, non-constant in a wide variable) is
  correct; cost e^{-R^{0.1}+o(.)} overall and <= e^{-R^{0.4}/2} for log p > R. OK.
- Archimedean bins and bounded-unit count exp(o(R^{0.01})): OK.

### 3.2 §25.2 (l. 7214-7264) -- VERIFIED
`thm:characters` with b_* = ceil(d W^5), lambda = R^{0.07}, s = 0: hypotheses hold; n e^{-R^{0.09}} < Y < n. OK.
Discards (bad products/squares with r_b <= Y, good squares with q <= Y): cost o(n^2 L^{-100}). OK.
(25.3) `eq:first-box-3`: if u has negative order along a tested product b with q_b > Y, the whole domain of the
direct motion lies in one class mod b, r_b > Y e^{-6 kappa}, so k_g <= e^{2 R^{0.09}}: re-derived. Comparisons
with such k_g: O(n^3 R^{0.09}) by Guth-Katz second moment (`eq:incidences-1`, l. 498). OK.
"Final step" (heights > R^2 in a list of <= exp(R^{1.1}) rotations cost o(omega n^3 R^{-100})): follows from
`eq:rotation-model-4` (not audited here) with min(log M_1, h(u)) >= R^2. OK given that estimate.

### 3.3 §25.3 large discriminant, log D_K >= R^{0.8} (l. 7266-7298) -- VERIFIED
omega = 1, all pairs pass: `eq:rotation-model-2` trivial, omega sqrt L >= R^{0.4} trivial. Segments with > b_*
eligible hits (p <= Y) omitted by Markov at cost O(W^{-4}) n^2. Colours = lengths (<= D(P)).
Denominator of u off S = S_0 cup {log p <= R^{0.1}} is a squarefree product of <= b_* eligible ideals over
distinct primes, good, norm Q(u) <= Y: every sub-claim checked (p > Y, squares with p^2 > Y / <= Y, bad/good).
log Q >= R: Lemma `thm:discriminant-3` per group (exp(O(R^{0.13})) groups; b_0 = b_* <= R^{0.005};
H <= H_*^2 <= exp(R^{0.01}); log Q <= L = R^{1/a}) and |U cap b| <= n e^{8 kappa}/Q(u): cost o(n^3 R^{-100}). OK.
log Q < R: <= exp(R^{1.1}) rotations, heights by the final step of §25.2. OK.
Remark: here only >> n (or, with the quantitative §22.6, (1 - O(W^{-4}))n) points are obtained from the
*stated* proposition, since W^{-4} is not O(R^{-0.04}); irrelevant for Assertion B.

### 3.4 §25.4 small discriminant, log D_K < R^{0.8}: passing rule (l. 7300-7352) -- VERIFIED
Tests: all tau-exchanged pairs of distinct degree-one primes over p not in S_0, R < log p <= X; one member
chosen per pair; pass = displacement divisible by no chosen ideal. mu = 2 sum m_p/p, omega = prod (1-1/p)^{m_p}.
- `thm:discriminant` applies with A = R >= d + log D_K (this is exactly why the case split is at R^{0.8}):
  mu <= log(X/R) + O(1). omega = (1+o(1)) e^{-mu/2} >> sqrt(R/X).
  **omega sqrt L >> sqrt(R L / X) = sqrt(R L^eta) >= R^{1/2} >= R^{0.4}: VERIFIED** (huge slack L^{eta/2}).
  1/omega << sqrt(L) = R^{1/(2a)}: a fixed power of R (depending on delta).
- Passing proportion omega + O_C(L^{-C}) on products of sets of mass >= e^{-R^{0.32}}, and (25.5)
  E z^{J_0} = e^{-(1-z) mu} + O_C(L^{-C}): Bonferroni to degree ~W^3; distinct-prime monomials by
  `eq:characters-1` with lambda' = R^{0.5}, s = R^{0.32}, b = W^3 + 3 (Y' > e^{bX} since bX = o(L): OK);
  repeated-prime monomials by §25.1 item 3; diagonal by n^{-1}(1 + d e^X)^{b+1}. All re-derived.
- `eq:rotation-model-2`: line 1 with C_0 = 1+o(1) (and the lower bound c_0 = 1 - o(1)); lines 2-3 trivially
  with R^{C_0} >= 1/omega. OK.

### 3.5 §25.5 very large primes (l. 7354-7437) -- VERIFIED
- p > Y: "incompatible" comparisons (orders differ over some p > Y off S_0) have k_g <= e^{2R^{0.09}}, so there
  are O(n^3 R^{0.09}); reference argument: sum_l min(m_l, I_l/m_l) <= sqrt(D sum I_l), so marked segments
  <= O(sqrt(D(P) n^3 R^{0.09})) = O(n^2 L^{-0.249}) (uses D(P) <= n/sqrt L; what is really needed below is
  only marked area <= L^{-0.154 - c}, i.e. D <= n L^{-0.31}).
- Random choice of sides: P(pass) <= 2^{-J_0}; Hoelder with (25.5) at z = 2^{-1-eps_1}; the exponent comparison
  (1 - log 2)/2 = 0.1534 < 0.249 is right, so expected marked passing area = o(omega). The marking is done
  before the sides are chosen: OK.
- e^X < p <= Y: `eq:first-box-6`  sum_p E[1_pass J_p] <= omega (eta W + o(W)). Checked: the range t_p < L^{0.1}
  (O(d L^{-0.9}) = o(omega), since omega >= L^{-1/2}); the truncated tests log q <= V_p = min(X, t_p/W^5);
  U_p >= 1_pass pointwise except where a rational prime is hit twice, with negative part <= (1+d)^{3b}
  (the monotonicity e_j >= e_{j-1} for j <= b when > 3b primes are hit is correct); all monomials have norm
  <= Y and <= b+1 <= b_* factors, each ideal list once, so `eq:first-box-2` applies; model value
  p^{-1}(Omega(V_p) + O(L^{-10})); `thm:discriminant` twice (A = X for the count of degree-one ideals over
  p in (e^X, Y]: log(log Y / X) + O(1) = eta W + O(1); A = V_p > R for Omega(V_p) << omega sqrt(X W^5/t_p));
  dyadic sum O(d omega X W^5 / L) = o(omega). OK.

### 3.6 §25.6 colours (l. 7439-7469) -- VERIFIED
Retained: nonzero, unmarked, passing, satisfying §25.1-2, with <= 10 eta W hits in (25.6). Count
>= (0.9 - o(1)) omega n^2 (Markov on (25.6)). One hit ideal per p; pair {p, tau p} and order read off the
ideal of v tau(v) = squared length; two allocations each: <= D(P) 2^{10 eta W} = D(P) R^{6.9e-5} <= D(P) R^{0.04}
colours. (Room: "10" may be replaced by any K <= 0.04 * 10^5 / log 2 = 5770 with the same eta.)
Within a colour all ratios have zero order off S_0 above log p > R (tested pairs: avoided side; tau-fixed
degree-one primes: length; degree >= 2 and double hits: excluded; (e^X, Y]: colour; > Y: unmarked). <= exp(R^{1.1})
ratios, heights by §25.2. Conclusion via Prop. `thm:rotation-model`: >> n points, parameter R^{20} = L^{delta/5}.
Degree: the minimal field is a subfield of the original one, so <= 100 W^2 (original W). OK.

## 4. Where D(P) (or eps = D sqrt(L)/n) enters §§23-25

§23 and §24: nowhere. §25:
| line | use | sensitivity |
|---|---|---|
| 7111, 7120 | hypothesis D = o(n/sqrt L); "the distance hypothesis persists" on (1-o(1))n points | any fixed c_1 < 1 suffices |
| 7121 | K nonreal (collinear sets have >= n-1 distances) | trivial |
| 6278, 6293, 6665 (Prop. hypotheses, used via §25) | D <= n/sqrt L with omega sqrt L >= R^{0.4}: M/(omega n^2) << sqrt(D R^{0.25}/(omega n)) <= R^{-0.075} | small-disc case has slack L^{eta/2}; large-disc case (omega = 1) slack sqrt(L); any constant factor is harmless |
| 7364 | marked segments O(sqrt(D n^3 R^{0.09})) = O(n^2 L^{-0.249}) | needs only D <= n L^{-0.31} |
| 7451 | number of colours D * 2^{10 eta W} <= D R^{0.04} | none |
All o(.) terms in §§23-25 are explicit in L and R, uniform in P. No hidden use of eps -> 0.

**Claim (a)** (the "o" in Assertion B is used only for persistence on (1-o(1))n-subsets): **CONFIRMED for
§§23-25** (l. 7120). I did not audit `thm:heights` (l. 6001-6259), whose statement also carries the "o".

**Claim (b)** (first box on (0.9 - o(1)) n points): **CONFIRMED as arithmetic, conditional on §22.6 being
correct** (other referee). Re-derivation: passing pairs outside E <= M + x omega n^2 with M << R^{-0.075} omega n^2
(l. 6659-6668) and x = 1/10 + o(1) (Markov on (25.6); marked and pre-restricted passing pairs are o(omega n^2));
E and its complement are unions of products of label-parts; the lower passing bound of §25.4 holds with
c_0 = 1 - o(1) (multiplicatively, error L^{-C}/omega per product, so no accumulation over <= e^{2R^{0.32}} products);
applied to P_s x P, P_l x P_s and each large product outside E it gives (1-o(1)) omega |E^c| <= (x + o(1)) omega n^2;
the point q of l. 6727 then has >= (1 - x - o(1)) n partners. In the large-discriminant case x = O(W^{-4}).
With "10 eta W" replaced by "K eta W", K <= 5770 needs no other change (2^{K eta W} <= R^{0.04}); so
c_0 = 1 - 1/5770 - o(1) is available with the manuscript's own eta. Volume bound: n e^{R^20} <= n' e^{R^20 + 1}.

## 5. Citations in the segment
- [kadiri] H. Kadiri, "Explicit zero-free regions for Dedekind zeta functions", preprint 2011 (later IJNT 8
  (2012)); URL in the bibliography resolves; §2.1.2 "Second ingredient: an explicit formula" contains the
  formula for -Re zeta_K'/zeta_K(s) (quoting Lagarias-Odlyzko (8.3)) with 1/s, 1/(s-1), zeros, (1/2) log d_K
  and Gamma-terms. EXISTS, SAYS WHAT IS CLAIMED. Only positivity of the zero-sum is used.
- [sutherland] MIT 18.785 Fall 2019 Lecture 12 "The different and the discriminant": Theorem 12.19
  (unramified iff prime does not divide the discriminant) and Proposition 12.27 (towers:
  D_{C/A} = D_{B/A}^{[M:L]} N_{B/A}(D_{C/B})). EXISTS, SAYS WHAT IS CLAIMED (D_K = D_F^2 N_F(d_{K/F})).
- [guth-katz] Prop. 2.5 via `eq:incidences-1` (not re-checked here; standard).

## 6. Sanity checks
- Z[i] disc: K = Q(i), small-disc case; pairs = primes 1 mod 4, mu = log(X/R) + O(1), omega ~ sqrt(R/X).
  Comparisons within colours >= omega^2 n^4/(D R^{0.04}); available rotations (denominators supported on
  log p <= R) give <= ~ omega n^3 R: so D >~ n sqrt(R/X) R^{-1.04}, which is *below* n/sqrt L: the hypotheses
  verified in §25 do not contradict the lattice example (as they must not).
- Q(sqrt(-m)), m large: Lemma 1.2 reads e^x 2^t / sqrt(m) up to m^{o(1)}, matching genus theory (rotations
  z/z-bar correspond to ideals with 2-torsion class). Large-disc regime log D_K >= R^{0.8} = (log n)^{0.8a} is
  the Blomer-Granville regime where one lattice has >> n distances: consistent with omega = 1 sufficing.
- Q(zeta_12): tau-exchanged degree-one pairs only over p = 1 mod 12 (2 pairs each, density 1/4): mu coefficient
  1 as in Lemma 1.1 (equality), d + log D_K = O(1).
- Degree growing to 200 W^2: every use of d is through d = R^{o(1)}, d! << H_*, (1+d)^{3b} = exp(polylog R);
  Lemma 1.1 only needs A >= c(d + log D_K), supplied by the case split (A = R > R^{0.8} + d).
  No prime ideal theorem (asymptotic or lower bound) is used anywhere in §§23-25; rational primes only via
  Chebyshev/Mertens upper bounds. No Siegel-zero sensitivity.

## 7. Verdict
Errors: none found. Gaps: none that I could not close; all steps re-derived (list above).
External inputs taken as given: `thm:heights` incl. §21.5 (l. 6001-6259), `eq:rotation-model-4` (l. 6354-6399),
Prop. `thm:rotation-model`, `eq:incidences-1`, Pluennecke-type bounds of §4 (`eq:addition-1..3`), the reference
argument of §10.9 (which I re-proved in one line), the bounded-unit count of §18.2 (re-proved).

Probability §§23-25 correct as written (no mathematical error): ~0.85. Correct up to repairable gaps: ~0.95.
Three riskiest steps (all checked, ranked by intricacy):
1. `eq:first-box-6` (l. 7382-7437): truncated Bonferroni with tests cut at V_p and the negative-part bound.
2. `eq:first-box-3` and its uses (l. 7240-7251, 7273-7283, 7358-7360): moduli beyond Y are controlled only via
   r_b; relies on the exact form of `thm:characters` (bad/good, squares) and on integrality from `thm:heights`.
3. Lemma `thm:discriminant-3` (l. 6866-6920): the product trick to reach the range of Lemma `thm:discriminant-2`.

Status: COMPLETE.
