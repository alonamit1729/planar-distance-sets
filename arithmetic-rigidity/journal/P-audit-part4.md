# Referee audit of Part IV ("The sieve and the iteration"), Price / GPT-6.3 Astra, Hexagon 2612.03581v1

Source: `/tmp/price/src/89-proof.tex`, lines 7472-8787 (line numbers = that file). Written 19 Dec 2026, progressively.
Verdicts: **VERIFIED** = I re-derived the step; **PLAUSIBLE** = structure read and believed, not every inequality
re-derived; **GAP**; **ERROR**. Taken as given (not audited here): `thm:discriminant` (l. 6738), `thm:rotation-model`
(l. 6260 ff.), §11.1 rectangle bound / §§12-18 residue machinery, Prop. `thm:graphs` (§4), the incidence inputs of §2.

Notation: n = |P|, L = log 2n, D = D(P), eps = D sqrt(L)/n. Box of parameter T, degree d: field K (conjugation tau),
fractional ideal a, radii R_sigma, V = prod R_sigma / N(a) <= n e^T, every point z has m_z z in a, 1 <= m_z <= e^T.
"Relative order" of v at a prime P = v_P((v) a^-1). A segment = ordered pair of distinct points; a comparison = ordered
pair of segments of equal length; its direct motion g(z) = uz + t; k_g = number of matches of g; A_g = domain of g in P.

---

## 1. §27 `sec:box-sieve` (l. 7474-7744): a sieve in a box

Standing assumptions: box, d <= (log T)^3, T large, T^4 <= L^{1/2}; eps_0 = 10^-6. **D(P) does not enter §27 at all.**

### 1.1 What is proved (self-contained)

- **(27.1) packing** (l. 7484-7494): a coset of a fractional ideal I meets a product of intervals/discs of radii r_sigma
  in <= e^{O(d log 2d)} (1 + prod r_sigma / N I) points. Consequence n e^{-O(dT + d log 2d)} <= V <= n e^T.
- **(27.2) equidistribution of the full lattice** (l. 7497-7516): for N(b) = Q <= n^{10 eps_0}, each coset of ab has
  vol(box)/(Q covol a) * (1 + O(n^{-1/(2d)})) points in the full box of radii m R_sigma (m <= e^T).
- **(27.3) large sieve for arbitrary subsets** (l. 7520-7549): for any <= n^{8 eps_0} distinct additive characters of
  moduli of norm <= n^{4 eps_0}, and any A in P: sum_chi |n^-1 sum_{z in A} chi(z)|^2 <= e^{2T^2} |A|/n (denominators
  must be units at the moduli; otherwise per denominator with chi(mz)). Also in operator (dual) form and tensored.
- **Sieve polynomials** (l. 7553-7605): a list of degree-one primes with Y < log p <= theta L, Y >= T^5, grouped into
  positions i (singletons or pairs of equal norm); I_i in [0,1] a function of the agreement indicators
  (x = y mod a p), u_i its model mean, Omega = prod(1 - u_i). Dyadic blocks in log p; Bonferroni truncation at degree
  k_j = 2(M + j) in block j gives polynomials L <= prod(1 - I_i) <= U with model means in [0.9 Omega, 1.1 Omega], every
  monomial of modulus norm <= n^{eps_0}; coefficient bound (27.4).
- **Lemma `thm:box-sieve` (27.5)**: for A, B in P of masses a, b: |n^-2 sum_{A x B}(B(x,y) - lambda_B)| << Omega e^{-Y/2} sqrt(ab).
- **Cor. `thm:box-sieve-2` (27.6), one-sided avoidance**: choose ONE side of each pair {p, tau p} from any list of
  exchanged degree-one pairs; x ~ y ("passing") if x != y mod a p for every chosen p; omega = prod(1 - 1/p).
  Then omega >> min(1, sqrt(Y/L)) and #{(x,y) in A x B passing} << omega (ab)^{0.95} n^2.
- **Lemma `thm:box-sieve-3` (27.7)**: the deviations from lambda_B of the counts with an extra congruence
  m_x m_y (x - y) in a b, summed over ALL b of norm <= n^{eps_0} supported on small primes (log p <= Y) or on primes of
  residue degree >= 2, total << Omega e^{-Y/2} sqrt(ab).
- **Lemma `thm:box-sieve-4`**: for Z in P, |Z| >= n/2: all but O(n^2 e^{-Y/3}) ordered pairs (x, y) have >= c omega^2 n
  points z in Z with x ~ z and y ~ z.

### 1.2 Verdicts

| lines | step | verdict | note |
|---|---|---|---|
| 7484-7494 | (27.1) | VERIFIED | norm lower bound for differences + disjoint sup-norm balls, (1 + 2 (prod r/NI)^{1/d})^d |
| 7497-7516 | (27.2) | VERIFIED | first minimum >= V'^{-1/d}, Minkowski II, covering radius <= d lambda_d = e^{O(T + d log d)} V'^{-1/d}; needs d (T + d log d) << L, true since T^4 <= L^{1/2} |
| 7533-7549 | (27.3) | VERIFIED | Gram matrix in L^2(nu), nu = 4d-fold convolution of the uniform law on the full lattice box: off-diagonal entries O(n^{-1/(2d)})^{4d} = e^{O(d)} n^-2, at most n^{8 eps_0} characters, so Gram norm <= 2; sum over Z dominated by sum over translates v in Z - supp nu (<= n e^{T^2} of them by (27.1) at radii (4d+1) m R); duality. This is a genuine large sieve valid for ARBITRARY (sparse, mixed-denominator) subsets; no level-of-distribution hypothesis on P is needed or used. All sieve primes have p > e^Y > e^T >= m_z, so denominators are units. |
| 7570-7591 | Bonferroni block sieve | VERIFIED | For fixed (x,y), prod(1 - I_i) = P(no event) for independent Bernoulli(I_i); block-wise Bonferroni; prod U_j - prod a_j telescopes to <= sum_j E_j prod_{l != j} U_l. Block sums of u_i are O(1) by `thm:discriminant` (independent of d; A >= Y >= T^5 >= c(d + T) ok). E(E_j) <= C^{k_j+1}/(k_j+1)!, summable over j with k_j = 2(M+j). Level: 2 theta L sum_j (k_j+1) 2^-j <= eps_0 log n. This is a Brun/fundamental-lemma sieve with s = eps_0/theta large; no claim is made beyond the fundamental-lemma range (primes above n^theta are simply not sieved, costing a constant in omega). Consistent with sieve theory (no parity issue: the bilinear remainder is handled by the large sieve). |
| 7593-7605 | (27.4) | VERIFIED | touched blocks bounded by prod(1 + u_i) << 1 each |
| 7609-7630 | (27.5) | VERIFIED | every nonconstant coefficient << Omega e^{-0.9Y}; <= n^{4 eps_0} characters; Cauchy-Schwarz + (27.3) on both endpoints. The error is Omega e^{-Y/2} sqrt(ab): nontrivial only for ab >> e^{-Y}. That is the correct and expected shape. |
| 7632-7648 | (27.6) | VERIFIED | omega: the chosen sides carry at most half the reciprocal sum over all prime ideals, so sum 1/p <= (1/2) log(theta L/Y) + O(1). Upper bound: drop tests up to Y' = Y + 10 log(1/ab), omega' <= C omega (Y'/Y)^{1/2} << omega (ab)^{-0.05}, error omega' e^{-Y/2} (ab)^{5.5}. |
| 7652-7702 | (27.7) | VERIFIED | I_b = average of N(b) characters psi of m_y x' - m_x y'; total weight of one psi over all b is e^{O(d log 2Y)}/N(c); chi (high degree-one primes) and psi (other primes) have disjoint supports so (chi, psi) is readable from the product up to multiplicity e^{dT}; (27.3) with <= n^{7 eps_0} characters; loss e^{O(T^2 + d log 2Y)} against e^{-0.4 Y}. |
| 7706-7744 | two passing edges | VERIFIED | Fourier coefficients c_p(a,b) = (1_{a=0} + 1_{b=0})/p - 1/p^2; only terms with nontrivial sum frequency survive after subtracting the model mean; sum of squares of coefficients << omega^4 e^{-2Y + 2T^2}; tensor large sieve; Markov. |

**The square root.** Among passing segments v = x - y the relative order at each chosen p is exactly 0 (denominators are
units there, and v in (m_x m_y)^-1 a). The squared length v tau(v) fixes rel-ord_p(v) + rel-ord_{tau p}(v) (l. 7836-7841,
via (v tau v)(a tau a)^-1), hence both. Only one congruence condition per pair has been imposed; the cost is
omega = prod over ONE prime of each pair, whose reciprocal sum is <= half of sum over all prime ideals of 1/N p
<= (1/2) log(L/Y) + O(1) (`thm:discriminant`, leading coefficient 1 independent of the field). VERIFIED.
In Z[i]: omega = prod_{p = 1 (4), e^Y < p < n^theta}(1 - 1/p) ~ c sqrt(Y/L), the Landau-Ramanujan exponent.

**Answer to "what sieve is used".** Not a dimension-1/2 lower-bound sieve at the sifting limit. It is a combinatorial
(Brun, block-truncated Bonferroni) sieve in the fundamental-lemma regime (sieving range n^theta, level n^{eps_0},
theta << eps_0), which gives matching upper and lower bounds 0.9 Omega ... 1.1 Omega; the remainder is a bilinear form
in the two endpoints, bounded by a large sieve inequality that holds for arbitrary subsets of the lattice box.
The lower bound >> omega n^2 is therefore for A x B with ab >> e^{-Y}; for sparser products only the upper bound
omega (ab)^{0.95} is claimed. I see no flaw.

## 2. §28 `sec:terminal` (l. 7746-7888): Assertion D

**Prop. `thm:terminal`**: box of parameter T, d <= (log T)^3, T large, T^112 <= L^{1/2}  =>  D(P) >> n/(T^66 sqrt L).
More precisely, with X = T^100, omega = prod over one chosen side of EVERY exchanged degree-one pair with
X < log p <= theta L, mu = 2 sum 1/p over chosen sides:
(28.1) D >> n omega / T^116; (28.2) if D <= n/sqrt L then omega <= T^170/sqrt L and log L - 341 log T <= mu <= log L + O(1).

| lines | step | verdict | note |
|---|---|---|---|
| 7789-7806 | exclusion (i): \|sigma v\| >= R_sigma e^{-T^3} | VERIFIED | cells of mass e^{O(dT) - T^3}, bounded neighbours, (27.5) summed over d e^{O(T^3)} cell pairs; error e^{O(T^3) - X/2} |
| 7808-7823 | exclusion (ii): small-prime part of (m_x m_y v) a^-1 has log norm <= T^105 | VERIFIED | divisor b with T^105 <= log N b <= T^105 + dX; ordinary fraction e^{2T^2}/N b; Rankin trick sum N b^{-1+1/X} <= e^{O(d log X)}; (27.7) transfers to passing pairs with the factor omega |
| 7825-7829 | exclusion (iii): no hit at residue degree >= 2, log p > X, log N p <= theta L | VERIFIED | sum_{p > e^X} d p^-2 |
| 7833-7847 | colouring | VERIFIED | cleared ideal has log norm <= L + O(dT), so <= 2/theta prime factors of log norm > theta L, all with log p > X; allocations <= 2^{2/theta} per length. Within a colour every relative order above log p > X is fixed. (Unstated but harmless: a degree-one prime with tau p = p is ramified over the fixed field, so p <= e^T; and for tau-fixed primes the order is fixed by the length anyway.) |
| 7849-7858 | <= exp(T^108) multipliers u = v'/v over all colours | VERIFIED | ideal (u) from two ideals of norm <= e^{T^105} and four denominators; \|log\|sigma u\|\| <= T^3 + log 2; units with all conjugates <= e: e^{O(d^2)} |
| 7862-7864 | lower bound c omega^2 n^4 / D | VERIFIED | >> omega n^2 passing segments from (27.5) with A = B = P; Cauchy-Schwarz over <= 2^{2/theta} D colours. **D enters here, linearly, as the number of colours.** |
| 7866-7873 | motions with k_g < n e^{-T^110} | VERIFIED | passing pairs inside A_g x A_g << omega n^2 (k_g/n)^{1.9} by (27.6); sum_t k_g = n^2 per multiplier; e^{T^108} multipliers; total omega n^3 e^{T^108 - 0.9 T^110} |
| 7874-7878 | motions with k_g >= n e^{-T^110} | VERIFIED | drop tests up to T^112: omega' <= C T^6 omega, error e^{-T^112/2 + T^110}; <= C T^6 omega k_g^2 per motion; Guth-Katz (2.1) over a range of log-length T^110 gives omega n^3 T^116 |
| 7879-7887 | (28.1), (28.2) | VERIFIED | **D enters (28.2) as D <= n/sqrt L, giving omega << T^116/sqrt L (stated T^170).** A constant Lambda in D <= Lambda n/sqrt L is absorbed (T^54 of room). |

"Applying the sieve inside the motion domains" is exactly (27.5)/(27.6) with A = B = A_g: legitimate because the large
sieve (27.3) holds for arbitrary subsets. The factor omega in the upper bound is real. VERIFIED.

**Assertion D** follows (exp(-T^110) << T^-66; needs delta_0 <= 1/224). VERIFIED given §27 and Guth-Katz Prop. 2.5.

**Examples.** (a) Z[i] disc, n points: d = 2, T = O(1); passing = v not divisible by the chosen Gaussian prime above
each p = 1 (4), e^X < p < n^theta; omega ~ c sqrt(X/L); colours ~ D ~ n/sqrt L; lower bound omega^2 n^3 sqrt L ~ omega n^3 sqrt X;
upper bound omega n^3 T^116: consistent (sqrt X = T^50). The method reproduces the Landau-Ramanujan order with a constant
that is a fixed (astronomically small: 2^{-2/theta}, T^-66 at the threshold T) multiple; no contradiction with 0.9730.
(b) Z[omega] disc: same with p = 1 (3). (c) Sparse subset of a lattice disc of density rho: it is a box with
T ~ log(1/rho), and the conclusion D >> n rho^{O(1)}... precisely n/(T^66 sqrt L): **polylogarithmic in 1/rho**. Sanity:
a subset of density rho of an N x N grid has n = rho N^2 points and D <= min(n^2, N^2/sqrt(log N)) = (n/rho)/sqrt L; so
D/(n/sqrt L) can be as large as 1/rho but the lower bound only claims (log 1/rho)^-66. No contradiction. Is the lower
bound plausible for, e.g., P = a sub-grid (kZ)^2 inside the disc (rho = k^-2)? D = that of a disc: n/sqrt L. Fine.
For P = points of the disc on a line (rho ~ n^-1/2...) T would be ~ log n, outside the range T^112 <= sqrt L. Fine.
(d) Real field (tau = 1): no exchanged pairs, omega = 1, D >> n/T^116: true (collinear sets).
(e) Q(zeta_12) model set: d = 4, tau exchanges the primes above p = 1 (12) in pairs (4 degree-one primes, 2 pairs:
sum over chosen sides = 2/p for p = 1 (12): total (2/4) log log = (1/2) log log); primes p = 5, 7, 11 (12) have residue
degree 2 and are discarded for free. omega ~ sqrt(X/L) again: consistent with D ~ C_K n/sqrt L for model sets.

## 3. §29 `sec:rectangles` (l. 7890-8207): comparisons on unions of rectangles

**Prop. `thm:rectangles`**: box hypotheses of `thm:terminal`, D <= n/sqrt L, H = T^10, S = T^G, G = 10^8, S <= L^0.001.
If F = nonzero segments of a union of <= exp(T^200) disjoint rectangles A_i x B_i, |F| = rho n^2 >= n^2 S^-0.02, then the
number of comparisons within F exceeds n^3 L S^-0.60. (Matches the hypothesis of §11.1, l. 3795-3797, with exp(H^20).)

Mechanism (self-contained). Y = T^1000; P* = all exchanged degree-one pairs with Y < log p <= theta L, mu* = 2 sum 1/p_i.
For a segment, J = number of pairs "hit" (positive relative order on at least one side; determined by the length).
Weight w = 2^-J 1{no pair hit on both sides, J >= 0.495 mu*} 1{line(x,y) has <= L^0.17 points}. 2^-J 1{no double} is
the probability of passing a uniformly random choice of forbidden side per pair, so sum w ~ rho n^2 e^{-mu*/2}.
For a comparison with direct motion g and reversing motion h, an index is "marked" for a motion f if the ideal
j_f = (u) a_in a^-1 = tau(b)/b has nonzero order there; Z_f = 4^-B(f), B = number of marks. At a hit without doubles
exactly one of g, h is marked, so w(s) w(s') = Z_g Z_h. Sieve inside the domain of one motion to bound the sum of the
other motion's Z; then exchange roles.

| lines | step | verdict | note |
|---|---|---|---|
| 7921-7927 | (29.2) log L - 1300 log T <= mu* <= log L + O(1) | VERIFIED | from (28.2) (-341 log T) and removal of T^100 < log p <= T^1000 (-900 log T - O(1)). **Uses D <= n/sqrt L through (28.2).** |
| 7939-7956 | (29.3) before cut-offs | VERIFIED | weight = prod(1 - (1/2)(1_X + 1_Z)), u_i = 1/p_i; (27.5) per rectangle, errors e^{T^200 - Y/2} |
| 7947-7956 | cut J < alpha mu* | VERIFIED | Chernoff with h = 0.005: lambda - h alpha - 1/2 = 0.502494 - 0.002475 - 0.5 = 1.9e-5 > 0. Saving L^{-1.9e-5} T^{O(1)}: tiny but tends to 0 since L >= T^{1/delta_0}. |
| 7958-7967 | line cut-off | VERIFIED | Szemeredi-Trotter: O(n^2 L^-0.17) segments on lines with > L^0.17 points, **using a line has <= D + 1 <= n/sqrt L + 1 points**; exponent -0.17 + 0.5 - 0.495 log 2 = -0.0131 |
| 7971-8006 | (29.4), (29.5) | VERIFIED | I recomputed the action on relative orders: direct: (a,b) + ord j_g; reversing: (b,a) + ord j_h (uses ord_p(tau a) = ord_{tau p}(a)). j tau(j) = 1 in both orientations. |
| 8010-8039 | domain box, (29.6), (29.7) | VERIFIED | I = a_in b; M(u) = V e^{-A(u)}/N b; radii 2 r_sigma agree at complex-conjugate embeddings; denominators <= e^{4T}; valid box of parameter T_f = 10(T + s_f) and size k |
| 8043-8083 | (29.8) D_f << e^{-3mu*/4} q_f E_f (C_f + e^{-Y/3} k^2) | VERIFIED | I_i = (3/4) 1{exactly one agreement}, u_i = (3/4)(2/p - 2/p^2), Omega << e^{-3 mu_f/4}; mu* - mu_f <= log(Y_f/Y) + log(L/log 2k) + 2b(f) + O(1); sets {x in A_i, fx in A_j} x {y in B_i, fy in B_j}, product sizes sum <= C_f + k by disjointness of the rectangles; empty-list case handled. Sieve hypotheses T_f^8 <= log 2k, Y_f >= T_f^5 hold. |
| 8087-8138 | (29.9) exceptional motions | VERIFIED | sum_t k_f = n^2 per multiplier; k_f (1 + s_f/T^100)^40 <= e^{O(T^2)} M(u); (u) determined by b; sum_u e^{-A(u)} <= e^{O(d^2)} per b; Euler product over b with weights a^B e^{10 b}: L e^{O(T^2)} e^{-(1-a) mu*}; exceptional factor e^{-T^10/2} + d e^{-Y} |
| 8142-8161 | (29.12) | VERIFIED | sum k_f^2 q_f^{5/4} << n^3 L (dyadic, (L/j)^{15/16}); Hölder; needs Guth-Katz in the reversing orientation (§10.1 l. 2989-2993: reflect the source and apply to the union; fine) |
| 8163-8174 | (29.13) | VERIFIED | |
| 8178-8195 | both multiplicities < n^{1/10} | VERIFIED given Prop. `thm:two-motions-2` (l. 3183, Part II, not audited here) | hypotheses (10.6) with F = e^{T^2} + L^100, scale sqrt n, K = n^{1/10} check out; O(n^3 L^0.17) such comparisons; exponent 0.17 + 1.5 - 2(0.495) log 2 = 0.98378 < 0.985. Lattice sanity: v = conj(a) w, v' = a w; k_g ~ n/|a|^2, k_h ~ n/|w_prim|^2, |a|^2 |w|^2 <= n, so both small is impossible in a lattice disc: the claim is the right shape. |
| 8197-8206 | conclusion | VERIFIED | Cauchy-Schwarz over lengths: (sum_F w)^2 <= D * sum_{comparisons in F} w w'. **D enters linearly: rho^2 << (D sqrt L/n) * sqrt L e^{-mu*/2} (eta^{1/5} + ...)**; prefactor <= T^650 against S^0.001 = T^{10^5}. eta >> rho^10 T^-3250 >= S^-0.21. |

The exponents (alpha = 0.495, h = 0.005, 0.17, 0.015) are tuned with margins of 1e-5 to 1e-3 in the exponent of L; I
re-computed each and they hold. Fragile but correct.

**Heuristic cross-check (Z[i]).** sum over segments of one length of w ~ n r'(l), r' = number of representations up to
the sieved primes, average sqrt L e^{-mu*/2} ~ sqrt Y. Sum over comparisons of w w' ~ n^3 sqrt L e^{-mu*} poly(Y) versus the
claimed bound n^3 L e^{-3 mu*/2} = n^3 sqrt L e^{-mu*} * (sqrt L e^{-mu*/2}): same order up to powers of T. And
sum_g k_g^2 4^{-B(g)} ~ n^3 L e^{-3mu*/4} is what the Euler product (29.11) predicts (each split prime dividing the
denominator of the rotation costs 1/4 and occurs with "probability" 1/p on either side: exp(-(3/4) mu*)). Consistent.

## 4. §30 `sec:box-degree` (l. 8209-8274): d << log T

**Prop. `thm:box-degree`**: box of parameter T, d <= (log T)^3, T^112 <= L^{1/2}, S = T^{10^8} <= L^0.001, D <= n/sqrt L
=> d <= C log T (C absolute, non-effective: proof by contradiction along a sequence with d/log T -> infinity; then
necessarily T -> infinity since d <= (log T)^3).

| lines | step | verdict | note |
|---|---|---|---|
| 8223-8234 | law with cost A = O(log T) | VERIFIED | whole square in `thm:rectangles` gives >= n^3 L T^{-0.6G} comparisons (**this is the only entry of D in §30**, via `thm:rectangles`); middle range costs n^3 L^0.15; exclusion of short conjugates: l^2 norm of in-cell length counts by Guth-Katz, triangle inequality, Cauchy-Schwarz. A = 0.6 G log T + O(1) = 6e7 log T + O(1). |
| 8238-8245 | blocks | VERIFIED | Minkowski coordinates sigma(x)/R_sigma; motion acts diagonally and exactly; r >= d/4 blocks (real reciprocal pair, compact pair, complex reciprocal quadruple); \|log\|sigma u\|\| <= 2T^3 so endpoint determinants >= e^{-T^4} = e^{-Q^4} |
| 8247-8257 | cell mass exp(-d V_1 + O(T^2)), pair entropy >= 2 d V_1 - O(T^2 + log T) | VERIFIED | (27.1) per denominator; H(p) >= min(-log q) - KL(p\|\|q) with KL = O(A) from (2.5) |
| 8259-8268 | nested grids, deficit o(1), boundary probability | VERIFIED | chain rule: total deficit <= O(T^2 + rJ + dJ + d) over ~T^28 steps |
| 8270-8273 | application of Prop. `thm:graphs` | VERIFIED as an application (hypotheses of §4.1, l. 1472-1523, all checked: Q = T, V = T^41 >= 2T^40, Q^30 <= V <= L^0.08, r <= d <= 10 Q^2, A + log V = O(log T) = o(r), (4.1) exact with no earlier-block terms) | correctness rests on `thm:graphs`/`thm:planes` (audited elsewhere) |

Remark. Unlike §8 no sub-classification of the 4-orbits (nearly compact / nearly real / separated) is made; that is
legitimate because the hypotheses of §4.1 do not ask for it (in §8 it was needed to build the coordinates and the
entropy; here the lattice volume gives the entropy directly).
Sanity: a model set of degree d is a box with T ~ log disc >= c d, so `thm:box-degree` only bites as "D <= n/sqrt L
forces d <= C log(d log d)", i.e. bounded degree for few-distance model sets. Consistent with the heuristic that the
Landau-type constant C_K exceeds 1 for large degree. No contradiction with Z[i], Z[omega] (d = 2), Q(zeta_12) (d = 4).

## 5. §31 `sec:box-differences` (l. 8276-8417): small difference set

**Prop. `thm:box-differences`**: same assumptions; for each small fixed xi > 0, after deleting O_xi(n/(log T)^12) points
the remaining V_1 has |V_1 - V_1| <= n exp(T^xi).

| lines | step | verdict | note |
|---|---|---|---|
| 8295-8329 | primes up to S^A: Prop. `thm:small-classes` per list; transfer to passing pairs | PLAUSIBLE | depends on Part II (§§12-17), which needs exactly the rectangle bound supplied by `thm:rectangles`. The transfer mechanism (intersect label rectangles with the passing relation by (27.5); S^{O(A)} e^{O(sqrt H)} rectangles against e^{-X/2}) is sound. I did not re-derive the "(log T)^-14" exceptional proportion: it is an output of the Part II moment bounds. |
| 8333-8381 | primes S^A < p <= e^X: Prop. `thm:large-classes`, §large-orders; transfer by (27.7) | PLAUSIBLE | X = H^10 <= S, counts <= e^{H^12} check out; congruence ideals of norm <= e^{bdX} <= n^{eps_0} on primes with log p <= X are of the type allowed in (27.7). Identification of the normalised residues with box residues for T^5 < log p (l. 8350-8358) is reasonable (denominators are units; no class contains U by (27.2)). |
| 8385-8396 | displacement set \|D\| <= D(P) exp(T^{xi/10}) <= n omega exp(T^{xi/10}) | VERIFIED given (31.2) | **D(P) enters as the number of lengths, and D <= n/sqrt L << n omega.** Constant-insensitive. |
| 8398-8416 | two uses of common neighbours | VERIFIED | degree bound via (27.5); two-passing-edges lemma; triples with a discarded edge <= O(n^3 omega^2/(log T)^14); \|D_1\| <= \|D\|^2/(c n omega^2/2) = O(n e^{2T^{xi/10}}) (omega cancels); then n/2 common partners give \|V_1 - V_1\| <= 2\|D_1\|^2/n. |

## 6. §32 `sec:box-orders` (l. 8419-8582) and §33 `sec:improvement` (l. 8584-8786): Assertion C

Set-up (l. 8421-8442): hypotheses of Assertion C (D <= n/(2 sqrt L), box of parameter T_old, d <= (log T_old)^3,
T_old <= L^{delta_0}). Apply §§29-31 (they need D <= n/sqrt L), replace P by V_1 (loss O_xi(n/(log T)^12)), relabel n, L,
put T = 2 T_old (pays for the smaller n in the volume bound). Then D(P) <= n/sqrt L for the relabelled set,
d <= (log T)^{3/2} (from `thm:box-degree`), R = T^a, a = 10^-4, nu = 10^-9, xi < 10^-15, X = T^100.

| lines | step | verdict | note |
|---|---|---|---|
| 8427-8434 | relabelling; **the factor 2** | VERIFIED | D(P') <= D(P) <= n/(2 sqrt L) <= n'/sqrt L' as soon as n'/n >= 1/2 (1+o(1)). With theta < 1 in place of 1/2 one needs 1 - C_xi/(log T)^12 >= theta (1 + o(1)), i.e. T >= T_theta. This is the only place where the constant 1/2 is consumed. |
| 8446-8458 | progression data (32.1) | VERIFIED given (5.3) | (5.3) = Sanders' Bogolyubov-Ruzsa: r << kappa^6, logs << kappa^6 log(2+kappa), kappa <= T^xi: total <= T^{7 xi} <= T^{nu/100}. Displacement parameters number <= n exp(O(T^{nu/100})). |
| 8460-8480 | (32.2) [a : Lambda] <= e^{T^113} | VERIFIED | progression on the long variables has >= n e^{-T^111} points; packing in dimension <= d-1 impossible (needs L/d >> T^111); covolume comparison |
| 8482-8497 | S_0, (32.3), surjectivity onto a/p^2 a, "twice the uniform fraction" | VERIFIED | \|S_0\| <= T^114 + T e^{T^{nu/100}} <= exp(R^0.01) (for astronomically large T); long variables have width e^{T^110} >> modulus e^{2T^105} |
| 8501-8546 | orders above S_0 | VERIFIED | one residue-field equation with a nonzero coefficient fixes one integer variable mod p; for p > e^{R^0.025}: fraction <= max(2/p, 1/M_i) ("by the widths": M_i >= e^{R^0.05} may be smaller than p, still fine); smaller p: b = R^0.015 primes, (O(d log T))^b/b!; transfer to passing pairs via (27.5) on matched label classes (sum sqrt(ab) <= 1); list size (32.5) |
| 8550-8582 | orders outside S_0, (32.6), exclusions of double/higher-degree/square hits for log p > R^0.1 | VERIFIED | b' = T^{nu/16} <= R^0.005; transfer by (27.7) with ideals of norm <= e^{T^105} |
| 8597-8621 | §33.1 criterion (33.1) | VERIFIED | sum_t k_g^2 <= n^2 \|U cap u^-1 U\|; T^6 omega n^3 e^{-R^0.15}; height filter via (22.4) (taken as given) with saving c R^2/d against list size R^1.1 |
| 8625-8658 | §33.2 large discriminant (log D_K >= R^0.8) | VERIFIED given `thm:discriminant-3` | denominators of u off S are <= b' degree-one primes, exponent one, distinct rational primes (from §32.3 on the source displacement); \|U cap u^-1 U\| <= n e^{O(T^{nu/100})}/Q(u); groups e^{O(R^0.13 + d log T)}; hypotheses of `thm:discriminant-3` (b_0 <= R^0.005, R <= log Q <= R^{105/a}, R^0.8 <= H <= e^{R^0.01}) hold |
| 8662-8732 | §33.3 small discriminant: second sieve at R < log p <= X, two-sided bound on rectangles of masses >= e^{-R^0.32} | VERIFIED | Omega >> sqrt(R/X) needs R >= c(d + log D_K): that is why the discriminant must be small. The §27 large sieve is useless here (loss e^{2T^2} against primes of size e^R), so a bespoke large sieve on the representation space (offset, integer variables) is used: distinct characters have inner product <= e^{-T^110/2} because the quotient character is nontrivial on a long variable (surjectivity of §32.1) with period <= e^{2T^105}; Gram norm <= 2; loss only e^{O(T^{nu/100})}. Error e^{-R + O(log T + T^{nu/100})}/sqrt(a_1 a_2). Combination: U*U_1 above, L*U_1 - U*(U_1 - L_1) below (checked pointwise), high polynomials replaced by their means by (27.7). |
| 8734-8741 | <= exp(R^1.1) ratios | VERIFIED | |
| 8745-8760 | hypotheses of `thm:rotation-model` (strong form) | VERIFIED as a checklist against l. 6268-6328 | omega_* sqrt L >= R^0.4; (22.2) three ranges (C_0 = 50/a for the middle one); lower bound c_0 ab; exclusions o(omega_* n^2 R^-100); <= 2^{2/theta} D <= D R^0.04 colours; (22.3) outside o(omega_* n^3 R^-100) comparisons; (22.1) from (32.1) |
| 8762-8771 | output | VERIFIED | parameter R^20 + 1 = (2 T_old)^{0.002} + 1 <= sqrt(T_old) (enormous room); degree <= (log 2T_old)^{3/2} <= (log sqrt T_old)^3; loss O(n R^-0.03) + O_xi(n/(log T)^12) <= C_0 n/(log T_old)^4 |
| 8773-8783 | delta_0 = 10^-13 | VERIFIED | S = T^{10^8} <= L^{10^-5}, T^120 <= L^{1/2}, R <= L^0.01 |

Proof of the main theorem from A-D (l. 194-218): re-checked, VERIFIED (B = min(sqrt T_0, ((1/2) log 1/eps)^{1/110});
losses sum to o(1); D(P_i) <= D(P); final contradiction 2 eps/c_0 >= e^{-B^110}).

## 7. Every place where D(P) (or eps = D sqrt L / n) enters Part IV

| line | form | sensitivity to a constant |
|---|---|---|
| 7767 | WLOG D <= n/sqrt L in `thm:terminal` (else the claim is trivial) | none |
| 7863-7864 | number of colours <= 2^{2/theta} D; comparisons >= c omega^2 n^4 / D | linear |
| 7884 | D <= n/sqrt L => omega << T^116/sqrt L, stated as T^170 (28.2) | slack T^54 |
| 7923-7927 | (29.2) mu* >= log L - 1300 log T, from (28.2) | slack T^59 in e^{mu} |
| 7958-7960 | a line carries <= D + 1 <= n/sqrt L + 1 points (Szemeredi-Trotter cut) | slack L^0.013 |
| 8197-8203 | Cauchy-Schwarz over lengths: rho^2 << eps * sqrt L e^{-mu*/2} (eta^{1/5} + ...) | slack S^{0.1} (any Lambda <= T^{10^6}) |
| 8212, 8223 | `thm:box-degree`, only through `thm:rectangles` (A = O(log T)) | as above |
| 8279, 8292 | `thm:box-differences`, through `thm:rectangles` (rectangle hypothesis of §11.1) | as above |
| 8392-8396 | \|D\| <= D(P) exp(T^{xi/10}) <= n omega exp(T^{xi/10}), using D <= n/sqrt L << n omega | constant absorbed in exp(T^{xi/10}) |
| 8428-8433 | **D <= n/sqrt L must hold again after deleting O_xi(n/(log T)^12) points: consumes the "2"** | needs theta < 1 as stated; see below |
| 8591, 8755 | O(D) colours, <= D R^0.04 colours | slack R^0.04 / 2^{2/theta} |
| 6278, 6658-6662 (used via 8760) | `thm:rotation-model` assumes D <= n/sqrt L (slack R^-0.075 per investigator B) | not audited here |
| 196-216 | main theorem: eps -> 0, D(P_i) <= D(P), 2 eps/c_0 < 1/2 | - |

§27 does not involve D at all. Nothing in Part IV uses eps -> 0.

**Verdict on claim (c)** (B-phase2 §2.1: "the factor 2 is consumed only at l. 8425-8433 as a deletion margin"):
**CONFIRMED.** Within l. 7472-8787 the hypothesis is used only in the form D(P) <= n/sqrt L for the current
(relabelled) set, and the one step where the stated constant matters is the relabelling at l. 8428-8433. Hence
Assertion C holds with "D <= theta n/sqrt L" for any fixed theta < 1, with threshold T_theta such that
C_xi/(log T)^12 <= 1 - theta (plus the original, non-effective threshold). Moreover every use has polynomial-in-T (or
at least R^0.04) slack, so even theta = 1, or D <= Lambda n/sqrt L with Lambda <= R^0.03 = T^{3e-6}, would go through
with trivial edits (the binding ones: colour count D R^0.04 at l. 8755 and l. 6658-6662; the line cut at l. 7960).
I did not re-verify l. 6658-6662.

## 8. External citations bearing on Part IV

Part IV contains no \cite itself; it uses, through earlier sections:
- Guth-Katz, Ann. of Math. 181 (2015), Prop. 2.5 (arXiv v3 numbering): number of rotations with >= k matches is
  O(n^3/k^2). Exists (OpenAlex W2101788557); the statement is as I remember it (|G_k| <~ N^3 k^-2, 2 <= k <= N). OK.
- Sanders, "On the Bogolyubov-Ruzsa lemma", Anal. PDE 5 (2012), Thm 1.1: proper symmetric coset progression of
  dimension O(log^6 K) and size exp(-O(log^6 K log log K))|A+S| inside (A-A)+(S-S). Exists (W2044472296); matches
  (5.3) (kappa^6, kappa^6 log(2+kappa)). OK (statement from memory).
- Kadiri, "Explicit zero-free regions for Dedekind zeta functions", IJNT 2012 (W2069153442): exists; the explicit
  formula used in `thm:discriminant` is standard (not re-read).
- Sharir-Solomon SoCG 2015 (W1534375050), Elekes-Sharir CPC 2011 (W2113226577), Berndt-Moree (Expo. Math. 2025,
  W4414148858): exist.
No fabricated reference found among those relevant here. (arxiv.org not fetched; existence checked with OpenAlex.)

## 9. Minor remarks (none is an error)

- l. 7845-7847: it is used silently that every degree-one prime with log p > X is either in an exchanged pair or
  tau-fixed (then ramified over the fixed field, so p <= e^T, or in any case its order is fixed by the length).
- l. 7947-7956: the Chernoff margin is 1.9e-5 in the exponent of L; l. 8195: margin 0.0012. Correct, fragile.
- l. 8228: "the sum of the masses is bounded" (enlarged cells, per embedding): yes, bounded overlap.
- l. 8511-8515: "by the widths" hides the case p > M_i.
- l. 8233, 8273: A = 6e7 log T; C in d <= C log T and hence the threshold of Assertion C are non-effective
  (contradiction along a sequence through `thm:graphs`/`thm:planes`).
- l. 8303-8304, 8315, 8373-8375: the exceptional proportions (log T)^-14 are outputs of Part II (§§12-17), not checkable
  inside Part IV.
- The remark at l. 7758-7764 (every n-subset of a Gaussian disc of radius C sqrt n has D >>_C n/sqrt L) is a clean,
  checkable consequence of §§27-28 + Guth-Katz alone (about 400 lines); it would make a good independent test of the
  sieve by a human referee.

## 10. Overall assessment of the segment

I found **no ERROR and no non-trivial GAP** in l. 7472-8787. §§27, 28, 29, 30, 32, 33 were re-derived inequality by
inequality (exponent bookkeeping included); §31.1-31.2 only at the level of "the transfer mechanism is sound" because
their content is the Part II residue machinery.

Dependencies outside the segment that the segment's conclusions rest on (not audited here):
`thm:discriminant` (l. 6738), `thm:discriminant-3` (l. 6866), (22.4) and Prop. `thm:rotation-model` (l. 6316),
Prop. `thm:two-motions-2` (l. 3183; used at l. 8179-8189), Props. `thm:small-classes`, `thm:large-classes`,
§normalization, §large-orders (used in §31), Prop. `thm:graphs` (§4), Guth-Katz, Sanders.

Probabilities (my own, for the segment's internal logic given those inputs as stated):
- correct as written: about 0.75;
- correct up to repairable gaps: about 0.90.
For Assertion D alone (§§27-28, self-contained apart from `thm:discriminant` and Guth-Katz): about 0.9 / 0.95.

Three riskiest steps (in order):
1. §31.1-31.2 (l. 8295-8381): the import of the Part II residue-class propositions "in the box range" with S = T^{10^8},
   H = T^10 and the transfer of their moment bounds to passing pairs; the only part of the segment I could not re-derive.
2. §29.4-29.7 (l. 8043-8195): the two-orientation double sieve. I checked (29.4)-(29.13) and the exponent arithmetic
   (margins 1e-5 ... 1e-3), but it also leans on Prop. `thm:two-motions-2` for comparisons with both multiplicities
   < n^{1/10} (O(n^3 L^0.17) of them): a strong statement from Part II.
3. §33.3 (l. 8662-8732) together with `thm:rotation-model`: the second sieve at primes e^R < p < e^X needs the bespoke
   large sieve on the representation space and the surjectivity of §32.1; verified, but it is the newest idea in the
   bookkeeping and feeds a 400-line proposition whose proof was taken as given.

## 11. Addendum: §31.1-31.2 checked against the Part II statements they import

I compared l. 8295-8381 with the *statements* (not proofs) of Prop. `thm:small-classes` (l. 5212), (17.6) (l. 5454),
Prop. `thm:large-classes` box range (l. 4784-4818), and the two estimates at the start of §16 (l. 5118-5132):
- §11.1 hypotheses in the second use (l. 3788-3806): S = T^{10^8} <= L, w = log S, H = T^10 with w^C = o(H),
  rectangle bound for <= exp(H^20) = exp(T^200) rectangles of area >= S^-0.02: exactly `thm:rectangles`. OK.
- small characteristics: f log p <= d A log S <= sqrt H = T^5. OK. Moment (17.6) transferred with the factor omega:
  pairs with more than S^{gamma/3} agreements number <= omega n^2 S^D (C b_1 log S)^{b_1} S^{-gamma b_1/3} <= omega n^2 S^-9.
- box range of `thm:large-classes`: p <= exp(H^10) = e^X, counts <= exp(H^12), H^10 <= S. OK. Double agreements
  omega n^2 S^-100 d log T; moment per piece omega n^2 S^C (O(d log T))^b; excess over S^{gamma/3} hits costs S^-10.
- So every loss in §31.1-31.2 is a negative power of S (= T^{-c 10^8}); the stated O_xi(omega n^2/(log T)^14) is a very
  generous bound, and the final O_xi(n/(log T)^12) likewise. No exponent mismatch found.
Verdict for §31.1-31.2 upgraded to: **PLAUSIBLE, interface VERIFIED** (hypotheses and exponents match the imported
statements; the imported proofs, §§12-17, about 1500 lines, are outside this audit).
