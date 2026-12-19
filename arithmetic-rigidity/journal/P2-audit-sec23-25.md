# Referee audit P2: second independent reading of Sections 23-25 (lines 6731-7469)

Object: Price / GPT-6.3 Astra, Hexagon 2612.03581v1, `/tmp/price/src/89-proof.tex` (line numbers = that file).
Written 19 Dec 2026 by a second referee sub-session. I read §23 (`sec:discriminant`), §24 (`sec:characters`),
§25 (`sec:first-box`) line by line and fixed every verdict below **before** opening `P-audit-sec23-25.md`;
the comparison with it is §4. To check that the segment's hypotheses and deliverables match, I also read as
statements (and partly as proofs): Definition `def:box` and Assertions A-D (l. 151-218), `eq:incidences-1`,
`eq:addition-1/2`, §18.2 (unit count), Prop. `thm:heights` + §21.1, §21.5, and all of §22
(Prop. `thm:rotation-model`, in particular §22.7 where the box is actually built), and the later uses of §23
(l. 7574, 7642, 7886, 7924, 8059-8065, 8133, 8630-8660, 8670).
Numerics: `code/R/phase20c/p2_sec23_25_checks.py` (+ `.log`).

Status: COMPLETE.

## 0. Headline

- **No error and no gap found in §§23-25.** I re-derived every inequality and exponent comparison; all hold,
  most with large room. The three results of §23, the lemma of §24 and the proof of Assertion B in §25 deliver
  what §25 and Part IV use, inside their stated hypotheses.
- Four places need a remark or a one-line repair (§2); none changes an estimate.
- The first reader raised no doubt that is a gap; I confirm its verdicts and add six small points it did not
  record (§4).
- **Box and archimedean places (§5):** the box bounds every point at **every** embedding of the box field,
  real and complex; this is in the definition (l. 160) and in the construction (l. 6725). What is bounded is
  each |sigma z| by its own radius, and only the **product** of the radii; nothing is said about single radii.
- Probabilities (conditional on the statements of `thm:heights`, §21.5 and Prop. `thm:rotation-model`):
  **segment correct as written 0.85; correct or repairable without a new idea 0.96.**

## 1. Table of verdicts

| # | Statement | TeX lines | Verdict |
|---|---|---|---|
| 23.1 | Lemma `thm:discriminant`: for B >= A >= max(1, c(d + log D_K)), sum over prime ideals with A < log Np <= B of 1/Np <= log(B/A) + O_c(1), no factor d | 6738-6767 | correct |
| 23.2 | Lemma `thm:discriminant-2`: rotations u (u tau u = 1) with orders prescribed over S, log\|sigma u\| in prescribed intervals of length b, x <= log Q(u) <= x+b, x >= 10d(H+d^2+1): at most exp(x - (H - log D_F)/2 + O(db + d log(2+H+d) + l)) | 6771-6856 | correct |
| 23.3a | Preamble: l = o(H), log D_F <= H/2, saving H/5 when db = o(H), in the regime d = R^{o(1)}, R^{0.8} <= H <= exp(R^{0.01}) | 6860-6864 | correct |
| 23.3 | Lemma `thm:discriminant-3`: sum of 1/Q(u) <= exp(-R^{0.5}) over rotations with fixed data on S, unit archimedean bins, denominator off S a product of <= b_0 <= R^{0.005} degree-one primes over distinct rational primes, R <= log Q <= R^C | 6866-6920 | correct; repair R1 (standing regime not restated) |
| 24.0 | Set-up: log norm of a nonzero difference of B-B is O(d(H_*+1)); parameters lambda, s, b, Y | 6924-6943 | correct |
| 24.1 | Bad moduli: (24.3), divisor bound, sum over bad b with r_b <= Y of 1/r_b <= e^{-2 lambda + o(lambda)}; good bounds q_b <= e^{5 kappa} r_b, \|U cap b\| <= n e^{8 kappa}/q_b; single prime powers | 6969-7012 | correct |
| 24.2 | (24.4) near-uniformity of B, B_1 mod good b; (24.5) sum over close characters of 1/q_b <= e^{-lambda+o(lambda)} | 7014-7052 | correct |
| 24.3 | Gram matrix, Schur test, duality, expansion by exact support; (24.1) | 7054-7105 | correct |
| 25.0 | Parameters; `eq:rotation-model-1` holds; H_*, log M_1 >= L^{1-2 rho}, d = R^{o(1)}; K nonreal | 7110-7132 | correct given `thm:heights` |
| 25.1a | log D_K <= H_*^2; \|S_0\| <= H_*^3; off S_0 the d embeddings reduce to d distinct residue maps, separated by wide ratios | 7136-7154 | correct |
| 25.1b | Transfer from parameter boxes to segments; items 1-3; lists of log size o(R^{0.09}), R^{0.13}, R^{1.03}; archimedean bins and unit count | 7156-7212 | correct |
| 25.2a | `thm:characters` with b_* = ceil(dW^5), lambda = R^{0.07}, s = 0; (25.2); discards | 7216-7238 | correct |
| 25.2b | (25.3): q_b > Y forces k_g <= e^{2R^{0.09}}; such comparisons are O(n^3 R^{0.09}) | 7240-7251 | correct |
| 25.2c | Final step: in a list of <= exp(R^{1.1}) rotations, heights > R^2 cost o(omega n^3 R^{-100}); list at p <= R^J | 7253-7264 | correct given `eq:rotation-model-4` |
| 25.3 | Large discriminant (log D_K >= R^{0.8}): omega = 1; denominator off S is a good squarefree product of <= b_* eligible ideals with Q(u) <= Y; `thm:discriminant-3` for log Q >= R; <= exp(R^{1.1}) other rotations | 7268-7298 | correct |
| 25.4a | (25.4): mu <= log(X/R) + O(1), omega = (1+o(1))e^{-mu/2}, omega sqrt L >> R^{1/2} | 7302-7316 | correct |
| 25.4b | Passing proportion omega + O_C(L^{-C}) on rectangles of masses >= e^{-R^{0.32}}; (25.5); `eq:rotation-model-2` | 7318-7352 | correct |
| 25.5a | Marking for p > Y: O(n^2 L^{-0.249}) marked; Hoelder: expected marked passing area o(omega) | 7356-7380 | correct |
| 25.5b | (25.6): sum over e^X < p <= Y of E[1_pass J_p] <= omega(eta W + o(W)) | 7382-7437 | correct; remark R2 |
| 25.6 | >> omega n^2 retained; <= D(P) R^{0.04} colours fixing all orders off S_0 above log p > R; <= exp(R^{1.1}) ratios; Assertion B with parameter R^{20} = L^{delta/5} | 7441-7469 | correct; remarks R3, R4 |

## 2. Remarks and one-line repairs

- **R1 (l. 6866).** Lemma `thm:discriminant-3` is only true in the regime announced in the paragraph before
  it (R large, d = R^{o(1)}, R^{0.8} <= H <= exp(R^{0.01}), tau an involution with fixed field F). The
  lemma should say so. Both applications (l. 7287, 8647) state and meet these conditions.
- **R2 (l. 7411).** The diagonal error (1+d)^{3b} dY/n is o(omega) because Y/n <= exp(L^rho - 20 r R^{0.07})
  <= exp(-19 R^{0.07}). The manuscript's displayed range "n e^{-R^{0.09}} < Y < n" (l. 7222) alone would not
  give it; the definition of Y does.
- **R3 (l. 7446-7456).** "Its unordered pair under tau" and "orders at fixed places" silently use: off S_0
  (so p unramified) a degree-one prime q has tau q != q, since a tau-fixed prime lies over an inert prime of
  F and has even degree. Hence every degree-one prime at these p is in an exchanged pair, and tau-fixed
  primes are among the excluded degree >= 2 hits. True, one sentence missing.
- **R4 (l. 7464).** In the small-discriminant case the retained collection misses about a tenth of the
  passing pairs, so only the weak conclusion of Prop. `thm:rotation-model` (>> n points) is available from
  its **statement**. That is all Assertion B needs. The campaign's B' with c_0 = 0.9 is not a quotation of
  the proposition; it needs the re-derivation inside §22.6 (see §6).
- Smaller points, all fine: in Lemma 23.2 the O(d log 2d) must absorb (3 sqrt d)^{d-1} (it does); in Lemma
  24 the family in (24.2) may be infinite but only finitely many b have r_b <= Y (then b divides a nonzero
  difference of B_3), and Y < n is automatic from |B| <= e^{4 kappa} n.

## 3. What I recomputed (short record)

**23.1.** Only -zeta_K'/zeta_K(s) <= 1/(s-1) + (1/2) log D_K + O(d) for real 1 < s <= 2 is used (zeros
contribute with the right sign; gamma terms bounded per embedding). s = 1 + 1/V gives sum_{log Np <= V}
log Np/Np <= e(V + (1/2) log D_K + O(d)) << _c V. Integration over [1+1/B, 1+1/A] gives
sum_p (Np^{-1-1/B} - Np^{-1-1/A}) <= log(B/A) + (1/A)((1/2) log D_K + O(d)); all terms are >= 0 since
B >= A; replacement of the weight by 1 on (A, B] costs y/B + e^{-y/A}, both O_c(1) in sum.
Numerics (T1): for ten cyclotomic fields, primes to 2*10^7, the excess over log(B/A) is <= 0.05 at c = 1,
<= 0.39 at c = 0.1, with no growth in d.

**23.2.** z = 1+u; (z) = b (a O_K) c with N_K c = Q(u) (reciprocity v_{tau p}(u) = -v_p(u)); b fixed up to
2^l parities; prod_rho B_rho = N_F a (N b Q)^{1/2}; Minkowski needs prod r_rho >= (2/pi)^{r_2} sqrt(D_F)/N a,
4^m is ample; new a integral with N a <= 4^m sqrt(D_F); B_rho <= 4(D_F N b Q)^{1/d}; Rankin count of a;
bins: m quantities, each <= log 4 + (log D_F + b)/d, sum >= 0; inside a bin log|sigma z| moves by <= 1 + b/2;
V in [e^{x+d(1+b)}, e^{x+b+d(1+b)}]; scaled covolume 2^{-r_2} e^{H/2}/V, separation V^{-1/d}; degenerate case
needs V^{1/d} >= e^{H/2}, given by x >= 10d(H+d^2+1); full case by Voronoi cells in a ball of radius
(d+1) sqrt d. Total as claimed. The proof never uses that tau is complex conjugation or that K is CM.
Toy (T7): in Q(i) the count in [x, x+1) is about 1.6 e^x, the predicted order.

**23.3.** Mass through one rational prime <= p^{-1} exp(R^{0.01}); a heavy bin (> e^{-2R^{0.5}}) gives
>= exp(k(x - 3R^{0.5})) ordered k-tuples without repeated large prime (each removal costs
<= k b_0 exp(R^{0.01} - R^{0.65})); fibre of the product map <= exp(k R^{0.66}); products lie in
log Q in [kx - kR^{0.67}, kx + k] with fixed data on S and archimedean windows of length k; Lemma 23.2 with
b = k(1 + R^{0.67}): d k R^{0.68} <= H R^{-0.32+o(1)} + R^{0.68+o(1)} = o(H) (cases k = 1 and k >= 2), so
<= exp(kx - kR^{0.67} - H/5): contradiction. R^C bins.

**24.** |B_j| >= |B|(3M^j)^{-r} (T5: no violation); M_1 >= M^3; cyclic quotients generated by beta_1;
class size <= n e^kappa/r_b; |2U mod b| <= e^{5 kappa} r_b; Cayley-graph step |MS| >= (M/3)|S| when MS is not
everything (T3: 0 violations in 22143 random tests); diagonal negligible as |B_3| >= Y e^{10 r lambda};
c_b(V,W) <= e^{kappa+s}/r_b. Clusters: |phi(v) - 1| <= O(r/M) e^{lambda/2} on B_1; uniqueness of the close
character per b; the event |chi(v-w) - 1| <= eps has probability <= (1 + eps q_a)(1+o(1))/q_a. Gram entries
|F_B|^4; Schur with weights q^{-1/2}; Parseval on O_K/b gives sum_psi |F_B(chi psi-bar)|^2 <= q_b c_b(B);
sum of 1/q_b <= d^b(1 + log Y); |P - 8U| <= e^{17 kappa} n; duality with g = 1; expansion by exact support.
Toy (T6): for rank-2 progressions in Z[i], sum over split p <= Y of |c_p - 1/p| is 6e-4..1e-3 at Y = n/10
and only 0.02-0.07 at Y = n: the lemma's range "up to nearly n" is the natural one.

**25.** Every numerical exponent was recomputed with L^rho <= R^{10^{-9}}, d <= 200 W^2, H_*^3 = exp(6 L^rho):
item 1 (cost d H_*^3 (e^{-R^{0.025}} + e^{-R^{0.05}}), then 2(O(d log L))^{b_1}/b_1!), item 2, item 3
(two residue maps vanish on v/beta_1 so p divides one of <= d^2 norms of log size O(d! H_*)); (25.3) in all
four cases (good/bad, q <= Y / > Y) for products and for squares; the three hypotheses of Lemma 23.3 in §25.3
(H <= H_*^2 <= exp(R^{0.01}), b_* = R^{o(1)}, log Q <= L = R^{1/a}); denominators of norm < e^R number
<= e^{2R} zeta(2)^d; Bonferroni truncation at W^3 against mu <= W + O(1); Y' > e^{bX}; the three error terms
of §25.4; marking sum_l min(m_l, I_l/m_l) <= sqrt(D sum I_l); Hoelder exponent (T4: f'(0) = 0.1534 < 0.249);
monotonicity of elementary symmetric sums when > 3b primes are hit (T2: 0 violations in 20000 random tests,
negative part far below (1+d)^{3b} otherwise); monomials in U_p J_p have norm <= e^{bV_p} p <= Y and
<= b+1 <= b_* factors, each list once; Omega(V_p) << omega sqrt(XW^5/t_p); dyadic sum O(d omega X W^5/L);
2^{10 eta W} = R^{6.9e-5}.

External statements: the explicit-formula inequality is the standard Stark / Lagarias-Odlyzko lemma (true);
I could not open [kadiri] §2.1.2 or [sutherland] Thm 12.19 / Prop 12.27 from here, so the **numbering** is
unconfirmed by me (the first reader reports having confirmed both). Guth-Katz Prop. 2.5 is quoted correctly
(number of direct motions with k_g >= k is O(n^3/k^2)).

## 4. Comparison with the first reader (`P-audit-sec23-25.md`)

The first reader marks every item VERIFIED, "errors: none, gaps: none", 0.85 / 0.95. It raises **no specific
doubt**; its "three riskiest steps" are a ranking, not objections. My independent verdict on each:

| First reader's item | My finding |
|---|---|
| Riskiest 1: (25.6), truncated Bonferroni cut at V_p, negative part | confirmed correct; the monotonicity claim and the (1+d)^{3b} bound hold (also numerically); add R2 |
| Riskiest 2: (25.3) and its three uses | confirmed correct; all four good/bad x small/large cases closed, for products and squares |
| Riskiest 3: Lemma 23.3, product trick | confirmed correct, both k = 1 and k >= 2; add R1 |
| Claim (a): the "o" in Assertion B used only for persistence on (1-o(1))n subsets (l. 7120) | confirmed for §§23-25; D(P) enters only as D <= n/sqrt L (l. 7121, 7364, 7451 and the proposition) |
| Claim (b): first box on (0.9 - o(1))n points | confirmed as arithmetic **inside §22.6**, not from the proposition's statement (R4, §6) |
| Citations exist and say what is claimed | content confirmed as standard; numbering not re-checked by me |

Missed or not recorded by the first reader (all minor):
1. R1: Lemma 23.3 depends on the standing regime of the preceding paragraph.
2. R2: the diagonal term at l. 7411 needs Y/n <= exp(-19R^{0.07}), not only Y < n.
3. R3: tau q != q for unramified degree-one primes is used silently at l. 7446-7456.
4. The exact shape of the box at archimedean places and what it does **not** say (§5): radii are equal at
   c∘sigma and sigma, not at sigma∘tau and sigma; only the product is bounded; denominators are per point;
   the box field is the subfield E generated by the significant rotations.
5. A slip in its own text: "§25.1 (parameters lambda = L^{0.9}...)" in its §2; the parameters are
   lambda = R^{0.07} (§25.2, §25.5) and lambda' = R^{0.5} (§25.4). No consequence.
6. Later uses: l. 8647 (Section 32) applies Lemma 23.3 with H_1 <= T = R^{1/a} and log Q <= R^{105/a}; both
   inside the lemma's regime. l. 8133 uses Lemma 23.1 above log norm T^2 >= c(d + log D_K). Both fine.

## 5. What the box bounds at each archimedean place (precise statement)

Definition `def:box` (l. 151-165) and the construction in §22.7 (l. 6693-6728) agree. After a direct
similarity z -> (z - q)/gamma, with E the (conjugation-stable) box field, d = [E:Q], signature (r_1, r_2):

- **Every embedding, real and complex.** For each of the d embeddings sigma: E -> C and each point z of the
  subset, |sigma z| <= R_sigma. At a real place this is an interval, at a complex place a disc. No place is
  exempt. In §22.7 the radius is R_sigma = e^{2R^3} T_sigma, where T_sigma is the largest |sigma-component| on
  the compact convex set C in E tensor R (l. 6701, 6725).
- **Symmetry of radii.** R_sigma = R_{c∘sigma} (c = complex conjugation of C, l. 155). Nothing forces
  R_sigma = R_{sigma∘tau}; for a non-CM field these are different embeddings (possibly two real ones) and
  the construction gives no relation between their radii.
- **Only the product is bounded:** prod over all d embeddings of R_sigma <= n e^T N(a), that is
  prod_{v real} R_v * prod_{v complex} R_v^2 <= n e^T N(a). Individual radii can be very large or below 1.
  The region has volume 2^{r_1} pi^{r_2} prod R_sigma, at most (2 pi)^d n e^T / sqrt(D_E) times the covolume
  of a, with log D_E <= T.
- **Denominators.** Each z has its own integer 1 <= m_z <= e^T with m_z z in a. There is no bound e^T on a
  common denominator. (In the first box m_z = m_0 depends only on the offset pair, so at most
  exp(O(R^{0.01})) values occur, but the definition does not record this.)
- **Not included:** no lower bound on radii or on the number of lattice points, no statement that the points
  generate E, and "n" in the volume bound is the size of the set being boxed (l. 163, 7465).

So for the campaign's Theorem B2 on non-CM fields: boundedness of every conjugate of every point, at real
and complex places alike, is genuinely delivered, but only through a product bound; any step that needs
each R_sigma separately, or R_sigma = R_{sigma∘tau}, or one common denominator <= e^T, is not covered.

## 6. Consequences if the worst candidate gap were real

I located no gap, so this is conditional.

- **Assertion A** (§§2-8): untouched by §§23-25.
- **Assertion B** is proved exactly in §25. If Lemma 23.3 failed, the large-discriminant case
  (log D_K >= R^{0.8}) would be lost, in §25.3 and again in §32.2 for Assertion C. If (25.6) or the passing
  estimate of §25.4 failed, the small-discriminant case would be lost; that case contains the fields that
  matter for the campaign (bounded degree and discriminant, e.g. Q(i), Q(sqrt-3)), so B would be lost where
  it is needed. If Lemma 23.1 failed, the lower bound omega >> sqrt(R/X) would fail and with it both B (small
  discriminant) and the whole of Part IV, including Assertion D.
- **B'[c_1, c_0, delta]** (campaign): c_1 < 1 fixed is fine in §25 (D enters as D <= n/sqrt L only).
  c_0 = 0.9 - o(1) does not follow from Prop. `thm:rotation-model` as stated; it follows from §22.6 by the
  count: passing pairs outside the set E are at most (1/10 + o(1)) omega n^2 (Markov at l. 7442 plus
  M << R^{-0.075} omega n^2), E and its complement are unions of label rectangles, and the lower passing
  bound (1 - o(1)) omega ab holds on rectangles of masses >= e^{-R^{0.32}}; hence |E| >= (0.9 - o(1)) n^2 and
  the base point q has >= (0.9 - o(1)) n partners. I checked this arithmetic; it rests on §22.6, which is
  outside this segment. In the large-discriminant case the same count gives (1 - o(1)) n.
- **Assertion C**: uses Lemma 23.1 (throughout Part IV) and Lemma 23.3 (l. 8647), both inside their
  hypotheses; it does not use §24 or §25 (it has its own sieve, §26).

## 7. Probabilities

- §§23-25 correct as written: **0.85**. The residual is for an asymptotic "for large L" step whose
  uniformity I may have misjudged, mostly in §25.5.
- Correct or repairable without a new idea: **0.96**.
- Not covered by these numbers: `thm:heights`, §21.5, `eq:rotation-model-4` and Prop. `thm:rotation-model`,
  on which Assertion B depends equally.
