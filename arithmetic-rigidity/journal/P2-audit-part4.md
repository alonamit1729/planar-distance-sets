# P2: second, independent referee reading of Part IV (TeX Sections 26 to 32) of Price / GPT-6.3 Astra, Hexagon 2612.03581v1

Source: `/tmp/price/src/89-proof.tex` (8894 lines; untrusted download, read as data). Part IV = l. 7472-8786.
Written 19 Dec 2026. Order of work: (1) Part IV line by line; (2) the statements behind the campaign's (B'), (C_theta)
(Section 6 of `paper/quadratic-rigidity.tex`, l. 1631-2003), including the parts of TeX Sections 22 and 25 they rest on;
(3) only then `P-audit-part4.md` and `R-phase3-box-audit.md`.
Numeric checks: `code/R/phase20d/check_part4_constants.py` (run; output quoted in section 6).

Section numbers here are the TeX numbers with the Introduction as Section 1 (so `sec:box-sieve` = 26, ..., `sec:improvement` = 32;
`sec:rotation-model` = 22, `sec:first-box` = 25). The first-pass audit numbers the same sections 27 to 33.

Verdict words: **OK** = I re-derived the step from what is on the page; **OK-given** = follows from a statement proved
outside Part IV, whose form I checked against the place it is stated but whose proof I did not read; **imprecise** =
correct but a detail is left unsaid; **GAP** / **ERROR** = none found.

## 0. Summary

- **No error and no gap that needs a new idea found in Sections 26 to 32.** All explicit exponents and constants I could
  recompute are right (several with small margins, listed below).
- **Readings.** (C_theta) for every theta < 1: **confirmed**. (B') with c_0 = 0.9 - o(1): **confirmed** as a consequence of the
  proofs of Sections 22 and 25 as written (the manuscript itself states only ">>_delta n"). (B') for every fixed c_1 < 1:
  confirmed only at the level of the places where "o(n/sqrt L)" enters in Sections 21, 22, 25 (outside my segment).
- **Theorem B2 follows from (A), (B'), (C_theta) as claimed**, and with these readings covers every c < 0.9.
  **The headline constant 0.8757 = 0.9 x 0.9730 is unchanged.** 0.9 is the number 1 - 1/10 coming from the Markov cut
  "at most 10 eta W hits" (l. 7441-7444); it is a parameter of the proof, not a natural constant.
- The threshold T_theta (hence T_* in Theorem B2) is astronomically large: at least log T >= 3.5e12 from one inequality
  alone (2^{2/theta_sieve} <= R^{0.04}), so the "bounded degree" (log T_*)^3 is at least 4e37. Not an error.

## 1. Statements of Part IV, as I restate them

Standing: box of parameter T and degree d for P (Definition, l. 151-165), L = log 2n, tau = complex conjugation on K.

- **S26** (l. 7474-7744), hypotheses: box, d <= (log T)^3, T large, T^4 <= L^{1/2}; no hypothesis on D(P).
  (26.1) packing; (26.2) equidistribution of cosets of a.b, N b <= n^{10 eps0}, in the full box; (26.3) large-sieve
  inequality for <= n^{8 eps0} characters of modulus norm <= n^{4 eps0} on arbitrary subsets; Bonferroni polynomials
  L <= prod(1 - I_i) <= U on degree-one primes with Y < log p <= theta L, Y >= T^5, model means in [0.9, 1.1] Omega;
  Lemma `thm:box-sieve` (26.5); Cor. `thm:box-sieve-2` (26.6): omega >> min(1, sqrt(Y/L)) and passing pairs in A x B
  << omega (ab)^{0.95} n^2; Lemma `thm:box-sieve-3` (26.7) for extra congruences on small or higher-degree primes;
  Lemma `thm:box-sieve-4` (two passing edges).
- **S27** (l. 7746-7888), Prop. `thm:terminal`: T^112 <= L^{1/2} => D(P) >> n/(T^66 sqrt L); and if D <= n/sqrt L,
  omega <= T^170/sqrt L, log L - 341 log T <= mu <= log L + O(1).
- **S28** (l. 7890-8207), Prop. `thm:rectangles`: with D <= n/sqrt L, S = T^{10^8} <= L^{0.001}: any union of <= exp(T^200)
  disjoint rectangles with nonzero-segment area >= S^{-0.02} contains > n^3 L S^{-0.60} comparisons.
- **S29** (l. 8209-8274), Prop. `thm:box-degree`: d << log T.
- **S30** (l. 8276-8417), Prop. `thm:box-differences`: after deleting O_xi(n/(log T)^12) points, |V_1 - V_1| <= n exp(T^xi).
- **S31** (l. 8419-8582): on the relabelled set with T = 2 T_old: progression data (31.1), index bound (31.2), S_0,
  order lists (31.5), (31.6), exclusions, each costing O_C(omega n^2 T^{-C}) high-passing pairs.
- **S32** (l. 8584-8786): hypotheses of the strong form of Prop. `thm:rotation-model` at R = (2 T_old)^{1/10000};
  output: all but O(n R^{-0.03}) points in a box of parameter R^20 + 1 <= sqrt(T_old). Assertion C.

## 2. Verdict table (TeX lines)

### Section 26

| lines | step | verdict | what I checked |
|---|---|---|---|
| 7484-7494 | (26.1), n e^{-O(dT)} <= V <= n e^T | OK | scaled sup-norm balls of radius rho/2, rho = (NI/prod r)^{1/d}: count <= 2^d + 4^d prod r/NI. Lower bound on V from the most frequent denominator (needs n e^{-T} larger than e^{O(d log d)}: true). |
| 7497-7516 | (26.2) | OK | lambda_1 >= V'^{-1/d}; covol <= e^{T/2}/V'; Minkowski II gives lambda_d <= e^{O(T + d log d)} V'^{-1/d}; boundary layer d^2 lambda_d; need (1/2 - 10 eps0) L/d >> T + d log d, true. The consequences "n e^{T^2}/Q" (l. 7513-7516) hold with room. |
| 7520-7549 | (26.3) | OK | Gram entries of distinct characters in L^2(nu) are (O(n^{-1/(2d)}))^{4d}; row sums <= n^{8 eps0} C^{4d} n^{-2}; the domination sum_Z |F|^2 <= sum_{v in Z - supp nu} E_w |F(v+w)|^2 is right (for y in Z every w in supp nu contributes); <= n e^{T^2} translates; duality; Cauchy-Schwarz over <= e^T denominators. |
| 7553-7591 | polynomials | OK | U_j >= block product >= 0 (Bonferroni for independent Bernoulli(I_i)); telescoping for L; block sums of u_i bounded by `thm:discriminant` (needs lower end >= c(d + log D_K); Y >= T^5 suffices); k_j = 2(M+j) must grow with j because the number of blocks is unbounded: it does; level 2 theta L sum (k_j+1) 2^{-j} <= eps0 log n. |
| 7593-7605 | (26.4) | OK (not expanded term by term) | |
| 7609-7630 | Lemma (26.5) | OK | nonconstant coefficients << Omega e^{-0.9Y}; <= H^3 zeta(2)^d <= n^{4 eps0} characters; Cauchy-Schwarz with (26.3) costs e^{2T^2} against e^{-0.4Y}. |
| 7632-7648 | Cor. (26.6) | OK | chosen sides carry half of the reciprocal sum; (1 + 10t/Y)^{1/2} << e^{0.05 t}; the case Y' > theta L (empty list) is consistent because 1 << omega sqrt(L/Y). |
| 7652-7702 | Lemma (26.7) | OK | weight of one psi over all b: prod over allowed primes of (1 - 1/N p)^{-1} <= e^{O(d log 2Y)}; multiplicity e^{dT} from multiplication by m_y; <= n^{7 eps0} characters of modulus norm <= n^{2 eps0}: inside the range of (26.3). |
| 7706-7744 | two passing edges | OK | c_p(a,b) recomputed; sums of squares O(1/p^2) (prescribed nonzero sum) and O(1/p^3) (zero sum, not (0,0)); Markov. |

### Section 27

| lines | step | verdict | what I checked |
|---|---|---|---|
| 7766-7785 | reduction, (27.1), (27.2) | OK | 116 - 50 = 66; mu >= -2 log omega - o(1) >= log L - 340 log T - O(1). |
| 7789-7806 | |sigma v| >= R_sigma e^{-T^3} | OK | |
| 7808-7823 | small-prime log norm <= T^105 | OK | Rankin with exponent 1/X; e^{dT} labels from multiplication by m_x; (26.7) needs norms <= n^{eps0}: T^105 + dX << eps0 log n. |
| 7825-7829 | degree >= 2 hits | OK | |
| 7833-7847 | colours | OK, imprecise | <= 2/theta large-norm prime factors; h + 1 <= 2^h. Left unsaid: a degree-one prime with log p > X is either in an exchanged pair or tau-fixed (then its order is fixed by the length). |
| 7849-7858 | <= exp(T^108) multipliers | OK | |
| 7860-7887 | comparison count | OK | small k_g by (26.6) with A = B = domain; large k_g: omega' <= C T^6 omega, dyadic Guth-Katz over T^110 ranges (OK-given `eq:incidences-1`, l. 498). |

### Section 28

| lines | step | verdict | what I checked |
|---|---|---|---|
| 7921-7927 | (28.2) | OK | 341 + 900 = 1241 <= 1300. |
| 7939-7956 | (28.3), cut J < alpha mu_* | OK, small margin | lambda - h alpha - 1/2 = 1.876e-5 > 0; the saving is e^{-1.9e-5 mu_*} <= T^{-1.9e6} because log L >= 10^11 log T. |
| 7958-7967 | line cut | OK | exponent -0.17 + 1/2 - alpha log 2 = -0.0131, against rho^{-1} <= L^{0.00002}; uses that a line has <= D + 1 <= n/sqrt L + 1 points. |
| 7971-8006 | marks, (28.4), (28.5) | OK | recomputed the action on the pair of relative orders in both orientations; j tau(j) = 1 in both; exactly one of g, h is marked at a single hit. |
| 8010-8039 | domain box | OK | I = a_in b; (28.7); box conditions at parameter T_f for the k matched points (used only for labels and counts, as the text says; Section 26 needs no planar hypothesis). |
| 8043-8083 | (28.8) | OK | (Y_f/Y)^{3/4} = (1 + s_f/T^100)^{7.5}; T_f^8 <= log 2k and Y_f >= T_f^5 in the nontrivial case; sum over <= e^{2T^200} rectangle pairs against e^{-Y_f/2}. |
| 8087-8138 | (28.9) | OK | sum_u e^{-A(u)} per b; Euler product with a_p = a e^{10/p} on tested primes: -(1 - a) mu_*; OK-given `thm:discriminant` above log norm T^2. |
| 8142-8174 | (28.12), (28.13) | OK | Hölder exponents (5/4, 5); sum_{j <= L} (L/j)^{15/16} = O(L). |
| 8178-8195 | both multiplicities < n^{1/10} | OK-given Prop. `thm:two-motions-2` (l. 3183-3195) | its hypotheses hold with F = e^{T^2} + L^100, S = sqrt n, K = n^{1/10}; exponent 0.17 + 1.5 - 2 alpha log 2 = 0.98378 < 0.985. |
| 8197-8206 | conclusion | OK | eta >> S^{-0.205}. D enters linearly through Cauchy-Schwarz over lengths. |

### Section 29

| lines | step | verdict | what I checked |
|---|---|---|---|
| 8217-8234 | law with A = O(log T) | OK | A = 0.6 G log T + O(1); `eq:incidences-4` asks A = o(L^{0.15}); exclusion of short conjugates by Guth-Katz inside cells. |
| 8238-8273 | entropy, contradiction | OK-given Prop. `thm:graphs` (l. 1525) and the scale choice of `sub:degree-7` | I checked only that the cell mass exp(-d V_1 + O(T^2)) follows from (26.1) and that A + log V = O(log T) = o(r) is exactly the supposition d/log T -> infinity. The argument is by contradiction along a sequence: the constant in d << log T is not effective. |

### Section 30

| lines | step | verdict | what I checked |
|---|---|---|---|
| 8295-8329 | primes <= S^A | OK-given Prop. `thm:small-classes` (l. 5212), `eq:small-classes-6` (l. 5454) | hypotheses of `sub:local-1` (l. 3786-3806) are those delivered by Prop. `thm:rectangles` (exp(H^20) = exp(T^200)); f log p <= sqrt H; rectangles S^{O(A)} e^{O(sqrt H)} against e^{-X/2}. |
| 8333-8381 | S^A < p <= e^X | OK-given Prop. `thm:large-classes` box range (l. 4784-4818), start of Section 16 (l. 5097-5133) | counts <= exp(H^12), H^10 <= S; identification of normalized and box residues for log p > T^5 (scaling is a unit because no class contains U); ideals of norm <= e^{bdX} on primes with log p <= X are admissible in (26.7). |
| 8385-8416 | common neighbours | OK | |D| <= D(P) exp(T^{xi/10}) <= n omega exp(T^{xi/10}); degree bound; triples; |D_1| <= 2|D|^2/(c n omega^2); |V_1 - V_1| <= 2|D_1|^2/n. The proof gives (log T)^{-14}, the statement (log T)^{-12}. |

### Section 31

| lines | step | verdict | what I checked |
|---|---|---|---|
| 8421-8442 | relabelling, T = 2 T_old | OK | this is where the factor 2 of Assertion C is used (section 3 below). |
| 8446-8458 | (31.1) | OK-given `eq:addition-3` (l. 1808; Sanders) | kappa <= T^xi, kappa^6 log kappa <= T^{7 xi} <= T^{nu/100}. |
| 8460-8480 | (31.2) | OK | packing in dimension <= d - 1 needs L/d >> T^111 + drT. |
| 8482-8497 | S_0, surjectivity | OK | |S_0| <= exp(R^{0.01}) only for very large T. |
| 8499-8546 | orders above S_0 | OK, imprecise | "by the widths" covers p > M_i; transfer through matched label classes, sum sqrt(ab) <= 1. |
| 8548-8582 | orders outside S_0 | OK | b' X <= T^105; rows of (31.6): R^{1.005}, R^{0.105}, R^{0.005+o(1)}. |

### Section 32

| lines | step | verdict | what I checked |
|---|---|---|---|
| 8595-8621 | criterion (32.1) | OK-given `eq:rotation-model-4` (l. 6356) | sum_t k_g^2 <= n^2 |U cap u^{-1}U|; omega/omega_* << T^50 is a fixed power of R. |
| 8623-8658 | large discriminant | OK-given Lemma `thm:discriminant-3` (l. 6866) | its hypotheses: b' <= R^{0.005}, R <= log Q <= R^{105/a}, R^{0.8} <= H_1 <= T <= exp(R^{0.01}), tau != 1. |
| 8660-8732 | small discriminant | OK | Omega >> sqrt(R/X) needs R >= c(d + H_1); Gram bound on the representation space; the inequalities U U_1 and L U_1 - U(U_1 - L_1) are valid upper and lower bounds; result between 0.89 and 1.11 times omega_* on rectangles of masses >= e^{-R^{0.32}}. |
| 8734-8741 | <= exp(R^{1.1}) ratios | OK | |
| 8743-8771 | hypotheses of `thm:rotation-model` (strong form), output | OK as a checklist against l. 6268-6328; proof of that proposition read in part (see 3.2) | R^20 + 1 = (2T_old)^{0.002} + 1 <= sqrt(T_old); degree <= (log 2T_old)^{3/2} <= (log sqrt T_old)^3 (this is why Section 29 is needed). |
| 8773-8783 | delta_0 = 10^{-13} | OK | |
| 194-218 | Theorem from Assertions A to D | OK | |

### External theorems used through Part IV (not confirmed by me against the originals)

Guth-Katz Prop. 2.5 (number of motions with >= k matches is O(n^3/k^2)); Sanders, Bogolyubov-Ruzsa (rank O(log^6 K));
the explicit formula for Dedekind zeta functions (Kadiri) behind `thm:discriminant`; Szemerédi-Trotter; Minkowski's second
theorem; Plünnecke-Ruzsa. The forms used agree with what I know of these results; I did not open the sources.

## 3. The readings (B') and (C_theta)

Campaign formulation: `paper/quadratic-rigidity.tex` l. 1756-1778 (Hypothesis), l. 1934-1987 (readings).
The cited TeX lines (6224, 7120; 7441-7444; 8425-8433) are the right ones.

### 3.1 What the manuscript states

- Assertion A (l. 167-170): for large n, D(P) <= n/sqrt L (constant 1, no small constant) => field of degree <= 100 W^2.
- Assertion B (l. 171-176): along a sequence with D(P) = o(n/sqrt L), a subset of size >>_delta n in a box of parameter
  L^delta. No explicit proportion.
- Assertion C (l. 177-183): D(P) <= n/(2 sqrt L), box of parameter T <= L^{delta_0}, d <= (log T)^3, T above an absolute
  threshold => subset of size >= n(1 - C_0/(log T)^4) in a box of parameter sqrt T and degree <= (log sqrt T)^3.
- Inside the proofs of Part IV the hypothesis is always D(P) <= n/sqrt L for the current set: l. 7767, 7884, 7893, 7960,
  8199, 8396, 8433, and l. 6278 for Prop. `thm:rotation-model`. So for D(P) <= c n/sqrt(log 2n) with c up to 0.8757 the
  hypothesis of every proposition of Part IV holds as stated; no theorem of the manuscript needs a small constant except
  the statement of Assertion B ("o") and of Assertion C ("1/2").

### 3.2 (C_theta) for every theta < 1: CONFIRMED

The only passage to a subset with relabelling inside the proof of Assertion C is l. 8427-8433: P is replaced by V_1 of
Prop. `thm:box-differences`, losing O_xi(n/(log T)^12) points, and D(P) <= n/sqrt L is asserted for the new set. With
D(P) <= theta n/sqrt L this needs n'/sqrt(L') >= theta n/sqrt L, i.e. 1 - C_xi/(log T)^12 >= theta: true for
T >= T_theta. Sections 28 to 30 are applied before the relabelling and need D <= n/sqrt L for the old set, which holds.
After l. 8433 the remaining loss O(n R^{-0.03}) is the output and needs no distance hypothesis. C_0 does not depend on
theta; only the threshold does. The other features of (C[theta, delta_0, C_0, T_theta]) (range T_theta <= T <= L^{delta_0},
output degree) are those of the manuscript; l. 8781 says that no bound log L <= T^C is needed, which is what Theorem B2
uses when it descends to a bounded T_*.

Remark (not needed): every use of D <= n/sqrt L in Part IV has a margin that is a power of T or of R (the smallest:
the colour count D R^{0.04} at l. 8755 and R^{-0.075} at l. 6666), so the proof of Assertion C does not care about the
constant at all; the 1 comes from Assertion A.

Naming: the letter theta in Part IV of the manuscript (l. 7553-7591) is the sieve range (theta < eps0/10 = 10^{-7}), and
in Section 18 it is an exponent. Neither is the campaign's theta.

### 3.3 (B') with c_0 = 0.9 - o(1): CONFIRMED from the proofs as written

Chain (my own derivation, before reading the other audits):

1. Section 21 passes to (1 - o(1))n points (l. 6002-6003, 6222-6239) and Section 25 relabels (l. 7117-7121).
2. Large discriminant (l. 7268-7298): all pairs pass, omega = 1, o(n^2) segments are omitted: retained proportion
   1 - o(1).
3. Small discriminant: on products of masses >= e^{-R^{0.32}} the passing proportion is omega + O_C(L^{-C})
   (l. 7318-7319), so the constant C_0 of the first line of (22.2) is 1 + o(1) and the total number of passing pairs is
   (1 + o(1)) omega n^2. Not retained (l. 7441-7444): preliminary exclusions o(n^2 L^{-100}) = o(omega n^2); marked
   passing segments o(omega n^2) (l. 7372-7380); passing pairs with more than 10 eta W hits: by Markov and (25.6)
   (l. 7385-7386, total <= omega(eta W + o(W))), at most (1/10 + o(1)) omega n^2. Retained: >= (0.9 - o(1)) omega n^2.
4. In the proof of Prop. `thm:rotation-model`: retained segments outside the set E number M << omega n^2 R^{-0.075}
   (l. 6659-6667), so E contains >= (0.9 - o(1)) omega n^2 passing pairs. E is a union of products of parts; products
   with a small side carry a negligible number of passing pairs (l. 6675-6681), and on the others the passing count is
   <= (1 + o(1)) omega times the area. Hence |E| >= (0.9 - o(1)) n^2.
5. l. 6721-6728: for (p, q) in E the point (p - q)/gamma satisfies the box conditions with parameter R^20; fixing q with
   at least the average number of partners gives >= (0.9 - o(1)) n points in the box.

So the proportion is min(1, 0.9) - o(1) = 0.9 - o(1) of the relabelled set, hence of the original set. The uniform form
"for n >= n_1" follows from the sequence form by contradiction, for each c_0 < 0.9.

**Where 0.9 comes from:** it is 1 - 1/10, with 10 the constant in "at most 10 eta W hits" (l. 7442). It is a parameter.
It cannot be made smaller without loss, and it can be taken closer to 1: with K in place of 10 the only constraint is the
colour count 2^{K eta W} <= R^{0.04} (l. 7451), i.e. K eta log 2 <= 0.04 a; with the manuscript's eta = a/10^5 this is
K <= 5770, giving c_0 = 1 - 1/5770 - o(1) (the campaign's statement; arithmetic confirmed). I add that eta itself is a
free small parameter of Section 25 (I found no other constraint on it than eta > 0 fixed and rho < eta/10^4), so with
eta = a/10^N the same proof gives c_0 = 1 - 1/K for every K: c_0 can be any constant below 1. Both are modifications of
the text, not what is written.

### 3.4 (B') for every fixed c_1 < 1: confirmed only where I read

In Sections 21, 22, 25 the "o" of Assertion B is used at l. 6224 and l. 7120 (the hypothesis D <= n/sqrt L must survive
the passage to (1 - o(1))n points), and nowhere else that I saw: l. 6089, 6278, 6665, 7364, 7451 use D <= n/sqrt L with
constant 1. A fixed c_1 < 1 survives those passages. I did not read Sections 9 to 20 for this question.

### 3.5 Does Theorem B2 follow?

Yes. I re-derived the iteration (l. 1852-1887 of the campaign paper): with |P_0| >= c_0 n in a box of parameter L^delta,
T_0 = (log 2n'_0)^{delta_0/2}, T_i = T_0^{2^{-i}} down to the first T_j <= T_*, the losses sum to at most
(16/15) C_0/(log T_*)^4 <= s, and D(P_i) <= c n/sqrt L <= (c/(c_0(1-s))) n_i/sqrt(L_i) <= theta n_i/sqrt(L_i). The
manuscript's own iteration (l. 194-218) is the same with T_* replaced by B(n) -> infinity; the only new demands on the
manuscript are the two readings above. Steps 2 and 3 (field robustness, circumcentre lemma) do not involve the manuscript.

Consequences for constants:

| quantity | campaign | this reading |
|---|---|---|
| c_1 | any c_1 < 1 | same (3.4; c_1 = 1 not covered) |
| c_0 | 0.9 - o(1); 1 - 1/5770 with K = 5770 | same; additionally any c_0 < 1 if eta is also changed |
| theta | any theta < 1 | same |
| range of Theorem B2 | c < 0.9 | same |
| headline | 0.8757 = 0.9 x 0.9730 | **0.8757, unchanged** (0.9 x 0.97304 = 0.87574; with K = 5770: 0.97287) |

## 4. Comparison with the earlier audits (read after sections 1 to 3 were done)

- `P-audit-part4.md`: same verdict (no error, no nontrivial gap), same list of places where D(P) enters, same conclusion on
  (c). We agree on every exponent I recomputed (1.9e-5, -0.0131, 0.98378, 1241, T^116, the 2^{2/theta} colours). It marks
  l. 8295-8381 "plausible, interface verified"; I reach the same level there (hypotheses and exponents of the imported
  propositions match; their proofs, Sections 11 to 17, are outside Part IV). Its section numbers are shifted by one.
  Points only in mine: the check that the two bounds U U_1 and L U_1 - U(U_1 - L_1) are valid; the role of Section 29 for
  the output degree; the threshold size; the theta naming clash.
  Points only in the first pass: lattice sanity examples; existence check of the references.
- `R-phase3-box-audit.md`: (a), (c) confirmed and (b) re-derived there; I get the same three conclusions. For (b) my
  derivation is shorter (upper bound on passing pairs inside E instead of a lower bound on the complement) and agrees:
  0.9 - o(1), and K <= 5770. R rated (b) "plausible" because Section 22's proof was unread; I read l. 6623-6728 of that
  proof (the part that produces the proportion) and found the quantitative form correct, so I would now rate (b)
  "confirmed as a reading". I did not verify l. 6352-6621.
- No disagreement with either audit.

## 5. Probabilities (mine)

| statement | probability |
|---|---|
| Part IV (S26 to S32) correct as written, given the cited statements of Parts I to III | 0.78 |
| Part IV correct or repairable without a new idea | 0.93 |
| Assertion D alone (S26, S27) correct as written | 0.90 |
| reading (C_theta), every theta < 1, is what the proof gives | 0.97 |
| reading c_0 = 0.9 - o(1) is what the proofs of S22, S25 give | 0.93 |
| reading c_1 any constant < 1 (rests mostly on other readers) | 0.90 |
| Theorem B2 follows from (A), (B'), (C_theta) as stated | 0.98 |

These are about the logic of the text. They are not probabilities that the manuscript's theorem is true: Part IV rests on
Prop. `thm:graphs`, Prop. `thm:two-motions-2`, the residue propositions of Sections 11 to 17, Prop. `thm:rotation-model`
and Lemma `thm:discriminant-3`, none of which I verified.

Riskiest places in my reading: (1) l. 8295-8381, import of the residue propositions in the box range; (2) l. 8236-8273,
which I checked only as an application; (3) l. 7593-7605, the coefficient bound (26.4), read but not expanded.

## 6. Output of the numeric script

```
lambda - h*alpha - 1/2 = 1.8760403658779623e-05 (must be > 0)
line cut exponent: -0.013107854377172934
small-small exponent: 0.9837842912456541 (must be < 0.985)
mu* deficit exponent: 1241 <= 1300;  prefactor 650 <= 100000.0
eta exponent: 0.205 < 0.60
K max with eta = a/1e5: 5770.78 -> c0 = 1 - 1/5770 = 0.99983
headline, c0 = 0.9      : 0.875736
headline, c0 = 1-1/5770 : 0.972871
log T needed for 2^(2/theta) <= R^0.04: >= 3.47e+12 ; degree bound (log T)^3 >= 4.16e+37
```
