# R, phase 9: referee report on `paper/dense-subsets.tex` (Document 3)

Role: independent referee. 19 Dec 2026. Object: "Dense subsets of the square and triangular lattices determine
as many distances as discs" (43 pp after my edits). I read the whole text and rederived every proof from the
statements, before looking at the earlier audits. Scripts: `code/R/phase9/checks.py`, `eisenstein_checks.py`
(logs of the same names). Line numbers refer to the .tex after my edits.

## Summary

I found **no gap and no wrong statement in the proofs** of the results that the paper claims as proved, for
Z[i] and for Z[omega]. The two parts that had never been audited (LG(b) by the new route; Section 8) are
correct. I found one loose numerical statement (Remark 5.2(2)), missing attributions (the constants and the
disc asymptotic are due to Balaji et al. and Moree-Osburn), and several places where the status text was out
of date. All external theorems are used correctly as far as I can tell, but none could be checked against the
books; that is the main residual risk, with the fact that this is one reading by one agent.

## Verdict per statement

| Item | Verdict | Notes |
|---|---|---|
| Lemma 2.1 (reduction) | correct as written | l1-l-infinity duality; S_n real, sign handled |
| Lemma 2.2 (Halberstam-Richert consequence) | correct as written | Euler factors rechecked: 1+y/(p-1); (1-1/p)^{-1}-1/(2p) |
| Lemma 3.1 (local factors) | correct as written | inert p/(p+1), ramified 1/2, split density (v+1)(1-1/p) |
| Lemma 3.2 (two sets, one factor) | correct as written | rescaling to j=0 and the dichotomy are right |
| Theorem 3.3 (norm Kneser) | correct as written | layer cake + induction; h(s)>=tau iff s in N_1(A_tau - A_tau) |
| Prop. 3.5 (equality) | correct as written | (c): Teichmueller lift has norm 1; Z_2[sqrt-2] computation right |
| Lemma 3.7, Theorem 3.8 (archimedean) | correct as written | constant 4/pi sharp |
| Lemma 4.1, Lemma 4.4 (units) | correct as written | {1,eta}U is a group since eta^2 = conj(e)/e with pi_0^2 = p_0 e |
| Theorem 4.3(a) (local-global) | correct as written | orientation argument for pairs {g, g^-1} right |
| **Theorem 4.3(b)** (new route, unaudited) | **correct**; two clarifying clauses added | density of P_g >= 1/(2u_m) among rational primes in both cases g = g^-1 and g != g^-1; non-typical implies omega*_{P_g} <= 1; HR gives (log X)^{-1/(5u_m)} |
| **Lemma 4.6** (norms in residue classes; ramified bookkeeping unaudited) | **correct as written** | checked f | M', f not| M', p_0 not| M; nu_p(Z_p^x) = 1-1/p (split, ramified), 1-p^-2 (inert); induction on bad primes right |
| Theorem 4.3(d), Theorem 4.7 (periodic sets) | correct as written | |
| Table in 4.4, Example 4.9 | correct | all six mu_m values recomputed by hand; x^2+8y^2 genus argument right |
| Lemma 5.3 (window factorisation) | correct as written | |
| (5.5) Cauchy-Schwarz in the fibre | correct | total weight = #{n : n_1 in G} <= N(X) |
| (5.6) sieve majorant, (5.7) | correct | pointwise, no constants; E V_Q computed right |
| Lemma 5.5 (exceptional norms) | correct as written | numerical inequalities verified |
| **Theorem 5.1 (Theorem E)** | **correct as written** | order of parameters gamma -> (Q_1,K_1) -> (P_1,P_2) -> (Q,K) -> X_0 has no circularity; z = X^gamma <= Y^{2 gamma} for every m in G; diagonal b=0 gives 4/r_0; for b != 0, theta conj(b) off M(Q_1,K_1;Y) because N(q conj b) <= 4 m Q_1 and the definition of M does not require coprimality; uniform in theta |
| Lemma 5.4 (Lemma R) | correct as written | sieve dimension: g(p)=2/p-1/p^2 on a subset of split primes, kappa_0 = 2 with absolute K_0 for every Q (true dimension is 1; harmless). The sieve is over rational integers gcd(N(y),P_Q); no number-field sieve needed. Dirichlet, rows bound, spacing, dyadic sum, small-denominator main term, complete sum mu(q) prod 1/(N pi - 1) all rederived. \|J_1(x)\| <= x^{-1/2}: sup sqrt(x)\|J_1\| = 0.825 numerically |
| Remark 5.2(2) | **wrong number, fixed** | "about 1/2" is exactly 3/8 for 5 \|\| n (7/12 for 25 \|\| n) |
| Lemma 6.2, Prop. 6.3 (Prop. F) | correct as written | psi_xi trivial implies xi trivial; density 1/6 of P_xi; Fourier coefficient bound |
| Lemma 6.4, Prop. 6.5 (Prop. N) | correct as written | engulfing constant 9; compact exhaustion; null set of nu_p = 0 |
| **Theorem 1.1 for Z[i]** (Section 7) | **correct as written** | order F -> c_0 -> eps -> (Q,K) -> k -> j checked: c_0 depends on F only; k chosen after (Q,K); constants pi/16 < 1/4, pi/8 < 1/2; 2c_0 - c_0/4 - c_0/2 - c_0 > 0 |
| **Section 8, Z[omega]** (unaudited) | **correct**; one remark added | see below |
| Prop. 9.3 (sparse subsets, elementary) | correct as written | 6.465 < 6.5; min of bV(G)sqrt(log G)/4 on [26,1e7] is 0.10069 (at G=41) |
| Statement 9.1 (CM), Statement 10.1 (EF), Conj. 9.2 | not claimed; labels honest | not refereed here |

### Section 8 (Z[omega]) item by item

- Units of order 6: six factorisations z = xy, S_n = (1/6) sum S_{n1}, r(n) = r(n1) r(n2)/6, majorant 1/6,
  r(m) = 6 2^omega. Correct; identity checked numerically (300 cases, 1e-11).
- Dual lattice O* = (2/sqrt-3) O, minimal length and covolume 2/sqrt3, O-module: correct (checked).
  Major arcs with a in O*, q in O: O*-invariant. theta conj(y) well defined mod O*.
- Prime 3 = -lambda^2 ramified, 2 inert (Euler factors (1-1/3)^-1 and (1-1/4)^-1), split p = 1 mod 3, N pi >= 7,
  g(p) <= 13/49. Correct. In Lemma R neither 2 nor sqrt-3 is sifted; frequencies with those denominators give
  c_R = 0 (confirmed numerically) and are major for S_n, which is consistent because Q >= 4.
- Lemma R(i) constant 2 pi/sqrt3; diagonal term (2 pi/sqrt3)(1.1) = 3.9904 <= 4: correct, but tight.
- Rational approximation: |q| <= sqrt3 L, cells of diameter 2/L, |beta| <= 2/(L|q|). Correct. The paper's
  later use of "N(q) <= 2 Y^{1/4}, |beta| <= 2 Y^{-1/8}" becomes 3 Y^{1/4}, 3 Y^{-1/8}; harmless, now said.
- Type I: at most 4 rho lines; dist(psi, O*) <= 2 max(||<psi,1>||, ||<psi,omega>||) (I get exactly this from the
  dual basis, angle 60 degrees). Spacing with discs of diameter |q|/8: 2/(sqrt3|q|) - 1/(2|q|) >= 1/(2|q|). Correct.
- Small denominators: period l = N(q) since a conj(q) in O*; cell area (sqrt3/2) N(alpha) l^2; triviality on
  delta O iff conj(q) | delta. Correct; main-term ratios 1/6, 1/36, 1/12, 0, 0 reproduced to 4 digits.
- Prop. F: alpha = 1+3M+M omega has tan(arg) = sqrt3 M/(2+5M), never tan of a multiple of pi/6. Correct.
- Section 7 changes: normalisation sqrt3/2, |S| ~ (2 pi/sqrt3) delta_inf R^2, final constant
  4b/(2 pi/sqrt3) = 2 sqrt3 b/pi = 0.704498. Correct.
- Constants: b_{Z[i]} = 0.764224, b_{Z[omega]} = 0.638909 (Euler products to 1e7), c = 0.973040 and 0.704498.
- Local densities and nu_2, nu_3 for Z[omega] follow Section 3 (N(units) = 1+3Z_3). Correct.

## Changes made to the .tex

1. l.123-135 (Section 1.1): constants and disc asymptotic attributed to Balaji et al. (Sect. 4.3, Conj. 4.1) and
   Moree-Osburn; Erdos-Fishburn conjecture now quoted in the form k >= 7, with the note that the original was
   not consulted.
2. l.313-384 (Section 1.5 Status): rewritten. Separates "audits of the working notes" from "one referee pass
   over this text"; new explicit classification proved / proof draft not claimed / conditional / conjecture /
   computed; external-theorem bullet now says the sieve is applied to rational integers only and records the
   J_1 bound; novelty bullet no longer says "search in progress".
3. l.388-480 (Related work): placeholder replaced. Cites Balaji et al., Moree-Osburn, Croot-Mao-Pohoata-
   Sheffer-Yip (closest prior work, with the difference stated), Magyar, Bjorklund-Bulinski, Fish, Goswami-Liu,
   Skinner, Fainsilber-Kurlberg-Wennberg, Katai-Kornyei, Erdos-Hall, Kemnitz, Odoni (1975 module paper and
   JNT 10 (1978) 324-333, stated as not consulted); says for each source whether it was read; lists texts not
   opened; no novelty claim beyond "the search did not find".
4. l.1280-1283 (Remark 5.2(2)): "about 1/2" replaced by the exact value 3/8 for 5 || n, with the reason.
5. l.1057-1068 (proof of LG(b)): why the map is defined on the quotient by units; citation for the prime ideal
   theorem in ray classes (Hecke's theorem as quoted in Section 6, Lang Ch. XV); why non-typical implies
   omega* <= 1. l.1083 and l.1155: the two "not audited" remarks updated.
6. Section 8: opening caveat updated (l.~2150); remark on 3Y^{1/4}, 3Y^{-1/8} (l.2194); spacing computation
   written out (l.~2203); closing sentence (l.2240).
7. New appendix subsection "Checks made in the referee pass" (l.2631).
8. Bibliography: added balaji, bjorklund-bulinski, croot, fkw, fish, goswami-liu, kemnitz (data flagged as
   unverified), odoni-module, odoni-relative (both "Not consulted"), skinner. Only items with data in
   L-phase8-literature.md.

No statement was strengthened. No theorem had to be downgraded. Build: latexmk clean, no undefined references;
aux files removed.

## Remaining gaps and risks

- No human has read the proofs. My pass is one reading; the three earlier audits were of the notes.
- The seven other class-number-one fields, the CM statement and the general equality case remain unproved
  drafts, labelled so.
- Ineffectivity is real (compactness); nothing numerical can test the main theorem (eps ~ 0.23 at X = 1e7).
- Lemma 6.2(d), Prop. 6.5 rely on a Lebesgue differentiation theorem for the basis U_k on C x O-hat, proved in
  two lines via the engulfing property; standard but worth a careful human look.
- Lemma 4.6 uses Delange for (s-1)^{-1/2} g + h with g, h holomorphic on Re s >= 1; the square root of
  L(s,psi)L(s,psi chi) near the line needs the zero-free line, which is as stated.

## Unconfirmed citations (none could be opened; statements agree with my memory only)

- Iwaniec-Kowalski, Lemma 6.3 (fundamental lemma): number and wording match my memory.
- Hall-Tenenbaum, Divisors, Theorem 01 (Halberstam-Richert): matches my memory.
- Hecke 1920 / Lang ANT Ch. XV for Groessencharacter equidistribution and ray classes: standard; no theorem
  number given, none invented.
- Delange 1954; Tenenbaum [II.7] (paper cites the 1995 CUP edition; the literature journal lists the 2015 AMS
  edition; theorem number not given).
- Prachar 1953, Katai 1986, Shanks-Schmid 1966, Magyar 2008 pages: from memory in the paper.
- Kemnitz 1988: bibliographic data unverified; result known only via Avdeev-Lushina arXiv:2407.08121.
- Odoni 1975, 1978: records only; not read.
- "b_8/b_2 = 1/2 in Moree-Osburn's table": verified numerically by an earlier audit, not located by me in the source.
- Croot et al. arXiv:2606.17487: the literature journal read only a summary of the first part.

## Subjective probabilities

- (a) Z[i] Main Theorem is true: 93%.
- (b) its written proof is complete and correct as it stands (given the external theorems): 82%.
- (c) Z[omega]: true 92%; written proof (list of changes) complete and correct: 77%.
