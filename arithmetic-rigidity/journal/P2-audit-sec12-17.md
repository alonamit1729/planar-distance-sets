# Referee audit P2: second independent reading of Sections 12-17 (TeX lines 4081-5469)

Object: Price / GPT-6.3 Astra, Hexagon 2612.03581v1, `/tmp/price/src/89-proof.tex` (line numbers = that file).
Written 19 Dec 2026 by a second referee sub-session. Sections (TeX numbering): §12 `sec:residues`,
§13 `sec:normalization`, §14 `sec:symmetries`, §15 `sec:large-classes`, §16 `sec:large-orders`,
§17 `sec:small-classes`; hand-over to §18.2 (lines 5549-5588) and to §29 (lines 8295-8381).
I read the segment line by line and fixed every verdict below **before** opening `P-audit-sec12-17.md`;
the comparison is §4. Inputs read as statements only (their proofs belong to other segments):
§2 (`eq:incidences-1,-6,-8,-9`), §5 (`eq:addition-1..5`), §9/§10 (`eq:two-motions-7`, Prop. `thm:spread`,
§10.9), §11 (hypotheses `sub:local-1`, Prop. `thm:local`, `eq:local-3,-6,-7`).

Status: COMPLETE.

## 0. Headline

- **No error and no gap found in §§12-17.** I re-derived every numbered display of the segment, every exponent
  comparison, and the quantifier order of every constant (C_0(C), A(C), D_*, D', C=10^7, B=10^8, b, A(b), b_2, eta,
  a, b_0, C_*, C_1, F_1, D). Each proposition delivers exactly what §18.2 and §29 use.
- Two one-line wording repairs (R1, R2 in §2); neither changes an estimate.
- The three external theorems cited inside the segment were checked against the arXiv texts and say what is used.
- Attempts at counterexamples (two-cluster sets at a huge prime, lattices with a large ramified prime, index-p
  sublattices, product sets in the finite-field lemma) all fail for the right reason: the configuration violates the
  rectangle bound, or a hypothesis of Lemma 14. One of them shows a hypothesis of Lemma 14 is sharp (§3).
- Probabilities, conditional on the cited statements of §§2, 5, 9-11: **segment correct as written 0.83; correct
  or repairable without a new idea 0.94.**

## 1. Table of verdicts

| # | Statement | TeX lines | Verdict |
|---|---|---|---|
| 12.a | Prop. `thm:residues`, large characteristics: a setting-2 rectangle system (<= S^C rectangles, area >= S^-0.002, first sides of constant first residue) forces p <= S^{A(C)} | 4086-4158 | correct (given §11) |
| 12.1 | `eq:residues-2`: N children at zero parent in pi_+ B give \|pi_+X\|/\|pi_-X\| >= N S^{-O_C(1)}; same with B+sB | 4120-4133 | correct |
| 12.1' | `eq:residues-3`: comparisons at a prescribed first-residue multiplier <= n^3 L (S^{O(1)}/sqrt N + K_0^{-1/4}) | 4135-4148 | correct (given `eq:local-3`) |
| 12.b | Joint test `eq:residues-1`, with C_0(C) independent of B and of the list length | 4090-4100, 4160-4241 | correct (given `eq:local-6,-7`) |
| 12.2 | Product of the V_i attained (CRT on long coefficients); s_i=(v_i,v_i^{-1}); preserved 1-dim V_i iff v_i=±1; `eq:residues-4` | 4162-4201 | correct |
| 12.3 | Collision argument, `eq:residues-5`, r_J >= q_J S^{-O(1)} | 4205-4241 | correct |
| 13.0 | `eq:normalization-1` | 4273-4281 | correct |
| 13.1 | One ball per place and coordinate: exterior < n S^-0.001, heavy children < n S^-0.001; `eq:normalization-2` | 4285-4319 | correct |
| 13.2 | Ordered removal of non-integral points, loss < n S^-0.0003 (length sets of different groups disjoint; three alternatives) | 4323-4388 | correct |
| 13.3 | Ordered removal of heavy first residues, loss < n S^-0.0003; Prop. `thm:normalization` | 4392-4425 | correct |
| 14 | Lemma `thm:symmetries` (affine correlations on products of finite fields of distinct characteristics) | 4443-4763 | correct, wording repair R1 |
| 14.1 | \|V_i\| = P^{o(1)}; `eq:symmetries-3`; `eq:symmetries-4` | 4482-4534 | correct |
| 14.2 | Growth S_j, sizes <= r^2 P^{o(1)}, diagonal choice of h, Tao's Thm 5.4, `eq:symmetries-5` | 4538-4589 | correct (R1) |
| 14.3 | Commutator bound off I; `eq:symmetries-6`; pivot growth; no ring map E_j -> E_i; pure translations D_i; E_i = F_{p_i} | 4593-4683 | correct |
| 14.4 | Fourier count on V-cosets, `eq:symmetries-7,-8`, triple count | 4687-4762 | correct |
| 15.P | Prop. `thm:large-classes` (box range and unrestricted range, `eq:large-classes-1,-1a`) | 4804-4830 | correct (given §§9-14) |
| 15.1 | `eq:large-classes-2,-3,-4,-5` | 4836-4920 | correct |
| 15.2a | Test 1: <= 2 r S^40000 reduced maps (Stevens-de Zeeuw Thm 4) | 4924-4930 | correct |
| 15.2b | Test 3: O(r^{4/3} S^16000) maps preserving XY (MPPRS Thm 4, last sentence) | 4932-4950 | correct |
| 15.2c | Test 2: minimal projection I, `eq:large-classes-6`, Lemma 14 for I=[m] and for rescaled arrays on proper I; sequence argument A -> infinity | 4952-4992 | correct (A(b) ineffective; see R2) |
| 15.3 | Removal rules; `eq:large-classes-7` | 5003-5070 | correct |
| 15.4 | Stopping rules, both ranges | 5074-5094 | correct (given §10.9) |
| 16.0 | Double agreements; binomial moment `eq:large-orders-1` | 5099-5133 | correct |
| 16.P | Prop. `thm:large-orders`: <= exp(L^theta) order vectors per squared length off O(n^2 L^{-c}) segments | 5137-5198 | correct (given §10.9, §15) |
| 17.1 | No b_2-fold inside/outside rectangle; <= S^{3 eta} bad primes; `eq:small-classes-2` | 5231-5297 | correct |
| 17.2 | Comparison bound at a prescribed outlier list (`eq:small-classes-3`) | 5301-5331 | correct |
| 17.3 | <= b_0 = 400a outliers per point off O(n S^-beta) points | 5335-5377 | correct |
| 17.4 | `eq:small-classes-1` (joint classes with outlier symbols), D independent of b | 5381-5447 | correct |
| 17.5 | `eq:small-classes-6` and the count S^{gamma/3} + 2 b_0 | 5452-5466 | correct |
| H18 | Hand-over to §18.2 (uses Prop. 16 with theta := gamma, §17 applied <= d times, §17.5) | 5551-5570 | consistent with what §§16-17 deliver |
| H29 | Hand-over to §29 (Prop. 17 per list; Prop. 15 box range; the two estimates at the head of §16) | 8297-8340 | consistent; box-range hypotheses verified at 8334-8335 |

## 2. Notes on the reading

Only points where I had to work, or where the text needs a fixed reading.

**§12.** (i) All long generators and all of H_0 have zero parent at the chosen parent depths in every coordinate,
so child digits give a homomorphism from the group they generate to a product of elementary abelian p_i-groups;
the image is the product of its projections because the p_i are distinct, and coefficients in [-M_j, M_j] with
M_j >= prod p_i hit all residues. This is the only place the definition M = product of **all** primes is needed.
(ii) Both coordinates sit at the **same** place v (z and conj z in K_v), so the two multipliers are u and u^{-1} in
one residue field and "v_i^2 = 1" is literal. With z at v and z at tau(v) it would be false (example: Z[i], p=5,
u=(3+2i)/(3-2i) has residues 2 and 3); the text's convention avoids this. (iii) In `eq:local-3` the partition uses
child digits at depth m, and a unit G acts on them through its first residue, so "first-residue multiplier" is the
right datum. (iv) C_0(C): b enters only through 2^b, 4^b <= S and through H-scale quantities; B only through
k log(5M) = o(H). So §17.1 may choose b_2 after C_0(40).

**§13.** The product of the two normalized differences at a place equals a fixed scalar times the squared length;
this is used three times (disjoint length sets in 13.2, unit target differences in 13.3, and later `eq:small-classes-4`)
and is correct in all three because both coordinates are at one place and the normalization is common to all
retained points. In 13.2 alternative 2 the partition is by the coset of x modulo O in the chosen non-integral
coordinate; the swapped motion fixes that coset because y' is integral and the slope is a unit. In 13.3 a class
of mass > S^-B among current points is a heavy child (B < D_*), hence disjoint from V_i; this gives both
"no removal exceeds 4 n S^-0.001" and automatic separation.

**§14.** Checked in detail: the expansion behind `eq:symmetries-4` (the sum over direction choices for a set I equals
q_I^{-1} sum_{D subset I} P^{o(1)[D != I]} M_{D^c}(g); every term is <= (10^{-2m}+o(1)) M(g), and there are
< 2^m sets I); the size bound |S_j| <= r^2 P^{o(1)}; the diagonal choice of h(P); the commutator
(u-1)d-(v-1)c; both branches of the pivot argument; the ring-homomorphism trick (needs distinct characteristics
and that **every** element of E_j has a bounded expression); |D_i| <= p_i P^{o(1)} from the fibre bound for |f|;
Minkowski + Parseval for `eq:symmetries-8`; the exceptional input at i not in I is one fixed value, independent of g.
- **R1 (wording).** Line 4577 says H contains the identity. Tao's Definition 3.8 (symmetric, H.H in X.H) does not
  say so. Nothing breaks: 1 is in H^2, so H^2 is in H^4 and H^2 ∩ N is in T; or replace H by H ∪ {1}.
- The hypothesis r >= P^0.8 is not used. The hypothesis M(g) >= eta r with eta = P^{-o(1)} is essential (§3, test 4).

**§15.** Reciprocal multipliers hold for reversing motions too (a_Z u / a_Y and a_Y conj(u) / a_Z). `eq:large-classes-4`:
(k S^-1004)^2 <= 2 k^2 S^1000 m / sqrt(r_1 r_2) gives m >= S^-4000 sqrt(r_1 r_2), then m <= min(r_1,r_2) gives
min/max >= S^-8000. `eq:large-classes-5`: the four terms come from the point-line bound with sum N_rho << n^3/k^2.
Test 1: r N <= 4 p^2 S^{42000-2C} << p^2. Test 3: the set has < p^{4/3} points, isotropic bases cannot occur at
nonzero legs, and a pair of nonzero distance with its image fixes (v, t_1, t_2). Test 2: all four bounds of
`eq:symmetries-1` hold for 1_D, 1_E with size parameter r, and for a_I/q_{I^c} with r' = r/q_{I^c} = q_I R^{o(1)}
(including |I| = 1, where the complementary marginal is the total mass r' ); minimality of I gives the
proper-projection condition with 10^{-2m} <= 10^{-2|I|}.
- **R2 (reading).** "For sufficiently large A and then sufficiently large S" (line 4953) must be read as: there is
  A_0(b) such that for each A >= A_0 there is S_0(A, b). The contradiction sequence then has A_k -> infinity and
  S_k -> infinity with R_k >= S_k^{A_k}, which is what makes S^{O_b(1)} = R^{o(1)} and eta = R^{-o(1)}. The
  statement is monotone in A, so this is legitimate; A(b) is ineffective.
- `eq:large-classes-7`: (sum e_j)^2 <= 2 sum e_j f_j holds because matches counted in e_{j'}, j' >= j, have both
  ends in the current set before removal j. Costs are per **group**, never per test, so the unbounded number of
  tests in the unrestricted range is harmless (<= S^100 first-rule groups; second-rule groups summed with
  sum alpha <= 1; singletons J_*/K_*).

**§16.** The allocation count is complete: a selected motion is unit at every inactive place (orders copied from
the reference segment, whatever they are), and at active places it can be nonunit only at hit places; on intervals
starting below n^{1/(2b)} the hits number O(W L^{3 zeta}) after the moment exclusion, on later intervals the nonunit
places number O_b(W L^zeta) because b forced residues with product > sqrt n would give l_g <= sqrt n L^C.
Double agreements are excluded only at active places, which is where the two-allocation claim is used.

**§17.** Intersections of the per-prime rectangles keep the inside/outside properties, so the binomial-convexity
step is valid; 2 eta b_2 < 1/2000 leaves room for the constant. In 17.4 each of x, x', y' is an outlier at <= b_0
primes, so q/q_J <= S^{3 b_0 A} <= S^{C_1}; the exponents close: F_1 + C_1 - D = -100 and
(C_1 + C_* - F_1)/4 = -(3 C_1 + 100)/4.

**Hand-over (5551-5570).** Prop. 16 gives normalized orders (a_v, b_v) at the listed places over p > L^A; b_v is
the order of the conjugate difference, so listing the places where some difference **or its conjugate** has nonzero
order is exactly right, and returning to original orders is a fixed shift. §17 with one place per prime and both
coordinates, applied <= d times, covers every place over L^eps <= p <= L^A; exceptional positions per application
are S^{gamma/3} (agreements) + 2 b_0 (outliers of the two endpoints) + S^{3 eta} (bad primes), and 3 eta < gamma/3.
The constant D of §17 does not depend on b, so b can be chosen after it. No circularity among gamma, b, A.

## 3. Counterexample attempts and numerics

Code: `code/R/phase20b/p2_checks.py` (log `p2_checks.log`), `code/R/phase20b/p2_ramified.py` (log `p2_ramified.log`).

1. **Two clusters at a huge prime** (against 12.a and 13.1): P = G ∪ (G + 1/pi), G a Gaussian grid, N(pi) = p.
   After scaling by pi this is a setting-2 rectangle of area 1/4 at a place over p of any size. It is not a
   counterexample: cross distances are N(1 + pi w)/p, which is **not** confined to a residue class mod p (the
   conjugate factor is free), so they are essentially distinct, D(P) ≈ 2n and the rectangle has ≈ 4 n^3
   comparisons < n^3 L^0.4. (My first computation wrongly put the norms in the class 1 mod p; corrected by hand.)
2. **Ramified place** (against property 2 of Prop. 15, joint class of both coordinates <= 1/(p S^100)): at a place
   with tau(v) = v and residue degree 1 over K ∩ R, z and conj z have the same residue, so a box in Z[sqrt(-p_0)]
   has joint classes of mass 1/p_0. Not a counterexample: such a lattice has Q(P) ≈ n^3 (c + L/sqrt p_0) comparisons,
   below n^3 L S^-0.6 once p_0 > S^1.2, so the rectangle bound fails. Inside the proof the case is consistent: all
   motions are units congruent to ±1 there, Test 3 counts O(r) maps, rule 1 removes everything, and
   `eq:large-classes-7` then contradicts the rectangle bound. `p2_ramified.py` shows the trend on small boxes
   (D sqrt L / n rises from 1.16 at N=1 to 2.9 at N=401; Q/(n^3 L) falls from 0.57 to 0.19); sizes are too small
   for the asymptotic N^-1/2 law, so this is an illustration, not evidence. The same applies to Z + p Z i in Z[i].
3. **Finite-field pieces of §14-15** (`p2_checks.py`, all pass): pivot growth step in F_p and F_{p^2}, p = 7, 11, 13
   (both branches); ||E_V E_W a||^2 <= p^-2 ||a_marg||^2, the off-diagonal sum over directions, and the
   eigenvalue 1 - #{selected directions on which the character is trivial} in F_25; for the form XY over F_13,
   no isosceles triple with nonzero legs has isotropic base, and a nonisotropic pair with its image fixes the map.
4. **Lemma 14 needs near-full correlation.** m = 2, D = D_1 × D_2 with D_i an interval of length P in F_{p_i},
   p_i ≈ P^1.1, r = P^2. All of `eq:symmetries-1` holds, and the proper-projection condition holds for every g
   whose factors are 10^4 times above random. The number of such g is ≈ (p_i^3/|D_i|^2)^2 = P^2.6 >> r P^{o(1)}
   (slopes alpha/beta of height up to P^0.1). So the conclusion fails without M(g) >= r P^{-o(1)}. The manuscript
   has this hypothesis and §15 supplies it (m_rho >= r S^-8000 with S^{O(1)} = R^{o(1)}), so there is no gap, but
   it is the reason Test 2 forces A -> infinity. The m = 1 counts in the log show the same effect at small size.

External theorems (read on arXiv via alphaXiv, 19 Dec 2026):
- Stevens-de Zeeuw, arXiv:1609.06284, Theorem 4: |A| = a <= b = |B|, a b^2 <= n^3, a n << p^2 (any field of
  characteristic p) gives I(A×B, L) << a^{3/4} b^{1/2} n^{3/4} + n. Used with a = b = ⌈r⌉, n = N. Matches.
- Murphy-Petridis-Pham-Rudnev-Stevens, arXiv:2003.00510, Theorem 4, last sentence: T*(A) << |A|^{7/3} for A in F^2
  with |A| < char(F)^{4/3}; their (12) adds |A|^2 for the degenerate triples. Matches "O(r^{7/3} + r^2)"; the proof
  there passes to the algebraic closure, so the change from XY to x^2 + y^2 is allowed (p odd).
- Tao, arXiv:math/0601431, Theorem 5.4 (ii) => (iv): a dense E in A×B with small partial product set gives a
  K^{O(1)}-approximate group H and x, y with A ∩ xH, B ∩ Hy large; H^n in X^{n-1} H. Matches the use with
  A = S_j^{-1}, B = S_j, S_j symmetric. (See R1.)

Not confirmed by me (outside the segment): the proofs of `eq:incidences-8,-9`, `eq:addition-4,-5`, Prop. `thm:local`
with `eq:local-3,-6,-7`, `eq:two-motions-7`, Prop. `thm:spread` and §10.9.

## 4. Comparison with the first reader (`P-audit-sec12-17.md`)

The first reader marks every step VERIFIED and gives 0.80 / 0.92. It raises no located gap. Its doubts:

| First reader's point | My finding |
|---|---|
| MPPRS "last assertion" marked PLAUSIBLE in the text, then confirmed in its §8 | **Confirmed** independently from the arXiv text; also that isotropic bases cannot occur for the form XY at nonzero legs (checked by hand and by brute force over F_13). |
| Tao Thm 5.4 "given the citation" | **Confirmed**; one wording point the first reader missed (R1: identity element). |
| Riskiest 1: Test 2 -> Lemma 14, rescaled arrays, two accuracies | **Resolved.** I re-derived the four hypotheses for both cases (including \|I\| = 1), the scaling of correlations by q_{I^c}^{-2}, and the two accuracies (loss m r P^{-eps/3+o(eps)} against threshold r P^{-eps/h}). |
| Riskiest 2: ordered removal in §15.3-15.4 and §16, groups of unbounded size, hand-off to §10.9 | **Resolved within the segment** (argument in §2 above); the input `eq:two-motions-7` remains another segment's business. |
| Riskiest 3: §12.2-12.3 depends on §11.5 exactly as stated | **Confirmed** as a dependency, not a gap: `eq:residues-4,-5` use `eq:local-7` and the first-residue comparability of X_rho and X_rho' exactly in the stated form. |
| Minor 1: line 4507 wording | The manuscript's sentence is correct as written (norm <= 1 unless the character is trivial on >= 2 selected directions). No repair needed. |
| Minor 6: A(b) ineffective | **Confirmed** (R2). |
| Claim: nothing needs D sqrt L / n -> 0 or c_1 < 1 | **Confirmed.** D enters through the rectangle bound, through Cauchy-Schwarz at 5087 (margin L^0.32) and through the number of lengths at 5186-5189. |

Missed by the first reader (none is a gap):
1. R1, the identity element in Tao's approximate group.
2. The hypothesis M(g) >= eta r of Lemma 14 is sharp (§3, test 4). Its "bound is sharp" remark tested only boxes
   with near-full correlation.
3. The same-place convention for z and conj z is what makes s_i = (v_i, v_i^{-1}) and the XY-invariance literal;
   with the pair (v, tau v) both would fail. Worth a sentence in any write-up.
4. The ramified-place consistency check for the joint bound 1/(p S^100) (§3, test 2).
5. Its two-cluster sanity example says the cross differences are "≡ -1 mod p"; the correct reason they are distinct
   is the opposite (the norms are not confined to a class). The conclusion drawn is right.

## 5. Probabilities

Conditional on the cited statements of §§2, 5, 9-11:
- Segment correct as written (allowing R1, R2 as wording): **0.83**.
- Correct or repairable without a new idea: **0.94**.
- An error that invalidates one of Props. 12, 13, 15, 16, 17 as stated: **0.06**.

The residual risk is not at a located step. It is the length of two chains: Lemma 14 (320 lines, asymptotic
bookkeeping in two accuracies) and the removal scheme of §15.3 with its test × rule × unit/nonunit cases.

## 6. Consequences if the worst gap were real

The segment has no located gap, so this is conditional.

- **Assertion A** (degree <= 100 W^2) is proved in §§2-8 and does not use §§11-17. Unaffected in every case.
- **Worst case 1: Lemma 14 or Test 2 fails** (joint classes at several distinct primes). Property 2 of Prop. 15 is
  lost for lists of >= 2 primes, so `eq:large-orders-1` survives only for s = 1. That bounds the mean number of hit
  primes per interval by L^{C+zeta}, not L^{2 zeta}, and the allocation count per length becomes exp(L^{C+o(1)}).
  Prop. 16 fails, hence Prop. `thm:first-doubling` (|V-V| <= n exp(L^theta)) fails for the primes above L^A, and
  the route to the first box (**B, B'[c_1, c_0, delta]**) is cut at §18. In the box range the b-th moment used at
  8338-8375 is lost in the same way, so Prop. `thm:box-differences` and **C** are cut too. A repair would need a
  different proof that S^{gamma/3} hit primes per interval is typical.
- **Worst case 2: the joint test of §12 fails.** Then §17 (both `eq:small-classes-2` and the b_2 argument) fails,
  the primes in [S^eps, S^A] are uncontrolled, and both B' (through 5558-5570) and C (through 8297-8329) are cut.
  §13 and §15 use only the large-characteristic half of Prop. 12 and would survive.
- **Worst case 3: Prop. 13 fails** (no common integral coordinates with diffuse residues). §§15-16 lose their
  starting set P_0 and the bound r >= S^B; B' and C are both cut for the primes above S^A.
- **Test 3 alone failing** would lose only the double-agreement bound; allocations per hit place would no longer be
  two, but h_v + 1 <= L^{O(1)} values per position still give exp(O(W^2 L^{3 zeta})) if the orders are bounded by
  the lists of §18.1. So for B' this case looks repairable; for C the bound 8370 would need the same substitute.
- In all cases the constant in D(P) <= c_1 n / sqrt L plays no role: the segment serves B'[c_1, c_0, delta] for any
  fixed c_1 (inside this segment the margins would even allow a small power of L; the spread proposition of §10
is assumed as stated), and C for whatever rectangle bound §28 supplies.
