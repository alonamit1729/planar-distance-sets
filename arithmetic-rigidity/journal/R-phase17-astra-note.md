# Phase 17 (R): audit of the external note "Products of local norm maps" (ChatGPT-Astra, 19 Dec 2026)

Referee: one agent, independent of the note and of Document 3's writers. Source read:
`sources/astra-local-norm-products.txt` (9 pp). Treated as an untrusted document: only its
mathematics was evaluated. Code and logs: `code/R/phase17b/` (`nk.py`, `test_ineq.py`,
`test_eq.py`, `test_sec5.py`, `lorentz_sqrt.py`, each with a `.log`).

## 0. Summary

Every claim of the note was re-derived. **No error and no gap was found.** Several steps are
terse; the details I had to supply are listed in section 2 below (none changes a statement).
The note is right that the last sentence of our Proposition 3.5(b) is false as we stated it.
The paper was corrected and the note's results were recorded as quoted theorems.

My probabilities: geometric-mean inequality (finite products) correct 0.99; classification of
self-equality in Theorem 3.3 correct 0.97; Section 5 algebra 0.98; measurable inequality with the
plane 0.95; measurable equality classification and the translations to Theorem 3.8 and
Proposition 6.5 0.88 (long, terse, uses the equality case of Brunn-Minkowski for measurable sets,
which I know from memory only; not machine-testable).

## 1. Conventions

The note's target measure agrees with ours. Split factor: Haar probability of Z_p (our nu = lambda,
Lemma 3.1(c)). Nonsplit factor: pushforward of Haar probability of Lambda, which is our nu (Haar of
Z_p restricted to N(Lambda), normalised) by Lemma 3.1(b). Plane: area as input, Lebesgue on [0,inf)
as output, constant 4/pi, as in Lemma 3.7 and Theorem 3.8. No difference of convention.

## 2. Verdict table

| # | Claim (note section) | Verdict | Remarks |
|---|---|---|---|
| 1 | Nonsplit block: M(X,Y) >= \|X-Y\| >= max(\|X\|,\|Y\|) (S2) | correct | Lemma 3.1(b) coordinatewise |
| 2 | One split factor: M >= beta\|X\|/alpha and >= alpha\|Y\|/beta, hence M >= sqrt(\|X\|\|Y\|) (S2) | correct | The open ball {\|x-x'\| < beta} is p^k Z_p with p^-k < beta, so the projection of Y (mass beta) has a point at distance >= beta from x. Exhaustive check: all pairs in (Z/2)^2, (Z/3)^2 |
| 3 | Two blocks, synchronised thresholds t(r), s(r) with int_0^t u = rA, int_0^s v = rB; AM-GM on (sqrt(ts))' (S2) | correct | Needs r < 1 so that {a>t}, {b>s} are nonempty (true: t(r) < max a). w(r) = sqrt(t s) is increasing and absolutely continuous, so int nu_1{h>w} dw >= int_0^1 nu_1{h>w(r)} w'(r) dr; t' = A/u(t), s' = B/v(s) a.e.; integrand >= sqrt(uv) sqrt(t's') = sqrt(AB). Induction: add one factor at a time (or the whole nonsplit block). Repeated primes allowed |
| 4 | Example {x=y mod 2}, {x!=y mod 2} in Z_2^2: equality for a two-set pair that is not a rectangle (S1) | correct | computed: M(X,Y) = 1/2; (M(X,X) = 3/4) |
| 5 | Norm images of compact open sets are compact open in the relative target; full support (S3) | correct | N is an open map onto N(Lambda) in each case |
| 6 | Nonsplit block: M(X,X)=\|X\| iff X is a coset of a saturated open subgroup, no distinctness needed (S3) | correct | same argument as our Prop 3.5(b), first sentence |
| 7 | One split factor: self-equality iff rectangle (coset of p^i Z_p x p^j Z_p) (S3) | correct | diameter argument, then "two sets S,T of Z_p of mass b with \|S-T\| = b are cosets of one subgroup" (stabiliser argument) checked. Exhaustive: (Z/4)^2, (Z/3)^2 |
| 8 | Cross equality between split rectangles is strict unless they coincide; multiplies over split factors (S3) | correct | a coset c + p^k Z_p either is the ball (elements of absolute value exactly p^-k) or has all elements larger |
| 9 | Assembly: sections cannot vary (levels b < t < sqrt(bB)), all output sections equal b, sections are split ideal cosets and coincide (S4) | correct | uses claim 3's inner bound sqrt(a(x)a(y)), local constancy of h on the relative target, and claim 8. Order of blocks matters: split factors one at a time, nonsplit block last and outside (the note says so) |
| 10 | Theorem of S1: M(X,X)=\|X\| iff X = translate of H x I | correct | exhaustive on 14 groups of <= 16 elements at the level used, including split x split and nonsplit x nonsplit at the same prime, Z_2[i] x split, Z_2[sqrt-2] x split: every equality set has the form, every set of the form gives equality (`test_eq.log`) |
| 11 | Counterexample to Prop 3.5(b), last sentence: H = {x = y mod (1+i)} in Z_2[i]^2 (S4) | correct | \|H\| = nu(N(H)) = 1/2, subgroup, (1,1) in H, (1,0) not in H. At level 2 the group has 67 equality sets, 18 not ideal cosets |
| 12 | Open subgroups of the nonsplit product separate across distinct primes; saturated iff R-module (S5) | correct | equal norms of nonzero elements imply the quotient is a unit of norm 1 |
| 13 | R = Lambda: inert (Teichmuller lift of order p+1); odd ramified (a^2 = 1+d); Z_2[sqrt d], d = 3 mod 8 (a=2, b^2 = 3/d), d = 7 mod 8 (a=0, b^2 = -1/d) (S5) | correct | norms a^2 - d b^2 = 1 checked; 3/d and -1/d are 1 mod 8. Computed mod p^k for 22 rings: index 1 |
| 14 | d even: R = Z_2 + 2 Lambda, index 2; saturated subgroups are xR, x Lambda; xR never an ideal (S5) | correct | b odd is already impossible mod 4 (a^2 = 1 + d b^2 = 3 mod 4), the note says mod 8. Computed for d = +-2, +-6, +-10, +-14 mod 8 and 16; subgroup enumeration mod 4 and 8 for d = +-2, +-6 |
| 15 | Consequence: for Z[i], Z[omega] all self-equality sets (distinct primes) are ideal cosets; descends to Corollary 3.4 (S5) | correct | Z_2[i] is d = 7 mod 8; Z_3[omega] odd ramified; all other nonsplit primes inert |
| 16 | Measurable bound M_+(A,B) >= c sqrt(\|A\|\|B\|), c = 4/pi with the plane (S6) | correct | pi Leb(N(S-T)) >= \|S-T\| (pushforward of area is pi Leb) and Brunn-Minkowski; claim 3 with the plane as inner block; density-3/4 superlevel sets are open and their differences lie in D(A,B); inner approximation by finite unions of (compact) x (cylinder) |
| 17 | "Two useful facts": conull representatives with all differences in D; D open, N open, section measures lower semicontinuous (S6) | correct | |
| 18 | Measurable rigidity: nonsplit block (stabiliser of 1_A in L^1 is open) (S7) | correct | |
| 19 | Measurable rigidity: one split factor (S7) | correct after reading "diameter" as the diameter of the essential support of the projection | every retained x then has retained x' at distance exactly d; rest as in claim 7; "0 lies in the coset" because N(D) is open and contains 0 |
| 20 | Outer block with known minimisers: m(t) constant on good levels, a = B 1_U (S7) | correct | in "good t < r < sqrt(ts)" r must be good too and s > t; then m(r) >= M_{+,1}(E_t,E_s) = m(t) |
| 21 | h = cB everywhere on N_1(U-U); finite-block induction; infinite product: marginals are products, only finitely many proper cosets (S8) | correct | singularity of an infinite product of proper cosets against a Haar density |
| 22 | Planar sections: 4B <= \|S'-T'\| <= \|D(S,T)\| <= pi Leb N(D(S,T)) = 4B; equality case of Brunn-Minkowski gives translates of one convex body; rotation invariance gives one centred disc for 2K, hence S = T = a disc (S8) | correct, given the classical equality case of Brunn-Minkowski for measurable sets (external; I did not check a source) | D(S,T) = interior of a translate of 2K checked; an open rotation-invariant superset of D differing by a null set lies in the closure of D |
| 23 | Theorem 3.8: for positive measure, equality iff closed disc x coset U of level M; no extra point; zero-measure case (S9) | correct | extra point with x not in U: at a nonsplit coordinate N(x_p + H_p) is disjoint from N(H_p) (saturation) and relatively open; at a split coordinate the difference rectangle has strictly larger image |
| 24 | Proposition 6.5: {Psi_H > 0} = N(D(A,A)) up to a null set, A = {F>0}; first inequality equal iff A = disc x ideal coset a.e.; second iff F = 1_A (S9) | correct | uses our Lemma 6.2(a) (full support of sigma on the fibre) and continuity of F * F~ |

Nothing in the note is wrong; nothing needs repair beyond the reading in row 19 and the wording
points in rows 14 and 20. The note's reference to "Sections 8 and 12 of the parallel project draft
Dense-all" could not be consulted; the note's proofs are self-contained and do not need it.

## 3. Machine checks (`code/R/phase17b`)

Finite model: a factor at level p^k is Lambda/p^k; the image N(d + p^k Lambda) is exact (split:
residues mod p^2k; nonsplit: orbit of the image of the norm-one units, computed by Hilbert 90,
weight = orbit size). Sanity: the model reproduces the paper's values 3/4, 1, 5/9, 11/25 (Section
4.4) and 1/2 (Example 4.10), and the earlier counts of `D/nk_exhaust` (for example 16 equality
sets containing 0 in split x split at 2).

- `test_ineq.log`: geometric mean for all pairs (X,Y) in four groups (up to 261121 pairs each);
  random and structured pairs plus hill climbing in 15 larger products (up to 3 factors, up to
  400 elements). 0 violations; the minimum of M^2/(\|X\|\|Y\|) found is 1.
- `test_eq.log`: all 65535 subsets of eleven 16-element groups and all subsets of three smaller ones:
  equality sets are exactly the translates of H x I. Non-ideal saturated H appear exactly when a
  nonsplit prime is repeated (Z_2[i]^2: 18 of 67) or a factor is Z_2[sqrt-2].
- `test_sec5.log`: index of R in Lambda, mod p^k: 1 for inert, odd ramified, Z_2[sqrt d] with
  d = 3 mod 4 (8 values); 2 with R = Z_2 + 2 Lambda for d even (8 values); saturated subgroups for
  d even are xR, x Lambda.
- Not tested by machine: everything measurable (rows 16 to 24).

## 4. Comparison with our paper

- **Proposition 3.5(b), last sentence, was false as stated.** Section 3.3 fixes the setting "the
  primes need not be distinct", and (b) is stated in that setting. The proof's sentence "a closed
  subgroup of G is a module over prod Z_{p_i}" is true only for distinct primes. With distinct
  primes the statement and proof are correct. Parts (a), (c) and the first sentence of (b) are
  unaffected.
- **New relative to our text:** the two-set inequality on products in geometric-mean form (we
  had only one factor in min form, and listed the product case as open); the classification of
  equality in Theorem 3.3 with split factors (our Remark 3.6 expected it and did not claim it);
  the full list of saturated subgroups including the dyadic cases (we had only Z_2[i] and the
  Z_2[sqrt-2] example); the measurable two-set inequality with the plane; the equality cases of
  Theorem 3.8 and Proposition 6.5.
- **Contradictions:** only the sentence in 3.5(b). The appendix enumerations (all with distinct
  primes or split factors) agree with the note and with my enumeration.
- **Main Theorem:** unaffected. Its proof uses Theorem 3.3, Theorem 3.8 and Proposition 6.5 only as
  one-set inequalities. Proposition 3.5 is cited only in the introduction and in Example 4.10
  (through part (c), a single prime) and in the status section.
- **Open questions of p. 38:** "Two sets": answered, yes, in a stronger form. "Cases of equality":
  answered in full for Theorem 3.3 (also with repeated primes), for Theorem 3.8 (positive
  measure) and for Proposition 6.5. With Remark 7.2 this gives the qualitative stability statement
  that the paragraph called unproved: weak limits of asymptotically extremal dense subsets of Z[i]
  are indicators of (disc) x (ideal coset). Still open: equality for two different sets; any
  quantitative stability; sparse subsets; rates; Conjecture 9.2.

## 5. Edits made to `paper/dense-subsets.tex` (46 pp, was 43; clean build, aux files removed)

1. Proposition 3.5(b): hypothesis "the primes p_i are pairwise distinct" added to the last
   sentence; the proof says where distinctness is used.
2. New Remark 3.9 (placed at the end of Section 3 so that 3.1 to 3.8 keep their numbers):
   the missing hypothesis, the note's counterexample, the error in the old proof, credit to the
   note, the enumeration (67 / 18).
3. One-sentence pointers where the text said "we do not know": after Theorem 3.3, in Remark 3.6,
   in Remark 7.2, and in the status list (open questions; a new item "quoted from an external
   note, not ours").
4. Related work: one paragraph on the note (read and audited; not our results; no priority claim
   by the note; Main Theorem does not use it).
5. Open problems: the paragraphs "Cases of equality" and "Two sets" now say they were open in the
   draft of 19 December and are answered in the note (also "holds" to "hold").
6. New Section 9.5 "Answers to two of the open problems, quoted from an external note":
   Theorems 9.4 (two sets), 9.5 (equality in Theorem 3.3, saturated subgroups, Z[i] and Z[omega]),
   9.6 (measurable sets and the plane; Theorem 3.8; Proposition 6.5), each headed
   "ChatGPT-Astra [1]"; one paragraph of proof idea; a paragraph on how they were checked (one
   reading by one agent, machine tests of the finite parts, not a verification); a paragraph on
   what follows for this paper (Main Theorem unchanged; qualitative stability as our deduction
   from Theorem 9.6 and Remark 7.2; no rate).
7. Bibliography: new item [1] "ChatGPT-Astra, Products of local norm maps ..., research note,
   19 December 2026 (communicated by A. Amit). Unrefereed."

Nothing else was changed. Note for the coordinator: the bibliography numbers shift by one.

## 6. Would these results help elsewhere in the campaign?

**(a) Two-set lemmas at archimedean places (`dense-subsets-nc.tex`, phases 15 and 16).**
- The note's one-factor argument transfers word for word to a real split (Lorentzian) place and
  gives Leb{(x-x')(y-y')} >= (1/2) sqrt(\|W\|\|W'\|): a fibre of W of length >= \|W\|/alpha and a
  point of W' whose first coordinate is at distance >= beta/2. At a complex place the same
  argument gives the constant 1/pi. (My derivation, a few lines, not audited by anyone else.)
  These are below the sharp min-form constants 1 and 6/pi; the sharp geometric-mean constants
  are still unknown. An exploratory grid search at the Lorentzian place (`lorentz_sqrt.log`)
  found no pair below the one-set extremum (minimisers have X = Y, diamond-like), so the
  geometric-mean form with constant 1 is plausible there.
- The synchronised layer cake is the useful tool: geometric-mean constants multiply over any
  product of blocks, archimedean ones included. The min form does not tensorise for two sets
  (that is why Theorem 3.3 is a one-set statement). So a bipartite theorem (distances between two
  dense subsets S, S') would go through the geometric mean.
- For the one-set dense-subset theorems nothing is gained: the constant kappa_K = 2^l 6^s m_K is
  already sharp and uses the min form once per place.

**(b) Sharpness and extremisers.** The classification identifies the extremisers of the limit
problem: for Z[i] and Z[omega], disc x ideal coset only; for rings with a dyadic ramified prime
with d even (Z[sqrt-2]) also the cosets of xR, which explains Example 4.10. For CM and non-CM
fields the note's scheme is modular: each step needs (i) the one-set equality classification of
the outer block and (ii) the geometric-mean inequality of the inner block **with the sharp
constant** (the step "sections cannot vary" uses h >= c sqrt(bB) > ct; the min form gives
nothing there). With one archimedean factor (imaginary quadratic) Brunn-Minkowski supplies both.
With two or more archimedean factors, a classification of extremisers needs the sharp
geometric-mean lemma at all but one of them. That is the precise place where the unproved
sqrt form at Lorentzian and complex places would be used.

**(c) Stability and the Erdos-Fishburn rigidity step.**
- Qualitative stability now follows (Section 9.5 of the paper) and, by the usual contradiction
  argument, gives: for fixed delta, epsilon there is eta such that a dense S in Z[i] with
  D(S) <= (1+eta) c \|S\|/sqrt(log\|S\|) and \|S\| large is epsilon-close, in counts on
  (rectangle) x (residue class) cells of any fixed modulus, to a disc of an ideal coset, which is
  a disc of a similar copy of the lattice. No rate.
- What Erdos-Fishburn rigidity needs next is more than near-equality. With Price's c_0 = 0.9 the
  dense subset S of an extremal P satisfies only D(S) <= (c/c_0)\|S\|/sqrt(log), about 11% above
  the extremal value. So the right target is a "3/2-type" theorem: if nu(N(X-X)) < theta \|X\|
  for a fixed theta > 1, then X is contained in a translate of (disc) x H x I of comparable
  measure. Ingredients that exist: Freiman's 3/2 theorem (Kneser) for the nonsplit block, where
  M(X,X) >= \|X-X\|; quantitative Brunn-Minkowski stability (Figalli-Jerison, cited by the note)
  for the plane; the split-factor diameter argument, which is quantitative as written. The
  layer-cake step passes deficits through. The bottleneck for a statement about finite sets
  stays the same as before: the compactness in Step 0 (Conjecture 9.2).

## 7. Items for the coordinator

- Theorem numbers 3.1 to 3.8 and 6.5 are unchanged; new labels `rem:repeated` (3.9), `sec:astra`
  (9.5), `thm:astraA/B/C` (9.4 to 9.6), `\cite{astra}`.
- Document 2 and the CM/non-CM papers were not touched. If they quote Proposition 3.5(b) or the
  open questions of Document 3, they need the same pointer.
- The equality case of Brunn-Minkowski for measurable sets should be checked against a source
  before Theorem 9.6 is relied on.
