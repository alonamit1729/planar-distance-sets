# R, phase 21: independent check of two subsections of Part I (hexagon/part1.tex)

Date: 2026-12-19. Referee session, separate from the author session. Scope:
(A) `qr:sub:goelmain` (Theorem D and its corollaries) with the hypothesis in `qr:sub:goel`
and the Goel half of Corollary E in `qr:sub:EF`; (B) `qr:sub:EQ` (equidistribution of
relative norms with local conditions, Theorem `qr:thm:PCM`).

## (A) Rigidity on Goel's structure theorem

**Verdict: correct as stated** (given Hypothesis `qr:hyp:G`, Theorem `qr:thm:MSall` and
Theorem `qr:thm:gap`, which are proved elsewhere and were not re-audited here beyond the
points listed).

### (i) The hypothesis against Goel 2612.04101v1
Compared with Theorems 4.10 and 6.1 of the text in `sources/goel-2612.04101v1.txt`.
- Theorem 4.10: "a finite set K_C of nonreal conjugation-stable number fields K ⊂ C". So
  every field of the hypothesis is stable under conjugation and not real, as the
  dense-subset theorem needs.
- Theorem 6.1: for every C ≥ 1 and ε in (0,1/2] there are n_2, M_ε; for n ≥ n_2, |P| = n,
  D(P) ≤ Cn/sqrt(log 2n): after a direct similarity at least (1-ε)n points lie in O_K with
  every conjugate of modulus at most M_ε n^{1/d}, K in K_C the field of Theorem 4.10,
  d = [K:Q]. Quantifiers, L = log(2n), "direct similarity", dependence of n_2 and M_ε on
  (C, ε) only, and the dependence of K on P all agree with Hypothesis `qr:hyp:G`.
- "Box" in Goel 6.1 is the set {x in O_K : |σx| ≤ M_ε n^{1/d} for all σ}: in our notation
  the model set M(O_K, R) with all radii equal, ideal O_K. Lemma `qr:lem:goelbox`
  (density δ' = (1-ε) M_ε^{-d}; box parameter T = max(log|disc K|, d log M_ε + log 2))
  is correct: prod R_σ = M_ε^d n ≤ 2 M_ε^d |S| because |S| ≥ n/2.
- The paper does not use Goel's Theorem 5.2 (every point in K); it gets this from field
  robustness. Checked.

### (ii) Proof of Theorem `qr:thm:spectrum` and Theorem D, step by step
- Step 1: `qr:lem:boxfield` (re-derived: the count |S| ≤ C(1 + (C_T|S|)^{1/k}) and the
  norm inequality (N fa')^k ≥ N fa'') gives K(S) = K for |S| above a threshold that
  depends on (K, T), a finite set. 2D(P) < n/2 ≤ |S| once log 2n > 16C^2; field
  robustness `qr:thm:robust`(b) re-derived; so K(P) = K. φ(P) ⊂ K because
  (z-a)/(b-a) lies in k(P) ⊂ K(P).
- Step 2: the dense-subset theorem is applied in the form MS*(K, (1-η)κ_K) to
  φ(S) ⊂ M(O_K, R): all radii equal (so the box is balanced; the theorem allows arbitrary
  radii anyway), ideal O_K, density δ' bounded below independently of n, and (K, δ')
  ranges over a finite set determined by (C, η), so the threshold n_1 is a maximum of
  finitely many numbers. The chain
  D(P) ≥ D(S) ≥ (1-η)κ_K |S|/sqrt(log|S|) ≥ (1-η)^2 κ_K n/sqrt(log n) > c n/sqrt(log 2n)
  is correct (t/sqrt(log t) increases for t ≥ 2). The normalisations in `qr:thm:MSall`
  (volume of the window, covolume of the ideal, for CM and for the other signatures)
  were recomputed and agree.
- Theorem D: κ_{K(P)} ≤ c < c_sq and the gap theorem leave only Q(sqrt(-3)); then
  `qr:prop:quadratic`. Disc statement: at most 9ρ^2 points of Z[ω] in a disc of radius
  ρ ≥ 1. Sharpness with discs of Z[i] and Landau's theorem: checked.
- Corollary `qr:cor:sharpconstant`: (a), (b) lower bound (uses κ_K ≥ c_tri with equality
  only for Q(sqrt(-3))), (b) upper bound (triangular disc trimmed to n points, Bernays),
  (c): checked.
- Corollary E, Goel half (`qr:cor:exactk`, `qr:cor:extremizers`, `qr:lem:exactk`,
  `qr:prop:applies`): all steps and all inequalities with numbers re-derived, including
  104 sqrt(R) in Step 2 of the lemma and the cap estimate in Step 4. Correct.

### (iii) Constants
Recomputed (mpmath, Euler products over primes below 2·10^6; PARI for the field data):
b = 0.7642236..., C_3 = 0.6389094..., c_tri = 0.70449843..., c_sq = 0.97303977...,
c_tri/c_sq = 0.7240181..., 0.9 c_sq = 0.8757358..., c_tri/(0.9 c_sq) = 0.804465...,
1/c_tri = 1.41945..., 1/(0.9 c_tri) = 1.57717..., c_tri/1.066 = 0.66088....
All thresholds in the two subsections and in the abstract and introduction are stated
symbolically or rounded in the safe direction (c < 0.9730, c < 0.8757, θ = 0.7241,
θ ≥ 0.805, 0.661, 1.578).

### Changes made in `qr:sub:goelmain`
- Proof of Theorem D: added "which we may assume to be at least 1" after
  M_ε = M_ε(max(c,1)) (the count 9ρ^2 needs ρ ≥ 1).

### Changes others must make
1. `part3.tex`, Corollary `cm:cor:MSstar`: `c_{\Q(i)}=0.97304\ldots` → `c_{\Q(i)}=0.97303\ldots`
   (the number is 0.9730397...).
2. `part3.tex`, proof of that corollary: `$c_{K_0}\ge0.97304$ for every CM` →
   `$c_{K_0}\ge c_{\Q(i)}$ for every CM` (as written the inequality is false for
   K_0 = Q(i)).
3. Optional, `part1.tex`, Remark `qr:rem:proportions`(2): `\ctri/\csq=0.7241` →
   `\ctri/\csq=0.72401\ldots` (0.7241 is a rounding upwards written with an equality sign).
4. At the time of the test build two labels referenced in part1.tex did not exist:
   `qr:rem:shortgap`, `qr:sec:provenance` (outside the two subsections).

## (B) Norms in boxes with local conditions

**Verdict: correct as stated; the proof is complete.** The defect that the ChatGPT report
(section 04) found in Theorem 9.11(a) of the earlier draft is not present.

- The earlier statement asserted, for all δ in B(X) outside a small set, that the set
  R(δ) of residue classes of solutions of N(z) = δ equals the product of the local sets.
  The present Theorem `qr:thm:PCM` makes no statement about residue classes of solutions.
  It counts only elements ν that are norms (of elements of fa in (a), of K^× in (b)), and
  the measure n_V is supported on the local norms at the primes of V only. Test of the
  counterexample (K = Q(i), fa = Z[i], conditions δ ≡ 3 mod 9, δ ≡ 1 mod 5): with
  V = {5}, Ω = {δ ≡ 1 mod 5} the theorem says that a proportion 1/5 of the sums of two
  squares are ≡ 1 mod 5 (true); with V = {3,5} and Ω the class (3 mod 9, 1 mod 5),
  n_V(Ω) = 0 and no norm lies in Ω (true). No contradiction.
- Proof read line by line: `qr:lem:localnorms`, the cells and `qr:lem:cell`,
  `qr:lem:localchar` (well defined on P^+, finite part, the N^{it} criterion),
  `qr:lem:Seps` (Euler factors of (D^{(V)})^2 = L_1 L_2 H at split, inert and ramified
  primes inside and outside V and Y; both non-N^{it} conditions; Delange with 1 + Re υ),
  `qr:prop:onecell` (classification of the principal pairs (ρ_T, T) and (ρ_T, Ram∖T),
  the constant ς(j, T), the sum over T, the case r = 0), and the proof of the theorem
  (invariance under ε^2 for the units of the congruence subgroup U_k, the tail bound
  with exponent (J-1)/2, the approximation of Ω by cells). No gap found.
- The argument is parallel to Part IV (`nc:lem:localnorms`, `nc:thm:EQ`), which for CM
  fields gives the same statement for balanced radii by an independently written proof.
- Use: Theorem `qr:thm:PCM`(a) is Input `cm:in:EQ` of Part III, so Theorem
  `cm:thm:main`, hence `qr:thm:MSall` for CM fields, hence Theorem D (for the CM fields
  of Goel's list other than Q(i), Q(sqrt(-3)); Q(i) is also covered by Part II) depend
  on it. Part III notes that for CM fields the input is also contained in `nc:thm:EQ`.
  I did not replace the subsection by a reference to Part IV: `nc:thm:EQ` is stated for
  balanced radii and compact open Ω, and the passage to all shapes needs the unit
  argument that the present proof contains.

### Change made in `qr:sub:EQ`
- Remark `qr:rem:EQuse`(3) said that the lower bound for periodic subsets "follows from
  the theorem and the norm Kneser inequality". A direct proof needs in addition the
  local-global statement for residue classes of solutions (the one that was false as
  stated in the earlier draft). The remark now says that the bound is the special case
  of Theorem `cm:thm:main`, names the missing local-global step, and records the
  counterexample to its unrestricted form.

### Tests run (scripts in /tmp/agentC: eq.py, eq2.py, kap.gp, c.py)
- Brute force, X = 2·10^7: values of the norm forms of Z[i] (moduli 8·9·5 and 45),
  Z[ω] (4·9·7), Q(sqrt(-5)) for both ideal classes (8·3·5·7), Q(sqrt(-23)) for both
  classes (23·4·3), compared with the product of local norm measures computed
  independently from the forms modulo prime powers. Total variation distance 1.4% to
  2.4% for the fields of class number 1 and 2, decreasing from X/16 to X; no norm in a
  class of predicted measure 0. For Q(sqrt(-23)): part (b) (norms from K^×) 2.5%, 2.1%,
  1.8% at X/64, X/8, X; part (a) for a single class 14% and 6%, decreasing slowly, as
  the paper's finite-size caveat (exceptional set of relative size a small negative
  power of log x) predicts.
- PARI: κ_K from the formula for Q(sqrt(-3)), Q(i), Q(sqrt(-7)), Q(sqrt(-2)), Q(ζ_5),
  Q(ζ_8), Q(ζ_12) (0.70450, 0.97304, 1.2207, 1.5717, 1.8085, 2.2186, 1.5514) and for ten
  quartic and sextic fields that are not CM (all above 5).

## Sentences for the paper
- (A) Section `qr:sub:goelmain`: "The proofs of Theorem D, Theorem `qr:thm:spectrum`,
  Corollary `qr:cor:sharpconstant` and of the part of Corollary E that assumes Goel's
  theorem were re-derived line by line by a second session, which also compared
  Hypothesis `qr:hyp:G` with the text of Theorems 4.10 and 6.1 of Goel's paper and
  recomputed the constants c_tri, c_sq and their ratio; no error was found."
- (B) Section `qr:sub:EQ`: "The proof of Theorem `qr:thm:PCM` was checked line by line
  by a second session, which confirmed that the counterexample of the referee report to
  the earlier formulation does not apply to the present statement, and tested the
  statement by exact enumeration up to 2·10^7 for five quadratic forms in four imaginary
  quadratic fields with moduli up to 840; the observed distributions agree with the local
  measures within 1.4% to 2.5% in total variation for norms from K^×, and more slowly for
  a single ideal class of Q(sqrt(-23))."
