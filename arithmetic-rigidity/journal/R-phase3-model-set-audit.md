# Reviewer, phase 3: audit of C-phase2-model-sets.md (model-set constants)

Written 19 Dec 2026. Scripts and logs: `../code/R/` (`r_const.gp/.log`, `r_enum.py`, `r_enum_12.log`,
`r_enum_5.log`, `r_enum_12_small.log`, `r_checks.gp/.log`). Nothing of C's was modified.

## Verdicts

| claim | verdict |
|---|---|
| C1 formula for c_K (CM, convex Reinhardt windows) | CORRECT as a formula; status = conditional theorem (inputs listed below); two steps are not written |
| C2 values 1.551 (Q(ζ12)), 1.809 (Q(ζ5)) | CORRECT: re-derived before reading C, recomputed (1.55135, 1.80854), and confirmed by an exact finite identity and by enumeration to n = 10^6 |
| C3 imaginary quadratic bound c_K ≥ 1.026 | CORRECT (theorem about the formula constant) |
| C3 quartic CM bound c_K ≥ 1.045 | CORRECT; scan rerun independently with certified class groups; cite Louboutin/Ramaré instead of Hua |
| C3 "for each g finitely many CM fields with c_K ≤ 1; none for g ≥ g_0" | CORRECT as stated, but g_0 is of the order of hundreds (my estimate, not computed): degrees 6 ≤ 2g < 2g_0 are NOT covered by any proof |
| C4 Prop. 3.1 (Brunn-Minkowski) | CORRECT. "No fixed window does better" is a heuristic consequence (C says so) |
| C4 diamond optimal at Lorentzian places | CORRECT for convex windows (symmetric or not); non-convex windows are not covered by the argument |
| C5 dense-subset lemma | CORRECT, exponent 2/(3g) as claimed; an easy improvement to η^(2/3) log^(g-1)(1/η) is available |
| C6 (R^{1,1}, sign of h(T), rational ratios, Theorem 7.3) | CORRECT (7.3 relies on phase-1 Prop. 1.7 as corrected in R-phase2-rigidity-audit) |
| C7 novelty | No prior work found on distinct distances of model sets / higher-rank modules in the plane. The arithmetic core is Odoni 1975-78 (see §7); do not claim the norm-counting as new |
| not checked | (2.3) for non-CM fields (prefactors 8/π per complex place of F, "slow filling"), §6.2 exponents, Prop. 6.3, the 4496-field scan, the sextic/octic table rows |

## 1. C2 first: independent derivation (done before opening C's notes)

K CM of degree 2g, M = {z in O_K : |σ_j z| ≤ R_j}. n ~ (2π)^g P / sqrt|d_K|, P = Π R_j^2 (covolume of O_K in C^g is
2^-g sqrt|d_K|). Squared distances are N_{K/F}(z - w) in O_F, read at the identity place, which is injective on F,
so D(M) = #N((M-M)\0), and M - M is, up to a boundary layer, O_K ∩ (doubled polydisc). If δ = N(u) then
|σ_j u|^2 = σ_j(δ), so **D_box := #N(O_K ∩ W_{2R} \ 0) is exactly the number of δ in O_F with 0 < σ_j(δ) ≤ 4R_j^2
that are norms of integers of K**. The box holds x/sqrt(d_F) totally positive integers, x = 4^g P.

For h_K = 1 and every totally positive unit of F a norm of a unit of K (true for Q(ζ12): 2 - √3 = N(1 - ζ12);
true for Q(ζ5): totally positive units of Q(√5) are squares): δ totally positive is a norm of an integer iff the
ideal (δ) is a norm ideal, i.e. iff every prime of F inert in K divides δ to an even power. Norm ideals have
Dirichlet series G with G^2 = ζ_F(s) L(s,χ) E(s), so there are sqrt(ρ_F L(1,χ) E/π) x/sqrt(log x) of them up to norm x:
a proportion sqrt(L(1,χ)E/(π ρ_F))/sqrt(log x) of all ideals. Norm ideals always have a totally positive
generator; for K/F unramified at finite primes (Q(ζ12)/Q(√3): d_K = 144 = d_F^2, narrow class number of F is 2)
they all sit in the trivial narrow class, which holds half of all ideals: factor 2. For Q(ζ5)/Q(√5) (ramified at
√5, narrow class number 1): factor 1. With log x ~ log n:

    c_K = (4^g/sqrt(d_F)) (sqrt|d_K|/(2π)^g) κ sqrt(L(1,χ)E/(π ρ_F)) = κ (2/π)^g sqrt(d_F N𝔡) sqrt(L(1,χ)E/(π ρ_F)),

κ = 2 for Q(ζ12), 1 for Q(ζ5). This is C's formula with κ = 2^(1-r).

**Numbers** (`r_const.gp`, my own code: rnf decomposition of every prime of F above p ≤ 10^5, residues from `bnfinit`):
Q(i) 0.97304, Q(√-3) 0.70450, Q(√-7) 1.22067, Q(√-2) 1.57175 (= 0.8729·4·√2/π, the classical constant of
x^2+2y^2), **Q(ζ12) 1.55135, Q(ζ5) 1.80854**, Q(ζ8) 2.21864. C's 1.551 and 1.809 are right.

**Exact finite check of the arithmetic** (`r_checks.gp`): the number of totally positive δ in the box with all
inert primes to even powers, counted in gp by factoring each δ, equals D_box from my enumeration exactly:
Q(ζ12): 2846 = 2846 (R = 40), 10498 = 10498 (R = 80); Q(ζ5): 3535 = 3535, 13064 = 13064. So for these two fields
the only non-elementary input is the asymptotic count of such δ in a box.

**Enumeration** (`r_enum.py`, written independently; window |σz| ≤ 1; y = D sqrt(log n)/n):

| field | n | D exact (all pairs) | D_box | y exact | y box |
|---|---|---|---|---|---|
| Q(ζ12) | 5257 | 2744 | 2846 | 1.528 | 1.585 |
| | 21037 | 10283 | 10498 | 1.542 | 1.574 |
| | 84361 | | 39216 | | 1.5656 |
| | 336949 | | 147704 | | 1.5639 |
| | 995257 | | 418311 | | **1.5620** (limit 1.5514) |
| Q(ζ5) | 5641 | 3377 | 3535 | 1.760 | 1.842 |
| | 22621 | 12839 | 13064 | 1.797 | 1.829 |
| | 90381 | | 48820 | | 1.8247 |
| | 361571 | | 183987 | | 1.8204 |
| | 991921 | | 485429 | | **1.8185** (limit 1.8085) |

C's values at 10^6 (1.5617, 1.8183, slightly different windows) are reproduced. The box count is 0.6-0.7% above
the limit at 10^6 and falling by about 0.002 per factor 3-4 in n: consistent with a c(1 + a/log n) approach with
a ≈ 0.1 (the triangular lattice has a ≈ 0.66: 0.738 at 10^6 against 0.7045). A two-point extrapolation in 1/log n
gives 1.540 and 1.807. This is consistency at the 1% level, **not** a precision test of the constant; the exact
identity above is the stronger evidence. Note for the table in C §4: the "enum" column is D_box, an upper bound.
The true D(M) is 2-4% lower at n ≈ 10^4 and approaches the limit from below at accessible sizes.

## 2. C1: what is a theorem, what needs a named input, what is heuristic

Checked line by line; algebra of (2.1) -> (2.2) rechecked (class number formulas, R_K/R_F = 2^(g-1)/Q). g = 1
reproduces Bernays: 0.7045, 0.9730, 1.2207, 1.5717, and for h > 1 the equal split between genera (Q(√-15), r = 2).

- **Theorem, complete proof:** Prop. 1.1 (reduction of D(M) to relative norms of integers in a box, sandwich with
  τ, balancing by units); the point count n; Step 1 as an identity of Euler products; Step 2 (Hasse norm theorem
  + product formula: δ totally positive with (δ) a norm ideal is a norm from K^× iff all r ramified symbols are +1,
  and their product is +1 automatically).
- **Factor 2^(1-r): correct.** r ≥ 1: χ is ramified, so no narrow class character equals χ, norm ideals are
  equidistributed over narrow classes, and the r symbols are subject to exactly one relation. r = 0: χ is a narrow
  class character, norm ideals are confined to its kernel (density doubled there), and there is no symbol
  condition. Class number of K or F > 1 and units of F that are not norms do not change the density: the
  criterion of Step 2 is on the element δ, not on the ideal, so units need no separate treatment; non-principal
  classes enter only through Step 3.
- **Needs a named input (not written by C):**
  (i) Tauberian theorem for G(s) = sqrt(ζ_K(s))·(holomorphic): Delange, or Landau's method; standard.
  (ii) Step 4, equidistribution of norm ideals in narrow ray classes mod the conductor and in "angles":
  non-vanishing on Re s = 1 of Hecke L-functions L(s,ψλ), L(s,ψλχ) for Grössencharacters λ of F, then the same
  Tauberian argument. One point C does not mention and which the write-up must contain: an individual ramified
  symbol is in general not trivial on totally positive units, so it is not a function of the ideal (δ). The count
  over elements of a box still works because a character of (O_F/𝔣)^× that is nontrivial on units cancels over the
  about (log x)^(g-1) unit translates of a generator that lie in the box, and one that is trivial on units is a ray
  class character, singular only for 1 and χ. Also needed: the passage from "norm ≤ x" to a box (most elements of
  the box have norm x^(1-o(1))).
  (iii) Step 3, integrality when I^(1-c)/P^(1-c) ≠ 1: a normal-order argument (typical δ has ~ (1/2) log log x split
  prime factors; Chebotarev in the class group of K). Odoni (JNT 10, 1978, Theorems S, T) proves an asymptotic
  x (log x)^(α-1) for the ideals of O_F that are norms of elements of a full module of K, ordered by norm; it gives
  the order of magnitude and the mechanism but, as far as I could read, not this constant, not elements versus
  ideals, and not boxes. So Step 3 is a citation only in part.
- **Fields where (iii) is empty:** h_K = 1 and totally positive units of F all norms of units (Q(ζ12), Q(ζ5), Q(ζ8)):
  there c_K follows from (i) + (ii) alone (§1 above).
- **Heuristic:** "every convex Reinhardt window gives c_K and no fixed window does better" beyond polydiscs needs
  equidistribution of the representatives of δ on the torus fibre (C labels it so); everything about non-CM
  fields ((2.3), "proportion realized tends to 1").
- "Only the product of the radii matters": correct (units of F, Prop. 1.1(d)), given that the limit is uniform
  over balanced boxes, which (ii) gives.
- Roots of unity and units: D counts values of N, so distinct z with equal z·z̄ are harmless; w enters only through
  L(1,χ). Correct.
- "Independent of the ideal class of 𝔞": argument is right in outline (N𝔞 is in ker χ when r = 0; same symbol
  count); it inherits (ii), (iii).

## 3. C3: lower bounds

All bounds use only UPPER bounds for h_F R_F (equivalently for L(1,χ_d) or ρ_F) and the trivial h^- ≥ 1,
E_inert ≥ 1, Q ≤ 2. No lower bound for an L-value is used anywhere, so Siegel zeros play no role. Direction of
every inequality checked.

- §5.1: h ≥ 2^(r-1) (genus theory), E ≥ E_ram; t_3 = 1.299, t_5 = 1.398, t_7 = 1.543, t_2 ≥ 2, increasing; c_K^2 ≥
  0.8106·1.299 = 1.053. CORRECT.
- §5.2: t(𝔭) values recomputed (0.650, 0.699, 0.772, 0.844, 0.912, 0.977; ≥ 1 from N𝔭 = 16 on and for 𝔭 | 2 since the
  discriminant exponent there is ≥ 2). Case split by w is complete. Scan rerun with my own code, `bnfinit` +
  `bnfcertify`, splitting types from `idealprimedec`: 153 fields, minimum 1.38190 at d_F = 73, as C. Tail: 1.0934
  at d = 500, increasing. CORRECT.
- Hua's bound L(1,χ_d) ≤ (1/2) log d + 1: I could not open a source stating it in this form. It is implied by
  Louboutin's bound for primitive even characters, |L(1,χ)| ≤ (1/2) log f + c with |c| < 0.03 (f > 3; the constant is
  2 + γ - log 4π = 0.0462 halved, its sign was garbled in the copy I could read; seen in
  Louboutin's RIMS survey, kokyuroku 1512-16; Ramaré 2001 for the general case), which is the safer citation.
  Numerically L(1,χ_d)/((1/2)log d + 1) ≤ 0.721 for all fundamental d ≤ 20000 (`r_checks.log`).
- Louboutin's residue bound ρ_F ≤ (e log d_F/(2(g-1)))^(g-1): confirmed as quoted (Theorem 1 of the same survey;
  original: Canad. J. Math. 53 (2001) and J. Number Theory 85 (2000)). §5.3 arithmetic rechecked (0.397, 0.584,
  threshold rd ≥ 41). One slip: "w ≤ 4g^2" should be w ≤ 8g^2 (φ(w) ≥ sqrt(w/2)); harmless.
- Odlyzko 60.8 for totally real fields (4π e^(1+γ) = 60.84) is the asymptotic unconditional bound: from memory
  as well, not re-sourced.
- **What is and is not proved for g ≥ 3:** finiteness for each g: proved (given Louboutin). "None for g ≥ g_0":
  proved, but the unconditional root-discriminant bound for totally real fields passes 41 only at degree of the
  order of a few hundred (my recollection of the Odlyzko/Diaz y Diaz tables; not checked), so g_0 is that
  large. For 3 ≤ g < g_0 there is no proof and only six computed fields. The sentence in C §0.3 "the only model
  sets that satisfy Price's hypothesis are those of the triangular and square lattices" therefore needs four
  qualifiers: formula conditional (§2), maximal orders only, CM only, and g ≤ 2 (or g ≥ g_0).

## 4. C4: windows

- Prop. 3.1: proof correct (Sq^-1 multiplies volume by π^g; Brunn-Minkowski |W - W| ≥ 4^g |W|; equality for convex
  symmetric Reinhardt W since W - W = 2W is saturated for Sq).
- Lorentzian diamond: the separation argument is right; parallelogram area 16m/(t/t' + t'/t) ≤ 8m checked. It
  covers every convex W (W - W is convex symmetric, and |W| ≤ |W - W|/4). For non-convex W the set W - W need not be
  convex and {|uv| ≤ m} has infinite area, so Brunn-Minkowski alone gives nothing; the claim "optimal" should say
  "among convex windows". (I have no counterexample; I did not search for one.)

## 5. C5: dense subsets

Lemma 6.1 correct (each removed point kills at most two of the ν(z) pairs). λ(1-τ) ≥ τ^(3/2) on (0,1]: checked on a
grid of 10^5 points (ratio from 1.2004 at τ -> 0 down to 1 at τ = 1). Exponent 2/(3g) follows. CORRECT.
Improvement: the proof discards the whole shell outside W_{2(1-τ)R}, but ν(z) ≤ 2η|M| only where Π_j λ_j ≤ 2η,
a region of relative volume O(η^(2/3) log^(g-1)(1/η)). Counting norms in the complement gives
D(S) ≥ (1 - O_g(η^(2/3) log^(g-1)(1/η)) - o(1)) D(M), with the same inputs as §2.

## 6. C6: task-2 lemmas

- R^{1,1}: computation correct (a/b + b/a = -1 has no real solution).
- Sign criterion: K = F(sqrt(-h(T))), so K ⊗_ρ R is C iff ρ(h(T)) > 0. Correct.
- Rational ratios: h(T)/a^2 is a positive rational, K = F(√-m), no real place. Correct.
- Lemma 7.2 and Theorem 7.3: correct; the induction along the edge-connected family is fine, and 7.3 is phase-1
  Prop. 1.7 (|S| ≤ 2D(P) - D(S) + 1 when K(S) ≠ K(P), as corrected in my phase-2 audit) plus Lemma 7.2.

## 7. C7: literature (what exists)

Searched WebSearch, OpenAlex, alphaXiv. Found nothing on the number of distinct distances of cut-and-project /
model sets, of rings of cyclotomic integers, or of higher-rank Z-modules in the plane; Sheffer's survey
"Distinct distances: open problems and current bounds" (arXiv 1406.1949) lists only lattice constructions with
O(n/sqrt(log n)) distances and poses "characterize the near-optimal sets" (Erdős: do they have lattice
structure?) as open. Absence of evidence only: the search was about 20 minutes.

Prior work the paper must cite and not claim:
- Bernays 1912 (constant depends only on the discriminant); Moree-Osburn 2006 (hexagonal lattice has the fewest
  distances among planar lattices; arXiv math/0604163); Schmutz Schaller 1998 and Moree-te Riele 2004 (the
  conjecture and its partial resolution); the "lattice discs" paper arXiv 1911.11688 (conjecture
  f(n) ~ 0.7045 n/sqrt(log n)).
- R. W. K. Odoni: "On the norms of algebraic integers", Mathematika 22 (1975) 71-80; "On norms of integers in a
  full module of an algebraic number field and the distribution of values of binary integral quadratic forms",
  Mathematika 22 (1975) 108-111; "Representations of algebraic integers by binary quadratic forms and norm forms
  from full modules of extension fields", J. Number Theory 10 (1978) (Theorem R_k: Σ r(𝔞)^k ~ C_k x (log x)^(M_k - 1)
  over ideals of the base field of norm ≤ x; Theorems S, T: ideals with r > 0, leading term x (log x)^(α-1), α a
  Dirichlet density). This is the relative-norm analogue of Landau-Ramanujan over a base field: the exponent
  1/2 for quadratic K/F and the existence of the asymptotic are Odoni's. What may be new in C's formula: the
  explicit constant (with 2^(1-r) and E), counting elements in boxes rather than ideals by norm, and the
  geometric translation. I read only the first pages / extracts (paywalled); the originals must be read before
  any novelty sentence is written.
- Hecke 1918/1920 for equidistribution of ideals in sectors and boxes.
- Not found: any paper titled or about "Landau-Ramanujan constant for CM fields / relative norms" with explicit
  constants. Recent work on norms from number fields (Frei-Loughran-Newton and others) concerns different counts.

## 8. Small corrections for C's text

1. §5.3: w ≤ 8g^2, not 4g^2.
2. §3 Lorentzian: "among convex windows".
3. §0.3 and §5.4: add the qualifiers of §3 above; say that g_0 is large and not computed.
4. §4 table: say in the header that "enum" is the upper bound D_box, not D(M).
5. §2 Step 4: add the unit-cancellation remark of §2(ii) above.
6. §5.2: cite Louboutin/Ramaré for L(1,χ) ≤ (1/2) log d + 0.03 in place of Hua "from memory".
