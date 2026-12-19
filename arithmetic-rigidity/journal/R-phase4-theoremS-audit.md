# Reviewer, phase 4: audit of Theorem S and of C-phase3-subsets.md (§2.2, §3, §5)

Written 19 Dec 2026. Scripts: `../code/R/p4_*` (list at the end). Verdicts: CORRECT / CORRECT-AFTER-FIX /
WRONG / NOT-CHECKED.

## Part 1. Theorem S, derived independently before reading C's proof

Statement tested: S ⊂ Z[i] in a disc of radius R, |S| = δπR², 0 < t < 1, G = 6.5/((1-t)²δ);
D(S) ≥ (1 - o(1)) b V(G) t² |S|/sqrt(log |S|).

**Verdict: CORRECT** (for 0 < δ ≤ 1, δ and t fixed, R -> ∞). My own derivation:

1. *Pigeonhole.* Γ = lattice points in a disc of radius J: |Γ| ≥ π(J - 1/√2)² (unit squares about the points
   cover the disc of radius J - 1/√2). For |z_0| ≤ λR the translates S + γz_0 lie in the lattice points of the
   concentric disc of radius R + JλR, at most π(R + JλR + 1/√2)² of them. Pairwise disjoint would force
   (J - 1/√2) sqrt(πδ) ≤ 1 + Jλ + 1/(√2 R); with λ = t sqrt(πδ) this fails as soon as
   J > (1 + sqrt(πδ/2) + 1/(√2R)) / ((1-t) sqrt(πδ)). Then (γ - γ')z_0 = s' - s ≠ 0, β = γ - γ' ≠ 0,
   N(β) ≤ (2J)² (diameter of Γ). 4J² -> 4(1 + sqrt(πδ/2))²/(π(1-t)²δ) ≤ 6.465/((1-t)²δ) for δ ≤ 1,
   so G = 6.5/((1-t)²δ) is admissible for R large (the slack 6.5 - 6.465 absorbs the 1/R term). The constant
   cannot be pushed below 4/π = 1.27 (δ -> 0) by this argument; 6.5 is only needed near δ = 1.
   Three things I checked that could have gone wrong and do not: the centre of the disc is arbitrary (fine);
   "not pairwise disjoint" gives γ ≠ γ' and then s ≠ s' because z_0 ≠ 0; the bound N(β) ≤ 4J² uses the
   *diameter* 2J of Γ, not its radius (C has this right).
2. *Injectivity.* YES. If N(β)ν = N(β')ν' with 1 ≤ N(β), N(β') ≤ G and ν, ν' free of prime factors ≤ G, then
   every prime factor of N(β) is ≤ N(β) ≤ G, so ν is exactly the G-rough part of the product (the largest
   divisor with no prime factor ≤ G); the same for ν'; hence ν = ν'. No coprimality hypothesis is needed
   beyond roughness. So D(S) ≥ #{ν ≤ λ²R² = t²|S| : ν a sum of two squares, all prime factors > G}
   (each such ν is N(z_0) for some z_0 with |z_0| ≤ λR; ν = 1 included).
3. *Density.* The Dirichlet series of the G-rough norms is B(s)·(1 - 2^-s) Π_{p ≤ G, p≡1}(1 - p^-s)
   Π_{p ≤ G, p≡3}(1 - p^-2s); the finite product is entire and equals V(G) at s = 1, with exactly the
   normalisation of the statement (factor 1/2 from the prime 2, which requires G ≥ 2: true, G ≥ 6.5).
   Delange: count ~ b V(G) X/sqrt(log X). With X = t²|S|, log X ≤ log |S|. Correct.
4. *Constant.* Mertens in progressions, derived by hand: Π_{p≤x, p≡1(4)}(1 - 1/p) ~ 4b e^{-γ/2}/sqrt(π log x),
   so V(G) sqrt(log G) -> e^{-γ/2}/(b sqrt π) = 0.55318 and b V(G)/4 · sqrt(log G) -> e^{-γ/2}/(4 sqrt π) = 0.10569.
   Computed (`p4_VG.gp`, all primes to 10^7): min over 26 ≤ G ≤ 10^7 of b V(G) sqrt(log G)/4 is **0.100687 at
   G = 41** (0.10111 at G = 29; 0.10301 at G = 26); value at 10^7: 0.105686. For G ≥ 6.5 the minimum is 0.0928 (G = 7).
   With t = 1/2, G = 26/δ ≥ 26: **0.10 is right** for 26·10^-7 ≤ δ ≤ 1; for smaller δ only the asymptotic 0.1057
   is known here (no explicit Mertens-in-progressions bound was used), so "0.10" for *all* δ is
   computed-plus-asymptotic, not proved; harmless, but say so.
5. *Numerical test of the theorem itself* (`p4_theoremS_test.py`, brute force, independent of C's FFT code):
   120 cases, Z[i] and Z[ω], R = 12, 20.3 (irrational-ish centre), 30 (centre (1/2,1/2)); random subsets of
   density 0.5, 0.15, 0.04, ideals, non-ideal sublattices, unions of classes, half disc, norm conditions;
   t = 0.3, 0.5, 0.8. For every z_0 with 0 < |z_0| ≤ λR a β with N(β) ≤ 4J² was found (0 failures), and
   Q_G(λ²R²) ≤ D(S) in all 120 cases. The bound is very weak at these sizes (Q_G between 1 and 32 against
   D between 30 and 800), so this tests the lemma (a), not the strength of (c).
6. *A weaker folklore relative.* Using only integer multipliers (translates S + j z_0, j = 0..m: Poincaré
   recurrence) gives j z_0 in S - S with j ≤ m ≈ (1+t)²/δ for |z_0| ≤ tR/m, and j²ν determines ν when ν is
   squarefree: D(S) ≫ δ|S|/sqrt(log |S|). So the gain of Theorem S over the textbook argument is the
   dependence on δ (1/sqrt(log(1/δ)) instead of δ), obtained by using the two-dimensional set of
   multipliers and the small-prime sieve.

## Part 2. Audit of C-phase3-subsets.md

### 2.1 Theorem S as written by C (§3.1-3.2)

| item | verdict | remarks |
|---|---|---|
| (a) pigeonhole, Voronoi counting, J and G = 4J² | CORRECT | identical to my derivation; |Γ| ≥ π(J-μ)²/A and the upper count π(R+J|z_0|+μ)²/A are both right; β = γ' - γ, 0 < |β| ≤ 2J |
| (b) D(S) ≥ Q_G(λ²R²) | CORRECT | injectivity as in Part 1.2; holds for every finite R (no asymptotics) — confirmed by 120 brute-force cases |
| (c) asymptotics, V_𝒪(G) | CORRECT | local factors: split and ramified (1 - 1/p), inert (1 - 1/p²); needs "norm of an element = norm of an ideal", i.e. class number one |
| "G ≤ 26/δ for Z[i], t = 1/2" | CORRECT | 4J² -> 16(1+sqrt(πδ/2))²/(πδ) ≤ 25.86/δ. Note 4J² can be < 26 (δ near 1); harmless because Q_G is decreasing in G: simply *define* G = 26/δ |
| V sqrt(log G) ≥ 0.527 (Z[i]), 0.631 (Z[ω]) on [26, 10^6]; ≥ 0.451, 0.524 on [3, 10^6]; limits 0.5532, 0.6617 | CORRECT | recomputed (`p4_VG2.gp`): 0.52700 at G = 41; 0.63190 at G = 43; 0.45107 at G = 5; 0.52407 at G = 3; values at 10^7: 0.553169, 0.661665. Extended Z[i] to 10^7: minimum unchanged |
| D(S) ≥ (0.10 - o(1))|S|/sqrt(log(26/δ) log|S|), θ(δ) = 0.103/sqrt(log(26/δ)) | CORRECT | b·0.527/4 = 0.1007; 0.1007/0.9730 = 0.1035 |
| "for smaller δ the constant is 0.105 by Mertens" | CORRECT-AFTER-FIX | true only as δ -> 0 (limit 0.10569); for a *given* δ < 2.6·10^-5 nothing explicit is proved. Say "0.1057 - o_{δ->0}(1)" |
| Z[ω] "same with other constants" | CORRECT-AFTER-FIX | for Z[ω], t = 1/2: 4J² -> 19.44/δ at δ = 1 (A = √3/2, μ = 1/√3), and on [19, 26) V sqrt(log G) dips to 0.6102 (G = 19). Either take G := 26/δ (then 0.631, constant b_ω·0.631/4 = 0.1008) or quote 0.610 |
| "every class-number-one imaginary quadratic *order*" (§0 item 2, Thm 5.8(c)) | CORRECT-AFTER-FIX | §3.1 states and proves it for the *maximal* orders of the nine class-number-one fields. For non-maximal orders (Z[2i], Z[√-3], Z[√-7], ...) the Euler product of the norm set is different at primes dividing the conductor; the proof survives if only ν prime to the conductor are used (automatic once G ≥ conductor), with other A, μ. Write "ring of integers" or add that sentence |
| numerical checks quoted from `p3_theorem_check.log` | CORRECT | rerun, log identical |

Not a mistake but worth a sentence in the paper: (b) is a statement about *one* multiple of each rough norm; it
uses nothing about S beyond its cardinality and diameter, so the same proof gives the bound for S in any
convex window (replace the disc by the window and R + J|z_0| by a Minkowski sum).

### 2.2 §3.3, general CM model sets [PROOF-DRAFT]

Verdict: **the tag PROOF-DRAFT is right; NOT-CHECKED as a proof.** What I checked: the pigeonhole in the
polydisc window (J^{2g} ≍ 1/δ, λ^{2g} ≍ δ) is the same argument; N_{F/Q}(N_{K/F}β) = Π|σ_jβ|² ≤ (2J)^{2g} = G, so the
ideal (N β) is G-smooth and the rough ideal (ν)N𝔞^{-1} is recovered from (m); ν is then determined up to a
unit ε of F with 1/2 ≤ σ_j(ε) ≤ 2, and u_F = 1 for Q(√2), Q(√3), Q(√5) (fundamental totally positive units
5.83, 3.73, 2.62 > 2). Unwritten and needed: (i) a lower bound of the right order for the number of ν in the
box that are relative norms *of elements of 𝔞* (not only of ideals; class and unit-index conditions) with
the rough condition; (ii) uniformity in the box shape. Statements depending on it (§0 item 2 last sentence,
§4.1 "Theorem S gives η_K = c(K)/sqrt(log(2/δ))", Thm 5.8(c) last clause) must keep the tag. §0 item 2 says
"The same proof gives ... for every CM model set" without the tag in that sentence: add it.

### 2.3 Prop. 2.1, the class-level inequality at one unramified prime

Verdict: **CORRECT** (including the equality cases).
- Densities: inert p: a nonzero class has density (p+1)/p², p | ν has density p^-2 (then p² | ν, z ≡ 0).
  Split p: nonzero class 1/p, v_p = 1: (p-1)/p², v_p ≥ 2: p^-2 and then ν/p² is again a norm so z ≡ 0 works.
  Equidistribution over nonzero classes: the twist by ψ mod p is sqrt(L(s,ψ)L(s,ψχ)) × holomorphic, and
  ψχ is nontrivial because p ∤ d_K. Correct.
- Inert: |C| ≤ |C - C| ≤ 1 + j(p+1) = p² f. Equality forces |C - C| = |C| (C a coset of a subgroup H) and
  |H| = 1 + j(p+1) | p², so H = 0 or everything. Correct.
- Split, i = 0: κ ≤ (1 + j(p-1))/p² ≤ f, equality iff |C| = 1. Split, i = 1: the j = 0 case (all differences
  isotropic ⇒ one line) is right; for j ≥ 1, |C - C| ≤ (j+2)p - j - 1 < ((j+2)/(j+1))|C| ≤ (3/2)|C| and
  Freiman's 3/2 theorem (|A - A| < (3/2)|A| ⇒ A - A is a subgroup; valid in any abelian group) give
  H = F_p², j = p-1, contradiction. The same chain with |C| = (j+1)p gives the equality cases. Correct.
- Brute force of the combinatorial statement (`p4_prop21.py`): exhaustive for p = 2 (Z[ω]), p = 3 (Z[i] inert,
  Z[√-2] split); 43 000-60 000 random and structured sets for p = 5, 7 (inert and split): no set with
  f* < κ, equality exactly for the cosets of ideals; least f*/κ over other sets 1.333, 1.125, 1.125, 1.042,
  1.021 (whole space minus a point) — the first three equal C's 1.33, 1.125 (and m = 2, 3 rows of §1.3).
- Scope, as C says: f* is an *upper* bound for D(S_R)/D(disc); "D(S_R) ~ f* × ..." is not proved. So Prop. 2.1
  is evidence that one-prime congruence constructions cannot beat ideals, nothing more. The remark (2) on
  composite moduli (Erdős-Ko-Rado) is HEURISTIC and tagged so.

### 2.4 §5 (paper-ready section): statement-by-statement

| statement | verdict | remarks |
|---|---|---|
| Conventions (g(k) with "at most k", finite, Ext(k) nonempty, [K:F] = 2) | CORRECT | |
| Prop. 5.1(a) | CORRECT | "an infinite semialgebraic set contains non-algebraic points": it has positive dimension, hence uncountably many points; no Tarski-Seidenberg needed for that. Collinear extremizers do not occur for k ≥ 2 (k+1 < g(k)); k = 1 is the triangle |
| Prop. 5.1(b), (c) | CORRECT | 16·Area² = 2Σa²b² - Σa⁴ is rational for rational squared sides; consistent with K = F(√-q), q = 4·Area² |
| Cor. 5.2, first sentence (E∃(k) ⇔ g_Λ(k) = g(k); E∀(k) ⇔ every extremizer in the lattice) | CORRECT | with the "at most k" convention |
| Cor. 5.2, "Target 5 is the weak, Target 6 the strong Erdős-Fishburn conjecture for large k" | **CORRECT-AFTER-FIX** | **this is the one remaining silent use of g(k-1) < g(k).** Erdős-Fishburn and the literature define a k-distance set by *exactly* k distances and g(k) accordingly (checked: Wei, Electron. J. Combin. 19(4) P38, states "exactly k different distances", Conjecture: "for every k ≥ 3 some g(k)-point subset of L_Δ has exactly k distances", and "every" for k ≥ 7; Zbl review of E-F agrees on k ≥ 7). With g_=(k) := max over exactly k and g(k) = max_{j ≤ k} g_=(j): if g(k-1) < g(k) then g_=(k) = g(k), the two families of extremizers coincide and E∃(k), E∀(k) are literally the E-F statements; if g(k-1) = g(k), the E-F statement at k is about sets with exactly k distances and g_=(k) ≤ g(k) points, which E∃(k)/E∀(k) do not address (and g_=(k) = g(k) is not known either). Fix: add "for every k with g(k-1) < g(k) (true for k ≤ 8; expected always; if it fails at k the E-F statement at k is about a different family)", or state Targets 5-6 as "the at-most-k form of". §5.6's last sentence "nothing above changes" is true for the theorems but not for this identification |
| "they conjectured E∃(k) for k ≥ 3 and E∀(k) for k ≥ 7" | CORRECT | confirmed from Wei's paper (secondary) and Zbl; original still not read. Sheffer's survey quotes a different E-F conjecture ("for infinitely many n an n-point subset of the triangular lattice minimizes the number of distances"); do not conflate |
| "for 3 ≤ k ≤ 8 a lattice extremizer exists" | CORRECT | k = 6: Wei's Fig. 1 is a 13-point lattice set; k = 7, 8 rest on this repository |
| Prop. 5.3 | CORRECT | all implications only need Ext(k) ≠ ∅ |
| Small-k paragraph | CORRECT | 12-gon + centre: chord of two steps equals the radius, so 6 distances, 13 points; nonagon 4; 13-gon 6. (Q∀(1) holds and Q∃(2) fails: consistent with what is said) |
| Thm 5.4(a) | NOT-CHECKED here | audited in phase 2 |
| Thm 5.4(b) | CORRECT | collinear S has ≥ |S| - 1 distances; |S| > 2D gives three points of S on a circle about x; the refined bound is the corrected Prop. 1.7 of my phase-2 audit |
| Thm 5.4(c) | CORRECT | k ≤ (c_0/θ + o(1)) n/sqrt(log n) needs log n ~ log k (Guth-Katz), stated |
| Thm 5.4(d) | CORRECT | |P ∪ {x}| = g(k) + 1; no monotonicity |
| Thm 5.5, 5.6 | NOT-CHECKED here | wording agrees with the corrected statements of R-phase2-rigidity-audit (classes may be permuted in (E); "at least [F:Q] twins") |
| Thm 5.7(b) | CORRECT | from 5.4(b); 2c_0 = 1.409 |
| Thm 5.8(a) constants 0.7045, 0.9730 | CORRECT | b·4/π = 0.97304; b_ω·2√3/π = 0.70451. The other bounds NOT-CHECKED here (phase-3 audit) |
| Thm 5.8(b) | NOT-CHECKED here | phase-3 audit |
| **Thm 5.8(c): "D(S) ≥ (0.105 - o(1)) |S|/sqrt(log(26/δ) log|S|)"** | **CORRECT-AFTER-FIX** | **constant should be 0.10** (0.1007), as in §3.1 and §0. 0.105 is only the δ -> 0 limit; what is proved at δ = 26/41 is 0.10069, at δ = 26/29 0.10111. Also "order" -> "ring of integers" (above), and keep PROOF-DRAFT for CM |
| Thm 5.9, 5.10 | NOT-CHECKED | conditional on Price / B-phase2; only the logic "5.4(c) puts 0.71 g(k) sets under D ≤ n/sqrt(log 2n)" checked: correct since 0.71 > c_0 |
| Prop. 5.11(a), (b) | CORRECT-AFTER-FIX | arithmetic right (0.7045/0.973 = 0.724, /1.026 = 0.687, /0.9 = 0.783, 0.783/1.551 = 0.505). Quantifier gap: MS and MS4 give n_0(K, 𝔞, δ) for the *balanced* model sets M(𝔞, R), while Theorem 5.10 supplies S of density ≥ δ_0 in M' = (1/m)𝔞 ∩ W with W a box of parameter ≤ T*. To apply MS4 uniformly one needs: finitely many ideals 𝔞 up to K^× (true: class group, after moving the scalar into the window) and windows of bounded eccentricity inscribed in balanced ones at a density cost depending only on T*. One sentence, but it must be there, otherwise "n_0(K, 𝔞, δ)" is not uniform over the P's |
| Prop. 5.11(c), (d) | CORRECT | |
| Table 5.5 | CORRECT-AFTER-FIX | row 2 "bounded degree, finite list of fields": Target 2 as defined (B_{d_0}) is bounded degree only; the finite list is the stronger conclusion of Thm 5.10. Either define Target 2 with the list or drop it from the row |
| §5.6 | CORRECT | g = 3, 5, 7, 9, 12, 13, 16, 19 strictly increasing for k ≤ 8; I also see no proof of strict monotonicity in general. With the fix to Cor. 5.2, nothing in §5 uses it |

Search for other silent uses of g(k-1) < g(k) in §5: none found. 5.4(d), 5.5 ("conjugates of a k-extremizer
are k-extremizers": same n and same D ≤ k), 5.6 and 5.11 work with "at most k".

### 2.5 Reruns of `code/C/p3_*.py` (outputs in `code/R/p4_rerun/`)

| script | result |
|---|---|
| p3_theorem_check.py | log identical |
| p3_families.py | log identical |
| p3_quartic.py | log identical |
| p3_local.py | log identical (136 lines) |
| p3_anneal.py | see end of file |

## Part 3. Literature (19 Dec 2026; WebSearch, OpenAlex semantic search, alphaXiv full text)

I found **no statement of Theorem S** (D(S) ≫_δ |S|/sqrt(log |S|) for subsets of density δ of a lattice disc or
square), and no stronger one. What exists, precisely:

- Sheffer, *Distinct distances: open problems and current bounds* (arXiv 1406.1949v3), §2: only the
  *upper* bound for lattice subsets ("every n-point subset of the c√n × c√n lattice is near-optimal"); the
  characterisation of near-optimal sets is Problem 2-3, open. No lower bound for dense subsets. It quotes
  Erdős-Fishburn as conjecturing that for infinitely many n an n-point subset of the triangular lattice is
  optimal.
- Cilleruelo-Sharir-Sheffer, *On lattices, distinct distances, and the Elekes-Sharir framework* (arXiv
  1306.0242): the √n × √n lattice shows Guth-Katz's energy bound is tight; n^{1-α} × n^α lattices have Θ(n)
  distances. Nothing on subsets.
- Erdős-Guy, *Distinct distances between lattice points* (Elem. Math. 1970): subsets of the grid with all
  distances distinct; different problem.
- Positive-density sets, infinite setting: Magyar (Israel J. Math. 164, 2008) and Lyall-Magyar (2020): for
  d ≥ 5, A ⊂ Z^d of positive upper density has Δ²(A) ⊃ q²Z ∩ [λ, ∞); no d = 2 analogue (false as stated there:
  squared distances in Z² are sums of two squares). Fish (Proc. AMS 146, 2018), Goswami (Bull. Aust. Math.
  Soc. 2026, arXiv 2601.03797), Goswami-Liu (arXiv 2609.06782, unrefereed): for E ⊂ Z² of upper Banach density
  ≥ δ, {xy : (x,y) in E - E} and {x² - y² : (x,y) in E - E} contain K(δ)Z. These are the *indefinite* forms;
  I found nothing for x² + y² on E - E, and their method (hyperbola measures with nonnegative Fourier
  transform) has no obvious definite analogue. Björklund-Bulinski (arXiv 1512.01719): indefinite forms in
  ≥ 3 variables. Rice, *Binary quadratic forms in difference sets* (arXiv 1810.03680): subsets of Z whose
  differences avoid values of a form; different problem. Palsson-Wang (arXiv 2610.10665v2, unrefereed):
  exponent-level results, as C says.
- The pigeonhole on dilates "some multiple j·z_0, j ≤ 1/δ, lies in S - S" is the classical recurrence
  argument (folklore; it underlies all of the above). Its use with multipliers from Z[i] and a small-prime
  sieve to get the factor 1/sqrt(log(1/δ)) instead of δ I did not find anywhere; but the search was by
  keywords and abstracts, MathSciNet was not available, and the argument is a few lines.

Recommended wording: "We did not find this statement in the literature; it follows from a standard
pigeonhole argument and Delange's theorem." No novelty claim beyond that. Erdős-Fishburn's original paper
(Discrete Math. 160 (1996) 115-125) has still not been read by anyone in the campaign; the conjecture is
quoted from Wei's paper and the Zbl review. If Alon can supply the PDF, the wording in Cor. 5.2 (exactly k;
k ≥ 3 / k ≥ 7) should be checked against it.

## Files (`../code/R/`)

- `p4_VG.gp` -> `p4_VG.log`: V(G), the constant b V(G) sqrt(log G)/4 for 26 ≤ G ≤ 60 and its minimum to 10^7.
- `p4_VG2.gp` -> `p4_VG2.log`: minima of V_𝒪(G) sqrt(log G) for Z[i] and Z[ω] on the ranges C quotes.
- `p4_theoremS_test.py` -> `p4_theoremS_test.log`: brute-force test of Theorem S (a), (b), 120 cases.
- `p4_prop21.py` -> `p4_prop21.log`: brute-force test of Prop. 2.1.
- `p4_rerun/`: reruns of C's five phase-3 scripts.

### Addendum to 2.5

- p3_anneal.py: log identical except the two timing lines (37 s / 35 s against 36 s / 34 s).
- p3_theorem_check.py prints to stderr `RuntimeWarning: overflow encountered in scalar multiply` at line 54
  (`pk *= p*p` with numpy 64-bit integers, p up to 10^7: p^3 overflows). The loop exits or marks nothing in
  the cases I traced, and the output is right: its Q_1(X) for X = 10^5, 10^6, 10^7 is 24028, 216341, 1985459, equal to the
  known counts of sums of two squares (OEIS A164775, n ≥ 1, as I remember them; the agreement of three
  seven-digit values is not an accident). Cosmetic fix: `pk = int(p)` before the loop. No result changes. Verdict on the script: CORRECT,
  with a harmless warning that should be removed before the code is published.
