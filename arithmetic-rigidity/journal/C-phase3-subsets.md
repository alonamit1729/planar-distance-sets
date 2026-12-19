# Investigator C, phase 3: subsets of model sets (conjecture MS), and the targets with their quantifiers

Written 19 Dec 2026 (phase 3, one sitting, about 2.5 h). Scripts and logs: `../code/C/p3_*` (list in §7).
Tags: [PROVED] = full proof below, not yet seen by the reviewer; [PROOF-DRAFT] = one named standard step
not written; [COMPUTED]; [HEURISTIC]; [CONJECTURE]; [FAILED]; [SOURCE-CLAIM].
Notation as in phase 2: K conjugation-stable of degree 2g, F = K ∩ R, N = N_{K/F} (N(z) = |z|^2 at the
identity place), M = M(𝔞, R) = 𝔞 ∩ W_R a model set, c_K its constant (D(M) ~ c_K |M|/sqrt(log |M|)),
c_0 = c_{Q(√-3)} = 0.70451. For S ⊂ M: δ = |S|/|M| its density, y(S) := D(S) sqrt(log |S|)/|S|.

    MS(K, θ): every S ⊂ M(𝔞, R) with |S| ≥ δ|M| has D(S) ≥ (θ c_K - o(1)) |S|/sqrt(log |S|),
              o(1) -> 0 as |M| -> ∞ for fixed K, 𝔞, δ.

## 0. Summary

1. **Counterexample search: nothing beats (ideal) ∩ (disc).** [COMPUTED] About 45 families of subsets of
   Z[i]- and Z[ω]-discs (n up to 2·10^5) and 20 of the Q(ζ12) model set (n up to 2.7·10^4, and 2·10^5 for
   thickened subfield sets), exact D by FFT. Sub-discs and ideals reproduce the disc's value to within
   0.1% (ratio to a disc of the same cardinality 0.998-1.003 for n > 10^3); **every other family is worse by
   a factor ≥ 1.03** (hexagonal window in Z[ω]: 1.033; square window: 1.09-1.30; non-maximal orders:
   1.45-2.3; two cosets of an ideal: 1.47-5.8; random or Bohr subsets: 1.9-9; annuli: 1.9-87). Exhaustive
   search over all unions of residue classes mod 2, 3, 4 and annealing mod 5, 6, 7, 10, 13 (Z[i]) and
   mod 5, 6, 7 (Z[ω]): the minimum of (proportion of norms)/(proportion of points) is attained by
   cosets of ideals only, and is never below 1. Annealing over arbitrary subsets of density 1/2 and 1/3
   of a small disc never went below the best window subset. No subset of the Gaussian disc below
   0.973 (asymptotically), no positive-density subset of the Q(ζ12) model set below its 1.55.
   **Thick subfield sets are bad**: (Z[ω]-disc) + i·B with |B| = 2..37 has y = 2.7-3.7 and growing
   (D ≈ |S|: the sqrt(log) saving is lost entirely), against 0.77 for B = {0}. So the subfield
   competitor exists only at density 0, where MS does not apply.
2. **Proved subset theorem (Theorem S, §3).** [PROVED for Z[i], Z[ω] and every class-number-one imaginary
   quadratic order; PROOF-DRAFT for general CM model sets] If S ⊂ Z[i] ∩ (disc of radius R) has
   |S| = δπR^2, then for every 0 < t < 1, as |S| -> ∞ with δ fixed,

       D(S) ≥ (1 - o(1)) · b · V(G) · t^2 · |S| / sqrt(log |S|),     G = 6.5 / ((1-t)^2 δ),

   b = 0.7642 (Landau-Ramanujan), V(G) = (1/2) Π_{p ≤ G, p ≡ 1 (4)} (1 - 1/p) Π_{p ≤ G, p ≡ 3 (4)} (1 - 1/p^2)
   = (0.553 + o(1))/sqrt(log G). With t = 1/2: **D(S) ≥ (0.10 - o(1)) |S| / sqrt( log(26/δ) · log |S| )**.
   This is MS(K, θ) with θ = θ(δ) ≍ 1/sqrt(log(2/δ)): the right power of log n for every positive density,
   by a two-line pigeonhole (multiples of small differences) and a sieve by small primes that makes the
   norm determine the difference. The elementary bounds of phase 2 were n/log n (Cauchy-Schwarz) and
   n/(log n)^0.69. The same proof gives θ(δ) ≥ c(K)/sqrt(log(2/δ)) for every CM model set.
   Not found in the literature in a short search (§6); no novelty claimed.
3. **The loss sqrt(log(1/δ)) is intrinsic to that method** [HEURISTIC, §3.4], and the application needs
   θ independent of δ (δ = exp(-O(e^{T*}))), so Theorem S does not give Target 4.
4. **Local evidence for MS(K,1)** [PROVED, §2.2]: for S = {z in disc : z mod p in C}, p a split or
   inert prime, (proportion of norms that can occur in N(S-S)) ≥ (density of S), with equality only for
   cosets of ideals. This is the p-adic companion of phase 2's Brunn-Minkowski inequality at the
   archimedean places. Composite moduli: computed only.
5. **View of MS** (§4). MS(K,1) is probably true for every fixed δ (I would say 0.85), MS(K, 0.46) for
   degree ≥ 4 almost certainly (0.95); it is false if δ -> 0 like a power of 1/|S| (subfield sets, loss
   factor 0.454 in Q(ζ12)), and Theorem S shows the loss is at most sqrt(log(1/δ)). A proof with θ
   independent of δ is a Sárközy-type theorem for the "one-sided sieve" set of differences, with
   Freiman-type structure on the side; I do not have it.
6. **Task 2** (§5): a paper-ready section with the six targets, their quantifiers, equivalences and
   the conditional reductions, with the reviewer's fixes applied. One point changed: the statements
   are phrased with "at most k distances", so that **g(k-1) < g(k) is not used anywhere**. I could not
   prove strict monotonicity of g for all k and I do not think it is a one-line fact (§5.6).

---

## 1. Counterexample search  [COMPUTED]

### 1.1 Method

D(S) = #N((S - S) \ 0) exactly: indicator of S on a grid, autocorrelation by FFT (support = S - S), then
the distinct values of the norm form on the support. For Q(ζ12): z = a_0 + a_1 ζ + a_2 ζ^2 + a_3 ζ^3,
N(z) = u + v√3 with u = Σ a_k^2 + a_0 a_2 + a_1 a_3, v = a_0 a_1 + a_1 a_2 + a_2 a_3, four-dimensional FFT.
Because y(disc) converges slowly (1.04 at n = 10^4, 1.02 at 2·10^5 for Z[i], limit 0.973), each subset is
compared with **the disc of the same lattice with the same number of points** ("ratio"): MS(K,1) predicts
ratio ≥ 1 - o(1), a counterexample to MS(K,θ) would show ratio < θ.

### 1.2 Square and triangular lattices (`p3_families.py`, `p3_families.log`; ambient radius 240)

| family (subset of the disc of radius 240) | Z[i]: n, y, ratio | Z[ω]: n, y, ratio |
|---|---|---|
| the disc | 180917, 1.0217, 1 | 208933, 0.7441, 1 |
| sub-disc of radius R/2, centred or not | 45225, 1.0302, 1.000 | 52219, 0.7504, 0.999 |
| ideals of norm 2, 5, 9, 25, 65 / 3, 4, 7, 91 | 1.0255 ... 1.0527, **0.996-1.000** | 0.7493 ... 0.7771, **0.999-1.003** |
| hexagonal window | 149483, 1.1171, 1.092 | 172083, 0.7697, **1.033** |
| square window | 114921, 1.1110, 1.085 | 132745, 0.9687, 1.299 |
| "kagome" (remove one coset of (2)) | - | 156695, 0.9804, 1.316 |
| three of the four classes mod 2 (a, b not both odd) | 135673, 1.3457, 1.315 | - |
| non-maximal orders Z+2iZ, Z+3iZ, Z+5iZ / Z+2ωZ, Z+3ωZ | 1.452, 1.598, 2.026 | 1.934, 2.196 |
| honeycomb (two cosets of (√-3)) | - | 139320, 1.0968, 1.471 |
| two cosets of the ideal (2+i) | 72368, 2.4551, 2.390 | - |
| union of two conjugate ideals = {N(z) ≡ 0 mod 5 resp. 7} | 65157, 2.7091, 2.635 | 55423, 2.6385, 3.515 |
| N(z) a nonzero square mod 5 / mod 7 | 57856, 3.0324, 2.947 | 76752, 1.9379, 2.588 |
| sector of angle π/3 | 30277, 1.5109, 1.463 | 35063, 1.0984, 1.458 |
| ellipse 1 : 2, half disc | 1.543, 1.708 | 1.690, 1.820 |
| annulus 0.7R..R, 0.95R..R, R-1..R | 1.898, 9.06, 85.3 | 1.898, 9.08, 87.3 |
| strips |y| ≤ R/10, |y| ≤ 2 | 2.627, 2.622 | 3.408, 3.577 |
| random subset, density 1/2, 1/10 | 1.935, 8.87 | 1.937, 8.93 |
| Bohr set ‖√2 a + √5 b‖ < 1/8 | 45255, 3.7033, 3.594 | 52241, 2.7924, 3.719 |
| sumsets 5Z[i] + {0,1}, + {0,1,2}, + {0,1,i,1+i} | 2.66, 3.28, 2.50 | - |
| z with ω(N z) ≥ 3; z a prime power | 2.141, 5.26 | 2.459, 5.30 |

(The full log has both radii 60 and 240 and a few more rows. At R = 60 two ideals of norm 65 and 91,
n = 177 and 151, show ratio 0.973 and 0.986: interpolation noise of the reference curve at n < 200; at
R = 240 the same ideals give 0.996 and 1.003.)

Reading. (i) Ideals and sub-windows are exactly neutral, as they must be (similar copies). (ii) Every
departure from "ideal ∩ disc" costs a definite factor: the shape (isodiametric inequality: the hexagon
costs 3.3%, the square 9-30%), a non-ideal sublattice, a union of cosets, any set whose difference set
is not norm-saturated. (iii) Sets built to have differences with many prime factors (last row) or
norms in few residue classes are bad: the difference set of a dense set does not inherit multiplicative
restrictions imposed on the points.

### 1.3 Unions of residue classes: the local problem (`p3_local.py`, `p3_local.log`)

For C ⊂ (Z/m)^2 let S_C = {z in the disc : z mod m in C}; κ = |C|/m^2 is its density, and N(S_C - S_C)
is contained in the set of norms represented by the classes of C - C; let f be the proportion of the
norms ≤ X_0 so represented. Then y(S_C)/y(M) ≤ (f/κ)(1 + o(1)), so **ρ(C) := f/κ < 1 would refute
MS(K,1)**, and a family with ρ -> 0 would refute MS(K, θ) for every θ.
- Exhaustive, m = 2, 3, 4 (all 7, 255, 32767 subsets containing 0; X_0 = 30000): min ρ = 1.000 (C = everything);
  next the cosets of ideals (ρ = 1.04-1.07 = 1 up to the finite-X_0 bias sqrt(log X_0/log(X_0/N𝔮)) > 1);
  the smallest ρ over non-ideals is 1.33 (m = 2), 1.125 (m = 3), 1.067 (m = 4), in each case
  "everything minus one class".
- Annealing with |C| ≤ m^2/2, m = 5, 6, 7, 10, 13 (Z[i]), 5, 6, 7 (Z[ω]), 24 starts each, X_0 = 8000: the
  only local minima with ρ < 2 are ideals (ρ = 1.13-1.28, finite-X_0 bias again) and ideals minus a
  class (ρ = 1.35 mod 13); the best other sets are Z·(1-i) mod 6 (ρ = 1.79) and sets with f = 1 and κ just
  below 1/2 (ρ = 2.0-2.08), where most runs end. **No C with ρ < 1.**
  Here f is computed from actual representations (norms ≤ X_0 of some z in a class of C - C), not from
  residues of norms.

### 1.4 Arbitrary subsets of fixed density (`p3_anneal.py`, `p3_anneal.log`)

Z[ω] disc of radius 9 (N = 301, D = 100) and Z[i] disc of radius 8.5 (N = 225, D = 104); subsets of exactly
N/2 and N/3 points; reference = the best set of the form "the n points nearest to c" in the lattice or in
an ideal of norm ≤ 5 (169 centres). Reference D: 53, 37 (Z[ω]); 55, 39 (Z[i]). Annealing started at the
reference never improved it (200000 swap proposals at low temperature); from random starts (600000
proposals) it reached 59-60, 44-47 (Z[ω]) and 57-60, 40-41 (Z[i]), always above the reference (closest:
40 against 39). At these sizes this only says that the window sets are local optima and that
nothing obviously better is nearby.

### 1.5 The quartic field Q(ζ12) (`p3_quartic.py`, `p3_quartic.log`)

Model sets |z|, |σz| ≤ R: y = 1.3545, 1.4610, 1.5253, 1.5117, 1.5204, 1.5306, 1.5405 for R = 3, ..., 9.5
(n = 267 ... 26941; limit 1.5513). Subsets of the R = 9.5 set (ratio to this curve at the same n; the
curve wobbles by ±4% for n < 5000, so only factors matter):

| subset | n | y | ratio |
|---|---|---|---|
| sub-window R/√2; unbalanced sub-window (R, R/2); ball window | 6685; 6697; 13429 | 1.535; 1.512; 1.486 | 1.011; 0.996; 0.971 |
| ideals of norm 4, 13, 16 | 6685; 2053; 1681 | 1.535; 1.447; 1.461 | 1.011; 0.949; 0.967 |
| non-ideal sublattices Z[ω]+2iZ[ω], Z[i]+2ωZ[i] | 6781; 6749 | 2.452; 3.557 | 1.615; 2.343 |
| half window; random half | 13471; 13598 | 2.896; 2.948 | 1.892; 1.926 |
| two cosets of the prime above 13 | 4127 | 8.842 | 5.845 |

The three values 0.95-0.97 are finite-size effects, not gains: an ideal 𝔮 = (q) cut by W_R is *similar*
to the model set with radii R/|q|, R/|σq| (phase 2, Prop. 1.1(d)), i.e. it is itself a model set of 2053
resp. 1681 points with another window shape, and all of them have the same limit 1.5513 (phase 2:
radii 1 : 0.5 against 1 : 1 at n = 10^6, 1.5620 against 1.5617). No subset approaches 0.7045 or even 1.4.

**Subfield sets and their thickenings.** A = Z[ω]-disc of radius 40 (5815 points) has y = 0.7655 (its own
constant c_0, as a subset of Q(ζ12) of density 0). A + iB:

| B | n | D | y |
|---|---|---|---|
| {0} | 5815 | 1512 | 0.7655 |
| {0, 1} | 11630 | 13137 | 3.456 |
| 3·{0, 1, w, 1+w} | 23260 | 24655 | 3.361 |
| Z[ω]-disc of radius 1, 2, 3 (7, 19, 37 points) | 40705, 110485, 215155 | 36272, 113184, 230231 | 2.903, 3.491, 3.750 |

D ≈ |S| for every B ≠ {0}, and y increases with n and with B. Explanation [PROVED, elementary]: for
a in A - A, b in B - B, N(a + ib) = |a|^2 + |b|^2 - 2 Im(b ā) = (rational part) + (2/√3) Im(ā b)·√3, and for
fixed b ≠ 0 the pair (|a|^2, Im(ā b)) determines a up to two choices; so D(A + iB) ≥ |A - A|/2 ≈ 2|A| as soon
as B has two points: the second coordinate of the norm in F = Q(√3) separates the differences.
Quantified trade-off: the pure subfield set has density ≍ 1/|S| in any model set that contains it (a
rank-2 lattice in a rank-4 lattice: box parameter e^T ≍ |S|, unbounded); thickening it to density δ > 0
(B a disc of radius sqrt(δ) R) gives D ≳ δ^(-1/2) |S|/sqrt(log) [HEURISTIC count of norms in the region
u ≤ 4R^2, |v| ≤ 8 R r], worse than the full model set. **There is no interpolation between the subfield
set (factor 0.454) and positive density.** (In the application the box set S cannot be a subfield set
anyway: K(S) = K_box, phase 2 Prop. 6.3.)

---

## 2. Why congruence constructions cannot win

### 2.1 The mechanism  [HEURISTIC]

D(S) = number of norm fibres met by Φ = S - S. A typical norm ν has r(ν) ≈ (log x)^0.35 preimages,
spread over all residue classes and all directions compatible with ν; so a fibre is missed by Φ only if
Φ is thin in a way aligned with the norm: (a) archimedean, |z| small: a sub-window; (b) p-adic, z in
an ideal; (c) a subfield. For such Φ the count of fibres met is proportional to the measure of Φ
*divided by the local fibre measure*, and the fibres of N over a split prime are not uniform: on
Z_p × Z_p, N(u,v) = uv, the fibre over ν has measure ∝ v_p(ν) + 1. A set Φ concentrated where v_p(N z) ≥ 1 for
many split p (for example {z : p | N(z)} = 𝔭 ∪ 𝔭̄, Haar measure 2/p - 1/p^2, norm measure 1/p) would have
half as many norms per point for each such prime. The point of §2.2 is that such a Φ is never a
difference set, except inside a single ideal coset.

### 2.2 Local inequality at one prime  [PROVED; uses Freiman's 3/2-theorem]

Let K be imaginary quadratic with class number one, 𝒪 = 𝒪_K, p a rational prime unramified in K,
C ⊂ 𝒪/p𝒪, κ = |C|/p^2, S_R = {z in 𝒪, |z| ≤ R, z mod p in C}, so |S_R| ~ κ |𝒪 ∩ B_R|. Call a norm ν
*admissible* for C if its residue data allow a representation in C - C: p ∤ ν and ν mod p in N(C - C); or
v_p(ν) = 1 (p split) and C - C contains a nonzero isotropic vector; or p^2 | ν. Let f*(C) be the asymptotic
proportion of admissible norms. Then N(S_R - S_R) consists of admissible norms: D(S_R) ≤ f*(C)·#{norms ≤ 4R^2}.

**Proposition 2.1.** f*(C) ≥ κ(C), with equality iff C is a coset of an ideal of 𝒪/p𝒪.
So the residue-class upper bound for D(S_R) never falls below (density of S_R) × D(disc), and it
equals it only for ideals. (That D(S_R) is asymptotically *equal* to the admissible count, i.e. that a
typical admissible norm has a representation in each compatible class, is the normal-order statement
of phase 2 §2 Step 3 [PROOF-DRAFT]; in §1.3 the true proportion f was computed, not f*.) Below f = f*.

Proof. Norms are equidistributed among the nonzero classes mod p (twisting the generating series
B(s) by a nontrivial character mod p gives sqrt(L(s,ψ)L(s,ψχ)) × holomorphic, no pole: Delange).
*p inert:* 𝒪/p = F_{p^2}, N: F_{p^2}^× -> F_p^× has fibres of size p+1; a nonzero class of norms has density
(1 - p^-2)/(p-1) = (p+1)/p^2; the norms divisible by p are p^2·(norms), density p^-2, and are represented
by z ≡ 0. If N(C - C) meets j nonzero classes, f = (j(p+1) + 1)/p^2 and |C| ≤ |C - C| ≤ 1 + j(p+1). So f ≥ κ.
*p split:* 𝒪/p = F_p × F_p, N(u,v) = uv; a nonzero class has density 1/p and p-1 preimages; the isotropic
vectors are the 2p-1 points of the two lines 𝔭, 𝔭̄; norms with v_p = 1 (density (p-1)/p^2) need a
nonzero isotropic residue, norms divisible by p^2 (density p^-2) are represented by z ≡ 0, or by any
isotropic residue. Let j be the number of nonzero classes met and i = 1 if C - C contains a nonzero
isotropic vector, else 0. Then f = j/p + i/p + (1-i)/p^2.
If i = 0: |C| ≤ |C - C| ≤ 1 + j(p-1), κ ≤ j/p + 1/p^2 = f.
If i = 1: f = (j+1)/p; suppose |C| > (j+1)p. If j = 0 all differences are isotropic; two nonzero
differences c_1 - c_0, c_2 - c_0 on different isotropic lines would give a non-isotropic c_2 - c_1; so C
lies in one line, |C| ≤ p, contradiction. If j ≥ 1: |C - C| ≤ 1 + j(p-1) + 2(p-1) < (j+2)p <
((j+2)/(j+1)) |C| ≤ (3/2)|C|, so C - C is a subgroup H and C lies in a coset of H (Freiman: |A - A| <
(3/2)|A| implies A - A is a subgroup); |H| ≥ |C| > 2p forces H = F_p^2, j = p-1, |C| ≤ p^2 = (j+1)p,
contradiction. Equality cases: read off. ∎

Remarks. (1) The proof uses only |C - C| ≥ |C|, the fibre sizes, and the rigidity of sets with small
difference set: the same three ingredients as the archimedean statement vol(Sq(W - W)) ≥ (4/π)^g vol(W)
(phase 2, Prop. 3.1). MS(K,1) is the assertion that these local inequalities multiply: an "adelic
Brunn-Minkowski inequality for the norm map on difference sets". [CONJECTURE]
(2) For composite moduli the three ingredients do not suffice as they stand (fibre sizes over a class
that is 0 modulo several split primes multiply, 2^k), and intersecting-family constructions
(C = points lying in 𝔭_i for all i in a set of a t-intersecting family) come to mind. For those, the
product-measure Erdős-Ko-Rado theorem (the measure of an intersecting family is at most max p_i when
all p_i ≤ 1/2) says the dictator, i.e. a single ideal, is optimal [HEURISTIC; not written]. Computed: no
example for m ≤ 13 (§1.3).

---

## 3. A proved theorem for subsets of positive density

### 3.1 Statement

Let 𝒪 = Z[i] or Z[ω] (or the ring of integers of any imaginary quadratic field of class number one), A_𝒪
the area of a fundamental cell (1, √3/2, in general sqrt|d_K|/2), μ the covering radius (1/√2, 1/√3),
b_𝒪 the Landau-Bernays constant (#{norms ≤ X} ~ b_𝒪 X/sqrt(log X); 0.7642, 0.6389), and

    V_𝒪(G) = Π_{p ≤ G split or ramified} (1 - 1/p) · Π_{p ≤ G inert} (1 - 1/p^2).

**Theorem S.** Let S ⊂ 𝒪 be contained in a disc of radius R (any centre), |S| = δ·πR^2/A_𝒪, 0 < δ ≤ 1.
Let 0 < t < 1, λ = t sqrt(πδ/A_𝒪), and J > (1 + μ sqrt(πδ/A_𝒪) + μ/R) / ((1-t) sqrt(πδ/A_𝒪)), G = 4J^2. Then
(a) [pigeonhole] for every z_0 in 𝒪 with 0 < |z_0| ≤ λR there is β in 𝒪, 0 < N(β) ≤ G, with β z_0 in S - S;
(b) D(S) ≥ Q_G(λ^2 R^2), where Q_G(X) = #{1 ≤ ν ≤ X : ν a norm of 𝒪, every prime factor of ν exceeds G};
(c) for fixed δ and t, as R -> ∞: D(S) ≥ (1 - o(1)) · b_𝒪 V_𝒪(G) · t^2 · |S| / sqrt(log |S|).

Since V_𝒪(G) sqrt(log G) -> 0.5532 (Z[i]) resp. 0.6617 (Z[ω]) [Mertens] and is ≥ 0.527 resp. 0.631 for all
26 ≤ G ≤ 10^6 (≥ 0.451 resp. 0.524 for 3 ≤ G ≤ 10^6) [COMPUTED], taking t = 1/2 (then G ≤ 26/δ for Z[i],
b t^2 · 0.527 = 0.1007):

    D(S) ≥ (0.10 - o(1)) |S| / sqrt( log(26/δ) · log |S| )        (S ⊂ Z[i] disc, density δ ≥ 26·10^-6),

i.e. MS(Q(i), θ(δ)) with θ(δ) = 0.103/sqrt(log(26/δ)); for smaller δ the constant is 0.105 by Mertens (not
checked numerically beyond G = 10^6). Same with other constants for Z[ω]. [PROVED]

### 3.2 Proof

(a) Let Γ = {γ in 𝒪 : |γ| ≤ J}. The Voronoi cells of the points of Γ cover the disc of radius J - μ, so
|Γ| ≥ π(J - μ)^2/A_𝒪. The translates S + γ z_0, γ in Γ, lie in 𝒪 ∩ (disc of radius R + J|z_0|), which has at
most π(R + J|z_0| + μ)^2/A_𝒪 points (disjoint Voronoi cells inside the disc of radius R + J|z_0| + μ). If
they were pairwise disjoint, |Γ||S| ≤ that number, i.e. (J - μ)^2 δ π R^2/A_𝒪 ≤ (R + JλR + μ)^2, i.e.
(J - μ) sqrt(πδ/A_𝒪) ≤ 1 + Jλ + μ/R, which contradicts the choice of J (λ = t sqrt(πδ/A_𝒪)). So
s + γ z_0 = s' + γ' z_0 with γ ≠ γ'; β = γ' - γ has 0 < |β| ≤ 2J and β z_0 = s - s'.
(b) Let ν ≤ λ^2R^2 be a norm with all prime factors > G, ν = N(z_0). By (a), m(ν) := N(β)·ν = |s - s'|^2 is
a squared distance of S, and N(β) is a positive integer ≤ G, so all its prime factors are ≤ G. Hence ν
is the largest divisor of m(ν) with no prime factor ≤ G: the map ν -> m(ν) is injective.
(c) The Dirichlet series of the norms with no prime factor ≤ G is B(s) Π_{p ≤ G} (local factor)^(-1), and
B(s)^2 = ζ_K(s) × (holomorphic and nonzero for Re s > 1/2) (phase 2, §2 Step 1), so by Delange's theorem
Q_G(X) ~ b_𝒪 V_𝒪(G) X/sqrt(log X) for fixed G; X = λ^2R^2 = t^2 |S|. ∎

[COMPUTED, `p3_theorem_check.log`] (1) V(G) sqrt(log G): 0.5285, 0.5455, 0.5516, 0.5532 at G = 10, 10^2,
10^3, 10^7 (Z[i]). (2) Q_G(X)/(b V(G) X/sqrt(log X)) at X = 10^7: 1.043, 0.993, 0.982, 0.963, 0.942 for
G = 1, 5, 13, 50, 200 (the usual slow convergence). (3) Part (a) checked on five explicit sets in the
disc of radius 60 (random of density 0.3 and 0.05, an ideal of norm 65, five random classes mod 8, an
annulus): no failure among 136-2636 values of z_0; the largest least N(β) was 1, 1, 65, 8, 1 (the ideal
of norm 65 needs N(β) = 65, as it must).

### 3.3 General model sets  [PROOF-DRAFT]

Let K be CM of degree 2g, M = 𝔞 ∩ W_R balanced, S ⊂ M of density δ. The same argument with
Γ = {γ in 𝒪_K : |σ_j γ| ≤ J for all j}, J^(2g) ≍_K 1/δ, z_0 in 𝔞 ∩ W_{λR}, λ^(2g) ≍ δ, gives β with |σ_j β| ≤ 2J and
β z_0 in S - S. Take ν = N(z_0) in F such that the ideal (ν) N𝔞^(-1) has no prime factor of norm ≤ G := (2J)^(2g)
and σ_j(ν) ≥ λ^2R_j^2/2 for all j. From m = N(β) ν the ideal (ν) is recovered (its cofactor (N β) has norm
≤ G), and ν itself up to a totally positive unit ε = N(β)/N(β') with both ν and εν in the box
[λ^2R_j^2/2, λ^2R_j^2]^g, i.e. 1/2 ≤ σ_j(ε) ≤ 2: at most u_F units, a constant of F (u_F = 1 for F = Q(√3), Q(√5),
Q(√2)). So D(S) ≥ (1/u_F)·#{such ν} ≍_K |S|/sqrt(log(2/δ) log |S|), given the asymptotic count of relative
norms in boxes with a fixed finite sieve condition (the same unwritten Hecke-character step as phase 2
§2 Step 4; for 𝔞 non-principal also the class condition). **So MS(K, c(K)/sqrt(log(2/δ))) holds for every
CM field** [PROOF-DRAFT].

### 3.4 What the method cannot do  [HEURISTIC]

The pigeonhole gives, for each small norm ν, *some* multiple aν in N(S - S) with a ≤ G ≍ 1/δ, and
nothing more (S an ideal of norm ≍ 1/δ shows that a ≍ 1/δ can be forced for most ν). A lower bound for
D(S) from this information alone is at most the minimum size of a set 𝓜 of integers such that every
norm ν ≤ X has a multiple aν in 𝓜, a ≤ G. Rough ν force #𝓜 ≥ Q_G(X) (what the proof uses); conversely
𝓜 = {q·ν' : ν' with no prime factor ≤ G, q in a set of G-smooth norms that is "G-multiplicatively
covering"} has size ≈ Q_G(X)·(covering cost), and the covering cost is between 1 and a power of
log log G times ... below sqrt(log G). So **from "a multiple of every small difference" one cannot get
more than (log log(1/δ))^O(1)/sqrt(log(1/δ)) of the truth**; a δ-uniform bound needs information on
*which* multiples occur, i.e. structure of S (in the ideal example the multipliers are the multiples of
one q, and then all norms qν' occur). Two attempts to use more [FAILED]: (i) Γ(z_0) = {β : β z_0 in S - S}
contains the full difference set S_x - S_x of a trace S_x of S on a coset x + z_0𝒪, a set of density δ in a
disc of radius 1/λ, so N(S - S) ⊃ N(z_0)·N(S_x - S_x): a self-similar recursion, but it needs the
*multiplicative structure* of the small distance sets, not their sizes; with sizes only it loses more
logarithms than it gains. (ii) Positive-definite weights: Σ_z w(z) ν_S(z) ≥ |S|^2 E[w] for w = u * ũ needs
supp w = U - U with few norms, i.e. a set U with few distances: circular (it is the pigeonhole
"some translate of U meets S in δ|U| points").

---

## 4. Conjecture MS: weakest useful form, evidence, view

### 4.1 The weakest form that gives Target 4

Inputs available conditionally (B-phase2, Theorem B2 with the [READING] constants): for every large P
with D(P) ≤ (c_0 + o(1)) n/sqrt(log n) there is S ⊂ P, |S| ≥ c'n (c' = 0.9 - o(1); 1 - κ under reading 1'), in a
box of parameter ≤ T*: S ⊂ M' = (1/m)𝔞 ∩ W, a model set of one of finitely many fields K_0, with density
δ ≥ δ_0(T*) > 0; K(P) = K(S) = K_0 (field robustness; a proper subfield coset has o(|M'|) points).

**MS4 (weakest form) [CONJECTURE].** For every conjugation-stable number field K of degree ≥ 4 there is
η_K > c_0/c' such that for every ideal 𝔞 and every δ > 0: every S ⊂ M(𝔞, R) with |S| ≥ δ|M| satisfies
D(S) ≥ η_K |S|/sqrt(log |S|) once |M| ≥ n_0(K, 𝔞, δ).
Then Target 4 follows as in phase 2, Prop. 6.3: D(P) ≥ D(S) ≥ η_K c' n/sqrt(log n) > (c_0 + ε) n/sqrt(log n).
- With c' = 0.9: η_K > 0.783, i.e. θ = η_K/c_K > 0.505 for Q(ζ12) (c_K = 1.551), > 0.43 for Q(ζ5), > 0.18 for
  sextic fields (c_K ≥ 4.3 computed). With c' -> 1: η_K > 0.7045, θ > 0.454: "no positive-density subset of a
  higher-degree model set does as well as the triangular lattice".
- Only the finitely many fields of the box theorem's list are needed, and only δ ≥ δ_0(T*).
- It is a statement with **a factor 2.2 of room** (quartic CM; more beyond), and S may be assumed to
  generate K. It is nevertheless δ-uniform, and that is the whole difficulty: Theorem S gives
  η_K = c(K)/sqrt(log(2/δ)), which is positive for every δ but below 0.78 already for δ < 0.5.
- For Targets 5-6 (after Target 4): MS(Q(i), θ) with θ c' · 0.973 > 0.7045 (θ > 0.724 for c' -> 1, 0.805 for
  c' = 0.9), MS(Q(√-m), θ) with θ > 0.687/c' for the other fields in the list (c_K ≥ 1.026), and nothing for
  Q(√-3). These have little room (38% and 46%).

### 4.2 Evidence and view

For MS(K,1) at fixed δ: (1) all families of §1, ratio ≥ 1 with equality exactly for ideal ∩ convex
rotation-invariant window; (2) Prop. 2.1 (local inequality at a prime, equality only for ideals) and
phase 2 Prop. 3.1 (archimedean); (3) phase 2 Prop. 6.2 (δ -> 1); (4) Moree-Osburn for full lattices
(g = 1); (5) Theorem S: the order of magnitude is right for every δ > 0, with θ(δ) ≥ c/sqrt(log(2/δ)).
Against uniformity as δ -> 0: subfield sets (δ ≍ 1/|S|, θ = c_0/c_K = 0.454 in Q(ζ12)); but §1.5 shows no
continuation of that family to positive density, and Theorem S caps the possible loss at
sqrt(log(1/δ)), far from what a power-density example could exploit.
My estimate: MS(K,1) for fixed δ is true (0.85); MS4 is true (0.95); neither is within reach of the
elementary method. What a proof would need [HEURISTIC]: let 𝒵 be the "one-sided" set of differences
(all prime factors from a set containing one prime of each conjugate pair of split primes, inert
primes to even... i.e. the set on which N is injective up to units; density ≍ 1/sqrt(log x), dimension-1/2
sieve). D(S) ≥ #(𝒵 ∩ (S - S)) for every choice of sides, and the claim is
#(𝒵 ∩ (S - S)) ≥ (1 - o(1)) (density of 𝒵) |S - S| for a suitable choice, with |S - S| ≥ (4^g - o(1))|S| for
sets not concentrated on a sublattice or a smaller window (and a density increment otherwise). The
first is a Sárközy-type statement (difference sets of dense sets meet a sparse multiplicatively
defined set in proportion) for a set with a pseudorandom majorant (Matthiesen's work on norm forms
[SOURCE-CLAIM, from memory]); the binary (two-point) nature makes it an L^2 Fourier problem, with major
arcs = ideals and sub-windows. The sharp constant additionally needs all sides simultaneously
(fibre counting, as in Prop. 2.1). I regard θ = 1/4^g-type constants as a realistic first goal (this is
what the crude estimate #{z in 𝒵 : ν_S(z) > 0} ≥ Σ_{𝒵} ν_S(z)/|S| gives once Σ_{𝒵} ν_S(z) ≈ (density)|S|^2 is known),
and note that 4^(-2) = 0.0625 is still far below the 0.46 needed.

---

## 5. Task 2: targets, quantifiers, equivalences  (section for the final paper)

Conventions. P is a finite planar set, D(P) its number of distinct distances, g(k) = max{|P| : D(P) ≤ k}
(finite: n ≤ C k log k by Guth-Katz, or n ≤ C k^2 elementarily). A **k-extremizer** is a set with |P| = g(k)
and D(P) ≤ k; Ext(k) is the set of their similarity classes (nonempty). K(P), F(P) as in §1 of the paper
(phase 1): K(P) = Q((z-a)/(b-a), conj) is a similarity invariant, F(P) = K(P) ∩ R is generated by the
ratios of squared distances, [K:F] = 2 for noncollinear P.

### 5.1 The six targets

For k ≥ 1 consider the statements
- A(k): every P in Ext(k) has K(P) a number field;  B_d(k): every P in Ext(k) has [K(P):Q] ≤ d;
- Q∃(k): some P in Ext(k) has [K(P):Q] = 2;  Q∀(k): every P in Ext(k) has [K(P):Q] = 2;
- E∃(k): some P in Ext(k) has K(P) = Q(√-3);  E∀(k): every P in Ext(k) has K(P) = Q(√-3).

**Target 1:** A(k) for all sufficiently large k. **Target 2:** there is d_0 with B_{d_0}(k) for all
sufficiently large k. **Target 3:** Q∃(k), **Target 4:** Q∀(k), **Target 5:** E∃(k), **Target 6:** E∀(k), each
for all sufficiently large k. ("For all sufficiently large k" = there is k_0 such that for all k ≥ k_0.)

**Proposition 5.1 (dictionary) [PROVED].** For noncollinear P:
(a) K(P) is a number field iff P is similar to a set with algebraic coordinates; and A(k) holds iff the
set X(g(k), ≤ k) of similarity classes of g(k)-point sets with at most k distances is finite.
(b) [K(P):Q] = 2 iff F(P) = Q iff all ratios of squared distances of P are rational iff P is similar to a
subset of Z + Z√-m for some squarefree m ≥ 1; then K(P) = Q(√-m), and m is the squarefree part of
16·Area(T)^2/a^4 for any triangle T of P with side a (it has rational squared sides after scaling).
(c) K(P) = Q(√-3) iff P is similar to a subset of the triangular lattice Z[ω].
Proof. (a) First part: K(P) contains the normalized coordinates and their conjugates. Second part:
normalized labelled configurations with at most k distances form a semialgebraic set defined over Q,
finite-to-one over X; a finite Q-semialgebraic set consists of algebraic points, an infinite one has
positive dimension and contains non-algebraic points (Tarski-Seidenberg). (b), (c): phase 1, Prop. 1.4;
"similar to a subset of the lattice" is obtained from "contained in the field after normalizing two
points to 0, 1" by multiplying with a common denominator, which is a similarity. ∎

**Corollary 5.2 (the Erdős-Fishburn conjectures).** Let g_Λ(k) = max{|P| : P ⊂ Z[ω], D(P) ≤ k}. Then
E∃(k) iff g_Λ(k) = g(k) iff some maximum k-distance set lies in the triangular lattice; E∀(k) iff every
maximum k-distance set is similar to a subset of the triangular lattice. So **Target 5 is the weak, and
Target 6 the strong, triangular-lattice conjecture of Erdős and Fishburn for all sufficiently large k**
(they conjectured E∃(k) for k ≥ 3 and E∀(k) for k ≥ 7 [SOURCE-CLAIM: Erdős-Fishburn, Discrete Math. 160 (1996);
wording not re-read in the original]; for 3 ≤ k ≤ 8 a lattice extremizer exists, and for k = 7, 8 all
extremizers are lattice sets, by the known classifications, the last two from this repository,
unrefereed). Likewise Q∃(k) iff
g(k) = max_m g_{Z[√-m]}(k), and Target 4 says that large extremizers have rational squared-distance ratios.

**Proposition 5.3 (implications) [PROVED].** For each k: E∀ ⇒ E∃ ⇒ Q∃; E∀ ⇒ Q∀ ⇒ Q∃; Q∀ ⇒ B_2 ⇒ A. Hence
Target 6 ⇒ Targets 5, 4 ⇒ Target 3, and Target 4 ⇒ Target 2 ⇒ Target 1. Target 5 does not formally imply
Target 4 or 6, nor do Targets 4 and 5 together imply Target 6 (a second extremizer could lie in another
quadratic field). Proof: Ext(k) is nonempty. ∎

Small k [COMPUTED in phase 1 from the catalog; completeness of the lists for k = 6, 7, 8 is unrefereed]:
A(k) holds for k ≤ 8; Q∀(k) fails for k = 2, 3, 4, 6 (pentagon; heptagon; nonagon and a 9-point set in
Q(ζ12); 13-gon and 12-gon with centre) and holds for k = 5, 7, 8; Q∃(k) holds for 3 ≤ k ≤ 8. So Targets 4
and 6 cannot hold "for all k"; the quantifier "sufficiently large" is essential, and any proof must use
that n/k is large (D ≤ 0.705 n/sqrt(log n)).

### 5.2 Unconditional results

**Theorem 5.4 [PROVED; phase 1 §1, audited].** (a) (structure) K = F(√-q), q = 4·Area^2 of a normalized
triangle; F is generated by the squared-distance ratios.
(b) (field robustness) If S ⊂ P and |S| > 2D(P), then S is noncollinear, K(S) = K(P), and **each x in P \ S**
is the circumcentre of three points of S. More precisely, if K(S) ≠ K(P) then |S| ≤ 2D(P) - D(S) + 1.
(c) (near-extremal sets) g(k) ≥ (1/c_0 - o(1)) k sqrt(log k), c_0 = 0.70451 (Bernays); hence a set with
|P| ≥ θ g(k), D(P) ≤ k, θ > c_0 fixed, has D(P) ≤ n/sqrt(log 2n) for large k (uses Guth-Katz for log n ~ log k).
(d) An extremizer is maximal: P ∪ {x} has more than k distances for every x not in P (immediate from
|P| = g(k); no monotonicity of g is used).

**Theorem 5.5 (Galois conjugates) [PROVED; phase 1 §2, audited].** Let K(P) be a number field, d = [F:Q].
The d embeddings of F give d labelled configurations in (C^2, zw) with the same labelled equality
pattern, pairwise not similar as labelled configurations; the one at a real place τ is Euclidean if
τ(q) > 0, Lorentzian if τ(q) < 0; at a complex place neither. If K is CM, all d are planar sets with the
same n and D; in particular the conjugates of a k-extremizer are k-extremizers.

**Theorem 5.6 (Theorem R, corrected) [PROVED].** Let P be a k-extremizer with K(P) a number field (A),
CM (CM). If (U) any two k-extremizers with isomorphic unlabelled patterns are similar, and (E) every
bijection of P preserving the equivalence relation "equal distance" on pairs (classes may be
permuted) is induced by an isometry, then F(P) = Q. Under (A) + (CM) + (E) alone, P has **at least [F:Q]**
pairwise non-similar twins (its Galois conjugates, itself included): k-extremizers with the same
labelled pattern. Under (A) + (CM) + (U), F/Q is Galois and [F:Q] ≤ [Aut(pattern) : Sym(P)].

**Theorem 5.7 (local criteria) [PROVED; phase 2 §7].** (a) If P contains a nondegenerate triangle with
rational ratios of squared sides, K(P) = F(P)(√-m) has no real place (no Lorentzian conjugate).
(b) If S ⊂ P is covered by an edge-connected family of equilateral triangles and |S| > 2D(P) - D(S) + 1,
then P is similar to a subset of the triangular lattice. For a k-extremizer, |S| > 2k suffices, and
2k ≤ (1.41 + o(1)) n/sqrt(log n).

**Theorem 5.8 (model sets and their subsets).** (a) [PROVED for the formula constant; PROOF-DRAFT that it
is the constant of the model set] c_K = 0.7045, 0.9730 for Q(√-3), Q(i); c_K ≥ 1.026 for every other
imaginary quadratic field; c_K ≥ 1.045 for every quartic CM field (computed minimum 1.551, Q(ζ12)).
(b) [PROVED] S ⊂ M with |S| ≥ (1-η)|M|: D(S) ≥ (1 - 2g(2η)^(2/(3g)) - o(1)) D(M).
(c) [PROVED, Theorem S] S ⊂ Z[i] ∩ disc of density δ: D(S) ≥ (0.105 - o(1)) |S|/sqrt(log(26/δ) log |S|); same
form for Z[ω] and every class-number-one imaginary quadratic order; [PROOF-DRAFT] for all CM model sets.

### 5.3 Conditional results on Price's manuscript

**Theorem 5.9 [CONDITIONAL on Assertion A].** Target 1 holds, with [K(P):Q] ≤ 100 (log log 2g(k))^2;
equivalently X(g(k), ≤ k) is finite for large k; the same for all sets with at least 0.71 g(k) points and
at most k distances. (Theorem 5.4(c) puts them under the hypothesis D ≤ n/sqrt(log 2n).)

**Theorem 5.10 [CONDITIONAL on (A), (B'), (C_θ) of B-phase2 with constants that cover c = 0.7045 + o(1)
(Theorem B2 there); c' denotes the proportion it yields, 0.7045 < c' < 1, c' = 0.9 - o(1) under B's reading].**
Target 2 holds: there are d_0, T*, and a finite list 𝓛 of number fields such that for all
large k every k-extremizer P has K(P) in 𝓛, and has a subset S, |S| ≥ c'|P|, of density ≥ δ_0 > 0 in a model
set M' of K(P) (Theorem B2 and Theorem 5.4(b); K(S) = K_box because a coset of a proper subfield meets
M' in o(|M'|) points).

### 5.4 Reductions of Targets 4-6

**Proposition 5.11 [PROVED from the stated inputs].** Assume the conclusion of Theorem 5.10 with
proportion c'.
(a) If MS4 holds for every field of 𝓛 of degree ≥ 4 (η_K > c_0/c'; e.g. MS(K, θ) with θ c' c_K > c_0), then
**Target 4** holds.
(b) If moreover MS(K, θ_K) holds with θ_K c' c_K > c_0 for every imaginary quadratic K ≠ Q(√-3) in 𝓛
(θ > 0.724/c' for Q(i), θ > 0.687/c' otherwise), then **Target 6** holds: the strong Erdős-Fishburn
conjecture for all sufficiently large k.
(c) Target 4 alone, plus the same input for quadratic fields, does not suffice as stated: Target 4
gives K(P) = Q(√-m) with m depending on P, and one needs either the finiteness of the list (Theorem
5.10) or a version of the quadratic input uniform in m, and in both cases a positive-density subset
of a lattice disc (the box theorem), because the input MS concerns dense subsets of model sets, not
arbitrary finite subsets of Q(√-m). Precisely: **Target 4 + Theorem 5.10 + MS(K, θ_K) for the quadratic
fields K ≠ Q(√-3) of 𝓛 ⇒ Target 6.**
(d) Target 6 ⇒ Target 5 trivially; conversely Target 5 gives no information on the other extremizers.
We know no route to Target 5 that does not give Target 6: the inputs of (a) + (b) exclude every field
other than Q(√-3) for *every* extremizer.
Proof. (a), (b): for P in Ext(k), D(P) ≤ k ≤ (c_0 + o(1)) n/sqrt(log n) by Theorem 5.4(c); with S as in Theorem
5.10 and K = K(P): D(P) ≥ D(S) ≥ η_K |S|/sqrt(log |S|) ≥ (η_K c' - o(1)) n/sqrt(log n), so η_K c' ≤ c_0, which excludes
K. What remains is K = Q(√-3) (resp. K quadratic), and Prop. 5.1. (c), (d): as explained. ∎

### 5.5 Summary table

| Target | statement for all large k | status |
|---|---|---|
| 1 | every extremizer algebraic | conditional on Assertion A |
| 2 | bounded degree, finite list of fields | conditional on A, B', C_θ with tracked constants |
| 3 | some extremizer quadratic | follows from 4 or 5; no independent route |
| 4 | every extremizer quadratic (rational ratios) | Theorem 5.10 + MS4 (room: factor 2.2) |
| 5 | weak Erdős-Fishburn | Theorem 5.10 + MS for degree ≥ 4 and for Q(i), Q(√-m) |
| 6 | strong Erdős-Fishburn | same inputs as 5 (they give 6 directly) |

### 5.6 On g(k-1) < g(k)

The reviewer noted a silent use of g(k-1) < g(k) ("exactly k" against "at most k" distances; "an
extremizer is maximal"). With the conventions above nothing uses it: all statements are for sets with
at most k distances, and Theorem 5.4(d) needs only |P| = g(k). I could not prove strict monotonicity
for all k: [FAILED] the natural argument "add one point creating one new distance" is false for general
sets (a point at old distances from three given points is one of finitely many candidates, and for
n ≥ 4 points in general position none works for the others), and for an unknown (k-1)-extremizer I see
no substitute. It holds for k ≤ 8 (g = 3, 5, 7, 9, 12, 13, 16, 19). If the paper wants it, it needs a
reference or should be stated as an assumption; I recommend the "at most k" phrasing instead.
Consequence if g(k-1) = g(k) for some k: the (k-1)-extremizers are also k-extremizers with D < k;
nothing above changes.

---

## 6. Literature check (short; 19 Dec 2026)

- Sheffer, *Distinct distances: open problems and current bounds* (arXiv 1406.1949v3, survey, read p. 2-3):
  for subsets of the integer lattice it records only the *upper* bound ("every n-point subset of the
  c√n × c√n lattice is near-optimal", from Landau-Ramanujan) and Erdős's structural questions; no lower
  bound for dense subsets is stated.
- Palsson-Wang, *On densities in the Erdős-Falconer distance problems over the integers* (arXiv
  2610.10665v2, unrefereed preprint, pp. 1-5 read): distance sets of subsets of Z^d in terms of discrete
  dimensions and densities of Δ(A) in Z; cites Magyar (Israel J. Math. 164 (2008)): for d ≥ 5 a set of
  positive upper density has Δ^2(A) ⊃ q^2 Z ∩ [λ, ∞). For d = 2 their results are at the level of
  exponents (N^{2θ}), not of the factor sqrt(log), and not Theorem S.
- I found no statement of Theorem S or of MS(Q(i), θ(δ)) (alphaXiv full-text search and one web search);
  the argument is short enough to be folklore. **No novelty is claimed**; a proper search (MathSciNet:
  "difference sets" + "sums of two squares", Sárközy-type results for norm forms) is still to do.

## 7. Files (`../code/C/`)

- `p3_families.py` -> `p3_families.log` (10 s): §1.2.
- `p3_local.py` -> `p3_local.log` (about 6 min): §1.3.
- `p3_anneal.py` -> `p3_anneal.log` (about 3 min): §1.4.
- `p3_quartic.py` -> `p3_quartic.log` (5 s, 1.5 GB): §1.5.
- `p3_theorem_check.py` -> `p3_theorem_check.log` (5 s): §3.

## 8. For the reviewer / open points

1. Theorem S: check the lattice-point bounds in (a) (Voronoi argument) and the injectivity in (b); (c)
   uses Delange for a Dirichlet series that is B(s) times a finite Euler product. §3.3 is a draft.
2. Prop. 2.1: the density of norms with v_p = 1 for split p is (1/p)(1 - 1/p); Freiman's 3/2-theorem is
   used for A - A in an abelian group (Tao-Vu, Additive Combinatorics, Ex. 2.6.5 [SOURCE-CLAIM, from memory]).
3. §1: the reference curve is the disc of the same lattice; for the quartic set its ±4% wobble at
   n < 5000 limits what the three ideal rows can show.
4. §5.6: someone should either find a reference for g(k-1) < g(k) or confirm that it is not needed.
5. Not done: composite-modulus version of Prop. 2.1; a transference proof of MS with θ independent of δ;
   non-CM model sets in Theorem S (units of infinite order in the relative norm-one group change (b)).
