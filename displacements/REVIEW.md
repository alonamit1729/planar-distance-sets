# Review of "The displacement conjecture at the extremal scale" (ChatGPT, 27 December 2026)

Reviewer: Claude (Opus 5.6), 28 December 2026, at Alon's request. The note and its checker are in
[`chatgpt/`](chatgpt) exactly as received. The first part is the review; the last section
is the full section-by-section audit of Theorem 2, done the same day.

## What the note claims

Write d = D(X) for the number of distances of an n-point set X, and assume

  (1)  d ≤ (c_tri + o(1)) n / √(log n),  c_tri = 0.70449…,

which every set with g(d) points satisfies. A *piece* is a subset with at least αn points.

* **Theorem 1.** Under (1) the following are equivalent, and each one forces the whole set to be
  similar to a subset of the triangular lattice (so it is the Erdős–Fishburn conclusion):
  (D) some piece Y has |Y − Y| ≤ (16 − ε)|Y|;
  (E) some piece has additive energy E(Y) ≥ (e₄ + ε)|Y|³, e₄ = 1 − 1024/(135π²) = 0.23146…;
  (P) some piece lies in a generalized arithmetic progression with at most three generators and
      O(n) terms;
  (L) for every η, a disc of the triangular lattice with ≫ n sites is (1 − η)-full.
* **Theorem 2** (Sections 2–13, the main work). If d ≤ C n/√(log n) for any fixed C and (P) holds,
  then X lies in one imaginary quadratic field from a finite list, and all but ηn points are
  algebraic integers in a disc of radius O(√n). No input from Price or Goel.
* **Section 14.** Theorem 2 plus our dense-subset theorem ([A] = Hexagon 2612.04304v3,
  Theorems 4.2 and 5.1, Propositions 5.7 and 5.10) gives (P) ⇒ (L).
* **Sections 15–18.** Other equivalent forms: two-point tables (Prop. "label-only"), popular
  displacements (Prop. 6), and an unconditional bound on approximate symmetries (Theorem 7).

So the note is a **reduction**, not a proof: Erdős–Fishburn at the extremal scale (for large d) is
reduced to finding one positive-proportion piece with additive structure of dimension at most 3.
The note says so itself (Section 19), and that open step is where Price's manuscript does its work.

## What I checked, and the result

| item | result |
|---|---|
| ChatGPT's script `check_displacement.py` | reruns in 2 s, output identical to `results.txt` |
| e₄ = 64∫x³f(x)²dx = 1 − 1024/(135π²); disc energy 1 − 16/(3π²); Φ₄(1), Φ₄(4); the overlap formula f for two 4-balls (against direct slicing); f(x) ≤ 1 − x; Φ₄(t) ≤ t − (2/5)t^{5/4} | all correct, to 10⁻¹¹ (`checks/constants.py`, independent quadrature) |
| van Hintum–Keevash–Tiba, arXiv 2306.13225, Theorem 1.3 | used correctly: with A = Y, B = −Y, k = 4, its contrapositive says that \|Y − Y\| < (2 − c/r)⁴\|Y\| puts Y in r translates of a proper 3-GAP of size O(\|Y\|) |
| Shao, arXiv 1308.2247, Theorem 2.1 | used correctly: energy above that of balls in R^{d+1} gives a proper progression of rank ≤ d on a positive fraction; with d = 3 the threshold is e₄; the three-set form gives Prop. 6 |
| Sheffer–Zahl–de Zeeuw, arXiv 1308.5620 | as cited: o(n) distances ⇒ no line with Ω(n^{7/8}) points, no circle with Ω(n^{5/6}) |
| Our paper [A] v3: Theorems 4.2, 5.1, Props 5.7, 5.10, Section 5.9, Lemma 6.13, Sections 6.2–6.3 | all exist with the stated content; the "support gain" (4) is exactly Prop. 5.7's first inequality (≥ c∞·m{F > 0}) fed into the computation of Section 5.9 — a correct and nice use |
| Section 2 (rank 1, rational charts, injective rank 3) | checked line by line: correct |
| Section 6, Lemma 4 (a rotation rarely returns to the box) | checked line by line, including the Cayley–Hamilton step q²(A² − tA + I) and the bound B ≪ ρ⁻⁴: correct |
| Section 7, bound (3) for the sieve density | correct, and avoids Siegel zeros because only an upper bound on Σχ(p)/p is needed |
| Sections 11–13 (equal norms, rotation list, denominator gain at the pin) | correct (see the full audit) |
| Section 14 | correct given Theorem 2 |
| Sections 15–18 (tables, popular vectors, Theorem 7, Breuillard–Green–Tao step) | correct; the fourth-power bound and the reduction to translations go through |
| Sections 3–5, 8–10 | correct (see the full audit at the end) |

### Issues found

1. **Omitted split primes (clarity only; withdrawn as a gap after the full audit).** Section 7
   allows omitting split primes that divide an integer of size U^{O(1)}, and Section 11 controls the
   denominator of s = (v∧w)/N only at the primes it discards (p ≤ H^δ, p | 2Δ). In the first reading
   this looked like a gap. On the full reading, the only primes ever omitted are p | 2Δ (Sections 10–11,
   all discarded) and p | 2Δq (Section 13, where p | q is either discarded or gives the denominator
   gain). So nothing is uncontrolled; the note should say this in one sentence.
2. **Transfer to the plane (presentation).** vHKT is stated for subsets of Z, so (D) ⇒ (P) needs
   the compactness argument of Section 1. It is fine but terse; it would be cleaner to first put Y
   in a proper GAP of bounded rank (Freiman/Green–Ruzsa in the torsion-free group R²), which is
   Freiman-isomorphic of high order to a subset of Z^r and then of Z. (E) ⇒ (P) needs no transfer:
   Shao works in any torsion-free group.
3. **(E) ⇒ (P) lands in Y ∪ (−Y).** Shao's progression meets the union of the sets; one takes Y
   or −Y. Trivial, but not said.
4. **Length.** Theorem 2 is ten dense pages in which most steps cite "the same count" or
   "Section 3". The full audit below went through all of it.

**Verdict (after the full audit below).** No error found. Theorem 2 holds in my reading. The
reduction is correct and the cited theorems say what is claimed. The note uses the interface with
our paper correctly. This is one careful reading by one reader; an independent second audit (for
example by ChatGPT of a write-up in our style) is still advisable before a paper relies on it.

## Where it stands relative to our results

* It does not remove Price. It moves the problem: Price produces boxes in a number field (rank 2
  times the degree); here one needs a GAP of rank ≤ 3 and no field at all. Neither is known to give
  the other. Our conditional theorems (on Price, on Goel) are not affected.
* What is new and worth keeping: Theorem 2 (from a rank-3 GAP piece to an imaginary quadratic
  field, without Price) and the equivalence of Erdős–Fishburn at the extremal scale with a purely
  additive statement. Theorem 7 is unconditional.
* It confirms, from a different direction, the lesson of the distance-profiles note (Section 7
  there): arguments that only count equal distances lose a factor that hides the lattice.

## Taking it further

1. **Prop. 6 holds as an equivalence at every t in (0, 16), not only t = 4.** Let Φ₂(t) be the
   share of ordered pairs of a disc whose difference is among the t·m most popular vectors (it is
   the probability that two random points of a disc are within √t times its radius). A nearly full
   lattice disc has popular share Φ₂(t) + O(η), and `checks/constants.py` shows Φ₂(t) > Φ₄(t)
   on all of (0, 16). So under (1): **Erdős–Fishburn at the extremal scale ⇔ some piece has its
   t·m most frequent difference vectors covering more than Φ₄(t) + ε of its ordered pairs**, for
   any one fixed t. The margin is largest at t ≈ 2.25 (0.904 against 0.618). At t = 1 the statement
   reads: *the m most frequent difference vectors cover more than 38% of the pairs* (the lattice
   gives 58.7%).
2. **Why the open step is hard, measured.** In triangular discs, the equal-distance quadruples
   coming from the twelve lattice symmetries (12·E) are a share of all equal-distance quadruples
   Q that falls like 6.5/log m (`checks/translational_share.py`: 1.13 at 241 points, 0.85 at 2,083,
   0.79 at 3,697). Any argument that counts equal distances (Elekes–Sharir, Guth–Katz) sees
   condition (E) only as a vanishing fraction of what it counts. To prove (E) one has to select the
   translational quadruples, and that is the content of Price's or Goel's work in another form.
3. **Next step, if Alon wants one:** write Theorem 2 up in our style as a standalone result: "a
   planar set with O(n/√log n) distances and a rank-3 progression piece lies in an imaginary
   quadratic field", with the details below filled in.

## Full audit of Theorem 2 (28 December 2026, same reviewer)

Requested through the coordinator after the first review. Each step below was re-derived, not only
read. "Detail" marks a place where the note is terser than a paper should be; none is an error.

**Section 2.** Rank one: a line carries at most d + 1 points. N₁ ≪ n^{7/8}: rows are physical lines,
and averaging over V/N₁ rows with o(n^{7/8}) points each (Sheffer–Zahl–de Zeeuw) works without
properness. N₂ ≫ n^{1/16} and the independence of the first two steps when N₃ ≤ n^{1/32} follow the
same way. Rational chart: if two Q-independent rational forms occur in the metric, equal lengths force
equal values of both, so at most four difference vectors per length, against \|Y−Y\| ≥ 2\|Y\|−1 > 4d+1;
then every other point is a circumcentre of three chart points. Injective rank three: five rational
points on a slice conic would make its centre rational; ±-slices cost O(V); perpendicular directions
are paired one to one, the multiplicities with nonzero third entry are O((V/i)^{1/3}), and
Cauchy–Schwarz gives O(V) collisions against ≫ n²/d. Correct.

**Section 3.** k = (P₂∧P₃, P₃∧P₁, P₁∧P₂) spans the integer kernel. Detail: the area claim is exact,
area(Z) = 4V·Σ\|k_l\|/N_l ≍ BV, simpler than the note's Cramer argument. H ≍ (max length)²/V,
H ≥ B√Δ, B ≫ 1 (Z ∩ Z² holds the centred piece), and bounded fibres (consecutive lifts differ by k,
\|m\| ≤ c/B) all check. In the reduced basis T ≍ H/B, L/M ≤ T (a, c ≥ 1) and Δ ≤ ac ≤ T². Correct.

**Section 4.** Lower bound: Σ k_ℓ² ≥ (Σ k_ℓ)²/d ≫ n²/d over distinct physical differences, with the
x₃ = 0 part o(V) since N₃ → ∞. Upper bound: rank-one weights O((V/i)^{1/3}) or O((N₁N₂/i)^{1/2}),
rank-two weights V/h(a) with the scaled normals in a planar lattice of covolume ≍ VB (the cross
product of the scaled rows is V·(k_i/N_i)). I first doubted the "exceptional direction costs O(V/B)
by area": a chord count in Z gives only BV. It is right because the parameter box fills only a 1/B
share of Z ∩ Z², so a rank-two weight is ≪ λ(p)/B (shown in "Passing to the planar box"). Both
factors carry 1/B, so the product is ≪ LM/B² ≍ V/B. Cauchy–Schwarz then gives ≪ V(1 + log V/√B), so
B ≪ log n. The passage to planar counts (weights ≤ λ(p)/B or λ(p)) is correct.

**Section 5, Lemma 3.** Partner p′ = JGp/g, g \| Δ, the congruence Gp ≡ 0 mod g has index g, and the
conjugated JG has entries ≤ T and singular values T and Δ/T. That gives the strip of width g/(lT), the
count 1 + LM/(jlT), and the window gj/T ≪ l ≪ gjT/Δ (O(log T) dyadic values). Large blocks: entries
≤ T^γ, two distinct direction pairs give independent linear equations for (a, b, c). The planes
coincide only if the symmetric tensors pp′ᵀ agree, which pins the pair. So a, \|b\|, c ≪ T^{4γ} and
T ≤ T^{5γ}, impossible. Correct, and with T ≪ τ(Δ)√log n · log T, H is polylogarithmic.

**Section 6, Lemma 4.** Long third side: the graph lattice has rank 4, its kernel part is Zk of
scaled length ≥ B, covolume ≥ B/V, O(V/B) points. Rank-3 case: denominator q ≪ 1/ρ (the image of
u ↦ Au mod Z³ has exponent q, so index ≥ q), entries ≪ ρ⁻¹N_i/N_j, A k = s k with qs ∈ Z,
tr A = s + tr R, and q²(A² − tA + I) maps into ker P and is nonzero there (s² − ts + 1 > 0). A column
is a multiple of k, so B ≪ ρ⁻⁴. Short third side: v′ = Au′ + (bA − b′I)w, det D = q²(b² − bb′t + b′²)
> 0, w = adj(D)qh/det D. So (adj(D)qh, −det D) is an integer kernel vector, and the entry bounds give
B ≪ N₃σ⁻⁴. Correct.

**Section 7.** The bound (3) needs only an upper bound for Σχ(p)/p beyond W², obtained from
L(1,χ) log W ≤ ∏_{p ≤ W²}(1 − 1/p)⁻¹(1 − χ(p)/p)⁻¹ (hyperbola method). No lower bound for L(1,χ) is
used, so no Siegel-zero issue. Correct. The interval sieve upper bound is the standard Brun–Selberg
bound.

**Section 8.** Bonferroni of degree 2(M + j) on the prime groups (y^{2^{−j−1}}, y^{2^{−j}}]: total
modulus y^{O(M+1)}, which stays below n^{1/16} for η small. Box equidistribution on the two long sides
gives relative error O(m n^{−1/16}). Pin averaging: E f = Ω(1 + o(1)), and E f² ≤ Ω² E exp(2Σ I_p/p).
Coincidence at p means p \| Q(P(z − z′)) ≤ n^{O(1)}. Correct.

**Section 9.** Grouping the coinciding primes into J = O(1) groups of product ≤ n^{1/40}, Hölder,
and P(m \| all) ≤ 2/m by CRT give mean excess 2(∏_{p > U^δ}(1 + O(s/p²)) − 1) = o(1). For thin pins,
Hölder at s = (log U)² costs (U^{2C})^{1/s} = 1 + o(1). Lemma 5: the assignment of primes to the first
progression vector on which ℓ_p is nonzero, with the interval upper bound applied in order, is valid
(later tests are independent of earlier coefficients). Missed primes are handled by freezing the short
coefficients. Correction (same day, while writing it up): an earlier version of this line said the
argument proves O(ρVΩ). It proves O(ρVΩ·exp(O(log(1/ρ)/U^δ))) = O(ρ^{1−o(1)}VΩ), which implies the
stated O(VΩ(ρ^{1/2} + n^{−c₀})) but not O(ρVΩ).

**Section 10.** The greedy-product step (a partial product just over Ct^{4A}/ρ is still ≤ n^{1/32}
because ρ ≥ n^{−1/1000}) and partial summation give Σ_missed 1/p ≪ (1 + log(1/ρ))/U^δ. With
N₃ ≥ B^{1/100}, ρ ≪ B^{−1/4} + 1/N₃. The choice of side at each split prime works because P₁ and P₂
cannot both vanish mod p, since P is onto. Detail: the "boundary slices" paragraph (N₃ < B^{1/100})
is the sketchiest step of the note. Its structure (homogeneous difference lattice per slice, the same
denominator and strip bounds, O(N₃²) slices) is right, but a write-up should spell it out. Done in the first
version of [`three-generators/three-generators.pdf`](three-generators/three-generators.pdf); the second version
replaces the slices by one graph estimate (its Lemma 13), from Astra's referee report.

**Section 11.** The mean truncated valuation of a primitive binary quadratic is O(1/p) (odd p), O(1)
at 2, and the content at fixed third difference t divides 2t². The lost log-mass is
≪ (δ log H + O(1))·V²Ω, and Markov with κ fixed first, then δ, works. The joint sieve rule with one
untested prime power is what makes the mean relative to the survivors. Allocations: O_η(1) choices,
tested primes have one unit factor, inert primes have even valuation, and at split primes with the same
allocation v∧w is divisible by p^{v_p(N)}. So s has denominator ≤ H^κ. Correct; see issue 1 above for
the omitted primes.

**Section 12.** R = cI + sJG with c² + Δs² = 1, and O(H^{3κ}) rotations. If B < H^{1/2}:
\|v∧w\| ≪ BV, N ≫ HV, so 0 < \|s\| < H^{−1/2} would contradict denominator ≤ H^κ. This case alone
settles rank 2. Otherwise Section 10 gives O(VΩH^{−c₁}) per rotation, and with 3κ < c₁ the pairs
with a nontrivial partner are o(V²Ω). Bounded multiplicity per distance then gives D ≫ VΩ
≫ n√(log H/log n), contradicting d ≤ Cn/√log n as H → ∞. First pin estimate: q \| 2uᵀGa and
\|uᵀGz\| ≪ DR₀ give O(1 + D²/(qh)) directions per dyadic D. Each has O((R₀/D)²) pairs (the line for
x + y has primitive step ≫ D), so n√log n ≪ n + n log n/(qh). Correct.

**Section 13.** At p \| q with e > v_p(2Δ): w − v = tJG(v + w) with v_p(t) ≥ e − v_p(2Δ), and
(v∧w)/N = 2t/(1 + Δt²). So s ≠ 0 has numerator divisible by q up to a bounded factor, giving
qU^{−κ} ≪ \|s\|. Since w − v = q(y − x) and \|v\| ≍ UR₀, \|s\| ≪ q/U. These are incompatible
for κ < 1. Summing the dyadic tail (fewer than n/U² pins with qh ≈ U) leaves ηn exceptions. Correct.

**Summary.** No error. Two places need fuller writing before publication: the boundary-slices
paragraph of Section 10, and one sentence listing the omitted primes. Section 3's area claim has a
one-line exact proof.
