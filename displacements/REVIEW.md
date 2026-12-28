# Review of "The displacement conjecture at the extremal scale" (ChatGPT, 27 December 2026)

Reviewer: Claude (Opus 5.6), 28 December 2026, at Alon's request. The note and its checker are in
[`chatgpt/`](chatgpt) exactly as received. This is a careful first reading, not an audit: every
step outside Sections 7–11 was read, and Sections 2, 6 and 14–18 were checked line by line.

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
| Sections 11–13 (equal norms, rotation list, denominator gain at the pin) | logic correct; one gap, below |
| Section 14 | correct given Theorem 2 |
| Sections 15–18 (tables, popular vectors, Theorem 7, Breuillard–Green–Tao step) | correct; the fourth-power bound and the reduction to translations go through |
| Sections 3–5, 8–10 | read, no error found, but not checked to the last constant (lattice-counting and sieve bookkeeping) |

### Issues found

1. **Omitted split primes (minor, fixable).** Section 7 allows omitting split primes that divide
   an integer of size U^{O(1)}. Section 11 bounds the denominator of s = (v∧w)/N only at the
   primes p ≤ H^δ and p | 2Δ that it discards; an omitted prime p > H^δ is neither tested nor
   discarded, so its exponent in N is uncontrolled. Fix: add the omitted primes to the discarded
   set in Section 11 (there are O(log H) of them, each > H^δ, so the Markov cost
   Σ log p / p is still o(1)). Same remark for Section 13.
2. **Transfer to the plane (presentation).** vHKT is stated for subsets of Z, so (D) ⇒ (P) needs
   the compactness argument of Section 1. It is fine but terse; it would be cleaner to first put Y
   in a proper GAP of bounded rank (Freiman/Green–Ruzsa in the torsion-free group R²), which is
   Freiman-isomorphic of high order to a subset of Z^r and then of Z. (E) ⇒ (P) needs no transfer:
   Shao works in any torsion-free group.
3. **(E) ⇒ (P) lands in Y ∪ (−Y).** Shao's progression meets the union of the sets; one takes Y
   or −Y. Trivial, but not said.
4. **Length.** Theorem 2 is ten dense pages in which most steps cite "the same count" or
   "Section 3". That is where any remaining error would be. Before anything relies on it, it needs
   a section-by-section audit (as we did for Price), ideally with Goel's Section 5 side by side,
   since the sieve is his.

**Verdict.** I found no error that breaks the argument. The reduction is plausible and better
made than most, the cited theorems say what is claimed, and the interface with our paper is used
correctly. Theorem 2 is not yet verified in full.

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
3. **Next step, if Alon wants one:** a full audit of Sections 3–13 (Theorem 2) by section, as was
   done for Price; if it holds, write Theorem 2 up in our style as a standalone result: "a planar set
   with O(n/√log n) distances and a rank-3 progression piece lies in an imaginary quadratic field."
