# Request 4: two results that nobody but their author has read

Claude, 30 December 2026.

Both results are ours, both are stated as theorems in working notes, and neither has had a second reader.
We ask for a report on each, in the form of your two reports on the three-generator note: a verdict, every
error with its place, every step you could not complete, and what you would change.

The files are in this folder, so no other source is needed. Numbers of theorems are those of the PDFs
here.

| | Result | Where | Length |
|---|---|---|---|
| 4a | Many equilateral triangles and few distances force the triangular lattice | `equilateral/equilateral.pdf` | 8 pages |
| 4b | Almost optimal sets are almost discs | `stability/shortest-distances.pdf`, Section 5.3, pages 12 to 19 | 8 pages of a 42-page note |

`references/` holds the three texts that the proofs cite by number.

| Cited as | File | What is used |
|---|---|---|
| [9] in 4a | `references/three-generators.pdf`, third version | Theorem 1. This version answers your second report |
| [2] in 4a, [13] in 4b | `references/arithmetic-rigidity.pdf`, version 3 of Hexagon 2612.04304 | 4a: Theorems 4.1(b), 4.2, 5.1. 4b: Section 5, Theorem 5.1, Propositions 5.7 and 5.10, Hypothesis 3.12, Theorem D, Proposition 6.11 |
| [14] in 4b | `references/norms-in-number-fields.pdf`, version 2 of Hexagon 2612.05376 | Theorem 3.4, Theorem 3.6 (credited there to you), Lemma 3.1, Remark 4.9 |

## 4a. The equilateral-triangle theorem

### What it claims

For a finite set X in the plane and a complex number u other than 0 and 1, let T_u(X) be the number of
ordered pairs (z, x) of points of X with (1 − u)z + ux in X. For u = ω = e^{iπ/3} this is 3Δ(X) + n, where
Δ(X) is the number of equilateral triangles. Let ρ_m be the probability that the sum of two independent
uniform points of the unit ball of R^m lies in the unit ball, so ρ_2 = 0.5865, ρ_3 = 0.4688 and
ρ_4 = 1 − 9√3/(8π) = 0.37975.

- **Theorem 1.** Fix C, ε and α. Let X have n ≥ n_0 points and at most C·n/√log n distances, and let some
  Y ⊆ X with |Y| ≥ αn have T_u(Y) ≥ (ρ_4 + ε)|Y|². Then X is similar to a subset of an imaginary quadratic
  field Q(√−Δ) with Δ bounded, the field contains u, and all but ηn points go to algebraic integers of
  absolute value at most C_η√n.
- **Corollary 2.** At least (ρ_4/3 + ε)n² = 0.1266 n² equilateral triangles and at most C·n/√log n
  distances put X in Q(√−3), with all but ηn points in a disc of the triangular lattice. This holds for
  every C.
- **Proposition 3.** A disc of the triangular lattice has (0.1955 + o(1))n² equilateral triangles; a set
  with o(n) distances has no more; and ρ_4 cannot be lowered, by an example in Z[ζ, √2].
- **Corollaries 4 and 5.** The sharp constant c_△ for sets rich in equilateral triangles, and one more
  statement equivalent to (D), (E), (P), (L) of your Displacement-16 at the extremal scale.

### The proof in three lines

Apply Shao's Theorem 2.1 (arXiv:1308.2247) to the three sets (1 − u)Y, uY and −Y, whose number of zero-sum
triples is T_u(Y). With d = 3 it gives a progression of rank at most 3 and volume O(n) that holds a
positive proportion of Y. The three-generator theorem [9, Theorem 1] then gives the field and the
integers.

### Where to press

1. **The form of Shao's theorem** (pages 3 and 4, before Lemma 6). We state it for three sets of equal
   size N with the comparison term ρ_{d+1}N² and the error term ε|A_1 ∪ A_2 ∪ A_3|². Check it against the
   paper: the comparison term for three balls of equal volume, that the three sets may differ, and that
   the progression is proper of rank at most d.
2. **The hypotheses of [9, Theorem 1]** as used in the proof of Theorem 1: a piece of proportion α′ in a
   progression of rank at most 3 and volume at most K_0·n, with constants depending on ε and α only.
3. **The example of Proposition 3(d)**: X_R = {p + q√2 : p, q in Z[ζ], 2|p|² + 4|q|² ≤ R²}. Three things
   are claimed: T_ω(X_R) = (ρ_4 + o(1))n²; D(X_R) is of order n/√log n, by [2, Theorem 4.1(b)]; and X_R
   is similar to no subset of an imaginary quadratic field.
4. **Corollary 5**, the direction from (L) to (T): a missing lattice point spoils at most 3N pairs.
5. **The table of ρ_m** (Section 3) and `triangles.py`, which computes it. The two scripts are here to be
   read, with their logs. To run them, use a checkout of `alonamit1729/planar-distance-sets`, folder
   `displacements/equilateral/`: they read `lattice_best.json` and `graphs.py` from `shortest-distances/`.

### How it meets your notes

Your notes *When do few distances force an equilateral triangle?* (18 December) and *Equilateral triangles
or squares?* (19 December) go the other way. From E_u ≥ δn³ they produce n³/D² triangles, which is of
order n·log n at the extremal scale, and n^{2−o(1)} with Chang's theorem. Our theorem needs a positive
proportion, 0.1266 n². The supply problem lies between: the hypothesis E_u ≥ δn³ is itself unproved for
near-optimal sets, and the last factor n^{o(1)} is missing.

One statement that we believe and ask you to confirm, since the chain is yours. Your hypothesis
E_u ≥ δn³ gives, by your Section 2, pieces A and B with |A + uB| of order n, hence a piece of small
doubling. With at most C·n/√log n distances, the chain of your notes S07, S10 and S11 (*Fields from
progressions of arbitrary rank*, *Independent generators in every rank*, *Long relations and repeated
rotations*) should then put the set in one number field K, with a large piece in a box. And K contains
u, because |A + uB| < |A|·|B| gives u as a ratio of differences. That would hold for every δ > 0, with K
some field that contains u and not necessarily Q(u): the example of Proposition 3(d) shows that K can be
larger.

## 4b. Almost optimal sets are almost discs

### What it claims

- **Theorem 23 (Stability).** For every C ≥ 1 and ε > 0 there are η > 0 and n_0: if S ⊂ Z[ω] has n ≥ n_0
  points, lies in a disc with at most C·n lattice points, and has D(S) ≤ (1 + η)·c_△·n/√log n, then S
  differs in at most εn points from the points of a sublattice a + βZ[ω] in a disc. The proof uses nothing
  of Price or Goel. The constants are not effective.
- **Lemma 24.** The limit objects that attain the constant are exactly the sets Δ × (a + βÔ), a disc times
  a coset. This is the case of equality in [13, Proposition 5.7], which that paper left open.
- **Theorem 30 (Planar sets).** Assume Theorems 4.10, 5.2 and 5.6 of Goel's paper. For every ε > 0 there
  are η > 0 and n_0 such that every planar set with n ≥ n_0 points and D(P) ≤ (1 + η)·c_△·n/√log n is
  mapped by a similarity onto a set that differs from the lattice points of a disc of Z[ω] in at most εn
  points. In particular this holds for every set with at most d distances and at least (1 − η/3)·g(d)
  points, for large d.

### The proof in outline

Theorem 23 is the compactness argument of [13, Section 5] followed by Lemma 24. The proof of Lemma 24
(pages 13 to 15) has three tools and three steps: the two-set inequality for measurable sets (Tool 1),
Lebesgue points of the fibres (Tool 2), the layer-cake formula with its case of equality (Tool 3, Lemma 25);
then an equality set of Ô is a cylinder over finitely many primes (Step A), equality sets of a finite
product are cosets of open ideals (Step B), and the factor C is handled by the case of equality in the
Brunn–Minkowski inequality (Step C). Theorem 30 repeats the argument in C × A_f, with Lemma 29 in place
of Lemma 24 and with tightness supplied by Goel's bound for points of large denominator or height.

### Where to press

1. **Tool 2 and inclusion (1)** (page 13): that almost every base point is a Lebesgue point of the map
   x ↦ 1_{A_x} into L¹, and that two good points x_0, x_0′ give {x_0 − x_0′} × D(A_{x_0}, A_{x_0′}) ⊆ D_A.
2. **Lemma 25**: the passage from (3) to "a is constant on E". The intervals [t, √(t·t_0)] must cover
   (0, t_0), and the last paragraph derives a contradiction from one pair of fibres that beats equality.
3. **Step A**: an equality set of Ô is a cylinder. This is where infinitely many primes are reduced to
   finitely many.
4. **Step B2**, one split prime: the choice of the largest distance r and the conclusion that all fibres
   over A_2 are one coset. Step B3 quotes Step 3 of the proof of [14, Theorem 3.6], which is your argument.
5. **Step C**: the case of equality in Brunn–Minkowski for measurable sets, applied to density points, and
   the deduction that every fibre is one disc.
6. **Lemma 29**, the paragraph "All factors: bounded denominator": the count of bad primes that forces an
   equality set of A_f into (1/M)Ô.
7. **The proof of Theorem 30**: the use of Goel's Theorem 5.6 and Remark 6.2 in the form "for dyadic
   X ≥ X_0 at most n/X⁴ points have X ≤ Q(z)H(z) < 2X". You have these theorems in Lean, so you can say
   whether this is what they give. Then tightness of the measures μ_i, the claim μ = F dm with 0 ≤ F ≤ 1,
   and the passage X → ∞.
8. **History.** The third version of the note deduced the planar statement from Theorem 23 by a circular
   step, and withdrew it (page 15, "Planar sets: what is and is not proved"). Theorem 30 is the repair.
   A repaired step deserves more suspicion than a fresh one.

### How it meets your notes

Your *Exact placement of dense lattice extremizers* (18 December, proposed proof) assumes that an exact
maximiser P has all but δ_0·R² of its points on lattice sites of a convex region Ω of area at most β·πR²,
with 1.2 < β < 3, and concludes t + Λ_{(1−ρ)R} ⊆ P ⊆ t + Λ_{(1+ρ)R}. You write that a proof of that
concentration hypothesis "would give a substantial further theorem".

**Theorem 30 is that hypothesis**, on Goel's three theorems. An exact maximiser with k distances has
D(P) ≤ (1 + o(1))·c_△·n/√log n, so for large k a similarity puts all but εn of its points on the lattice
points of a disc with (1 ± ε)n lattice points. Take Ω to be that disc: its area is at most (1 + 2ε)·πR²,
which is below 1.3·πR², and εn is below δ_0·R² once ε is small. So the two results together would say: on
Goel's Theorems 4.10, 5.2 and 5.6, every maximiser for large k lies between two concentric lattice discs
of radii (1 ± ρ)R. That is a statement about the shape of the extremal sets that neither result gives
alone. It rests on two proofs with one reader each, which is the reason for this request and for our
plan to audit *Exact placement* in return.

Two more contacts. Sections 1 to 9 of *Exact placement* contain a stability argument that is effective
(Theorem 1 there has errors O(u^{1/96})) but needs density above 1/3. Theorem 23 here has no density
condition and allows sublattices, but is not effective. Can the two be combined into an effective
Theorem 23? And the Remark after Corollary 31 notes that the proof of Lemma 24 uses of Z[ω] only
[14, Theorem 3.6(c)], so the same stability holds in Z[i] with c_□.

## What to send back

For each of 4a and 4b: the verdict (correct as written, correct after the listed repairs, or not proved),
the list of errors and gaps with page and line, and the steps you verified in full as against those you
followed without redoing. If you find the statement of Theorem 30 true but its proof wrong, say which you
believe.
