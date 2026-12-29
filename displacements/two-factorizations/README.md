# Two factorizations of a pinned rotation (ChatGPT Astra, 28 December 2026)

- `Two-factors.pdf`: the note as first received (29 December 2026, 17 pages).
- `archive/`: four notes from the archive Alon sent the same day ("Two factors for Claude", 19 folders S01 to
  S19 with sources and check scripts; the whole archive is in the project files, not in this repository):
  `Two-factors-expanded.pdf` (S19, the note with all its lemmas proved, 33 pages), `Arbitrary-rank.pdf`
  (S07, cited as [7]), `Independent-generators.pdf` (S10, [10]), `Long-relations.pdf` (S11, [11]), and
  Astra's own guide `ASTRA-README.md`.

What follows is Claude's audit of 29 December 2026. One reader, one pass; "followed" means every step was
reproduced, not that constants in the prunings were tracked.

## The claims

X has n points and D = o(n) distances (only used: every line and circle has o(n) points);
E = Σ_t |X ∩ (X + t)|²; for |y − z| = |x − z|, R = (y − z)/(x − z).

- **Theorem 2.** If on ≫ n² triples R factors in two of the ways U(x)/V(y), I(x)J(z), K(y)L(z), then E ≫ n³.
- **Theorem 1.** Γ a finitely generated group of rotations of rank ≤ r with algebraic part of bounded
  degree. If δn² bases (x, z) have at least q points y with R ∈ Γ (y = x counts), then E ≫ n³, for
  (r, q) = (1, 2), (2, 3), and in general q = 2^(r−1) + 1.

## Audit of Theorems 1 and 2 (expanded version)

| part | what it does | status |
|---|---|---|
| Section 1 | fixed rotation costs √(nE); R cannot depend on one role only | followed, correct |
| Appendix E | at most O(s) similarities are γs-rich between sets of size O(s) (nearest-neighbour discs) | followed, correct; this replaces the two incidence theorems of the first version |
| Appendices A, F | graph lemma; many rich maps ⟹ ≫ s parallel or concurrent (small tripling in the affine group, commutators, dilations) | followed, correct. One sentence to add in F: \|T₆\| ≥ l, so l ≪ √s and s/l → ∞ |
| Appendices B to D | \|S − λS\| ≤ K\|S\| leaves finitely many λ (model in Z/q, Bogolyubov, two polynomial collisions) | followed, correct |
| Sections 2 to 4 | the three fibre sizes are comparable on a positive proportion | followed, correct |
| Sections 5, 6 | bounded fibres: the pins end on one circle | followed, both identities and both final formulas recomputed, correct |
| Sections 7 to 9 | large fibres: concurrence excluded, rectangles, the dilation cycle λ | followed, correct |
| Sections 10 to 12 | a pair whose logs separate gives a second factorization (lifting, third origin, landmarks) | followed, correct |
| Appendices G, H | r places for which bounded boxes hold boundedly many group elements | followed; the commutative algebra is standard and was not rechecked line by line |
| Sections 13, 14 | marks P and T, opposite and tied pairs, the count of words | followed, correct |
| Appendices I to K.2 | moment of the orbit size; short products; unbounded rank | not audited |

Verdict: no error found in Theorems 1 and 2. The proofs are terse but complete enough to follow, and they
use nothing of Price or Goel. `python3 S19/replay.py` in the archive reproduces the stored outputs of the
check scripts (finite examples only).

## Audit of the step from energy to a field

The chain claimed in Appendices L to O: E ≫ n³ ⟹ a piece in a progression of bounded rank and volume O(n)
(Appendix L) ⟹ a piece in a progression with rationally independent steps ([11]) ⟹ X in a number field
stable under conjugation, from a finite list, with all but εn points among integers of bounded embeddings
([7], [10]) ⟹ with the gap and dense-subset theorems of Hexagon 2612.04304, the triangular lattice at the
sharp constant.

Second pass, 29 December 2026 (same reader). Grades: **verified** = every step reproduced; **followed** =
every step read and found plausible, displayed identities recomputed, prunings not tracked; **read** = the
argument's plan is clear but steps could not be confirmed from the text.

| part | what it does | status |
|---|---|---|
| Appendix L | energy to a progression (Bogolyubov, Minkowski) | followed |
| [7] Sections 2 to 5 | weak lemma: the j-th richest of a family of disjoint rational subspaces has at most C√(V/j) lattice points of the unit ball, for any lattice and any rational map with kernel minimum bounded below (prefixes, last large span, kernel flag, first crossing) | verified |
| [7] Sections 6 to 9 | strong lemma: Σ w_j*/√j ≪ √V outside full scalar-field families; images outside a subspace; packing of a polynomial family of planes by a rank argument | verified |
| [7] Sections 10, 11 | pairing a line with its perpendicular costs O(V) unless the metric is defined over the scalar field; the theorem m ≤ C√(Vd) or X ⊂ F(√−Δ) | verified |
| [7] Sections 12 to 14 | applications through Shao's theorem; the six-ball constant | not audited |
| [10] Sections 1 to 6 | the count for boxes with independent steps, thin sides included; the field | verified, with one step completed in Section 3 (pair half-dimensional lines with smaller ones by the strong/weak pairing, not by Cauchy–Schwarz) |
| [10] Sections 7, 8 | a cluster of ≫ (log n)^c nearby field lines with nearby perpendiculars; a primitive scalar acting on one plane with polylogarithmic norm and denominator | verified |
| [10] Sections 9 to 11 | two derivatives extend the bound to the whole space; the perpendicular operator; local Smith forms; discriminant, index and multiplier norm are polylogarithmic; N_j ≍ n^(1/r) | followed; the identities DX′ = X′A, 2X′B₁X′ = DX″ − X″A and s ≤ e′₁₂ + 2e₂₃ recomputed |
| [10] Sections 12 to 17 | the sieve over split primes of L/F: survival product ≫ √(log U/log n), second moment over pins, proper-subfield multipliers by pole depth, generating multipliers by U ≪ (hT)^C | followed; it is the sieve of [`../three-generators`](../three-generators) carried to a relative quadratic extension, and each step has its counterpart there |
| [10] Sections 18 to 21 | outlying pins: denominator and height of a pin satisfy QH ≪ √(log n); all but εn points among integers of bounded embeddings | followed |
| [11] Sections 1, 5 to 8 | shortest relation tends to infinity; near and far pairs; the long axes span the field; all kernel minima are polylogarithmic | followed |
| [11] Sections 2 to 4 | a refinement of the induction of [7] with polylogarithmic bookkeeping ("terminal lattices") | read; the statements are plausible, the text is too compressed to confirm |
| [11] Sections 9 to 16 | a box sieve with sides of several scales (triangular CRT), the sieve on the graph of a rotation with "missed" primes | read |
| [11] Sections 17 to 22 | the long coordinates carry an action of the field generated by the observed rotations; a quotient space Z; if dim Z ≥ 2 a generic re-embedding keeps every observed match and contradicts [7] | read; the idea is clear and attractive, Sections 18 and 19 could not be confirmed |
| Appendices N, O | sharp constant | rest on the dense-subset and gap theorems of Hexagon 2612.04304 and its companions, which are ours and unrefereed |

No error was found anywhere. What the second pass supports:

- **[7] is proved**: few distances and m points in a progression of rank r and volume V give m ≤ C_r√(Vd), or
  X in a field F(√−Δ). No independence, properness or comparable sides needed.
- **[10] is, as far as one careful reading goes, proved**: with rationally independent steps the field comes
  from a finite list and all but εn points are integers with embeddings O(n^(1/s)). This is Problem 8 of
  the equilateral note for independent steps. Sections 9 to 21 deserve a second reader.
- **[11] is not certified.** It is needed to pass from a progression given by an inverse theorem (whose
  steps may satisfy long rational relations) to one with independent steps. Its plan is coherent, and one
  natural test case behaves as it predicts (N translates of an N × N square of Z[i] by multiples of a huge
  Gaussian integer: a rank 3 progression of volume n with a long relation; it has ≫ n distances, because a
  short arc of a large circle carries at most 2 lattice points). An expanded version of Sections 2 to 4 and
  15 to 19, like the expanded version of the two-factorizations note, is what an audit needs.

## What is still open

The supply of partners (equivalently E ≫ n³) for extremal sets. Few distances give an average base at
least √(log n)/C points at the same distance from the pin, but no common group of bounded rank. In a lattice
disc a circle whose squared radius has r distinct split prime factors carries 6·2^r points and its rotations
generate a group of rank r, against the threshold 2^(r−1) + 1.
