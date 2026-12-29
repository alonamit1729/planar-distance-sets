# Two factorizations of a pinned rotation (ChatGPT Astra, 28 December 2026)

- `Two-factors.pdf`: the note as first received (29 December 2026, 17 pages).
- `archive/`: four notes from the archive Alon sent the same day ("Two factors for Claude", 19 folders S01 to
  S19 with sources and check scripts; the whole archive is in the project files, not in this repository):
  `Two-factors-expanded.pdf` (S19, the note with all its lemmas proved, 33 pages), `Arbitrary-rank.pdf`
  (S07, cited as [7]), `Independent-generators.pdf` (S10, [10]), `Long-relations.pdf` (S11, [11]), and
  Astra's own guide `ASTRA-README.md`. `Long-relations-expanded.pdf` is the expanded [11] that Astra wrote
  for this audit (received 29 December 2026).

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

Second pass, 29 December 2026 (same reader); the rows for [11] are from the third pass, on the expanded
version. Grades: **verified** = every step reproduced; **followed** =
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
| [11] Section 1 | shortest relation tends to infinity; by [7] the image is a field L = F(J) | followed |
| [11] Sections 2 to 4 (expanded) | the induction of [7] redone with polylogarithmic bookkeeping: every surviving list of lines ends at a "terminal lattice" D/K with K spanned by relations of polylogarithmic length, and D contains every long axis | followed. Recomputed: the summation by parts in the prefix calculation (S_t ≤ −1/2), both flag bounds det J₀/√B_i ≫ 1 and ≫ (β_i/β₁)^(1/2), the case of a large kernel minimum (q = i/2 forced, polylogarithmically many J₀, gain 1/√det J₀, new minimum ≥ β₁/(log n)^C). The bookkeeping of which list returns to which node was read, not tracked |
| [11] Sections 5 to 8 | near and far pairs of lines in one terminal lattice; the long axes span the field; a shared coset; all kernel minima and U are polylogarithmic | followed; Sections 7 and 8 (shell choice, clearing denominators by the near pair, bounding lengths by the far pair, T + K_* = Q^r, ker P = K_*) verified given Section 5; Section 5 leans on the charts of [10], Sections 7 to 9 |
| [11] Section 9 (expanded) | index bound d_j ≪ B·∏_{i>j} N_i; sides ≥ n^c span L | verified |
| [11] Sections 10, 11 (expanded) | box rule for sides of several scales: Brun truncation by blocks, pivots from the left, errors charged column by column | followed. Checked: Bonferroni and the telescoped lower bound, the modulus exponent Σ 2(C+i)2^(−i) = 4C + 4, that groups before column i have no pivot left and factor out with their signed means, relative error L_i^(−1/2)(log L_i)^C. Constants not tracked |
| [11] Sections 12 to 14 (expanded) | the tests (split primes of L/F in U^δ < p ≤ n^ξ, bounded omissions), second moment over pins, exclusion of hyperplanes chosen later, truncation at small primes, the list of ≤ U^((h+1)κ) multipliers | followed; the count of omitted primes, the two identities behind the Markov step and the denominator argument recomputed |
| [11] Sections 15, 16 (expanded) | sieve on the graph of a rotation: a missed prime gives one linear congruence on the inputs, so the product of missed primes up to z is ≪ z^(2rA)/ρ; hence (3): ≪ √ρ·VΩ always, ≪ ρVΩ for ρ ≥ U^(−γ) | verified given the box rule |
| [11] Sections 17, 18 (expanded) | projection off the small relations; (4); each observed rotation λ lifts to a rational operator A_λ on the long coordinates with small norm and denominator | verified: (4) by the index of short parts, the graph has no vertical part because det Δ_S ≥ det T·det D and the remaining kernel has minimum ≥ U^(a′), and det Δ_S = [Γ₁:D]·det Γ₁·√det(1 + A*A) gives control |
| [11] Sections 19, 20 (expanded) | E-action on H₁ (errors are controlled kernel vectors, hence zero); the quotient Z; H₁ embeds; dim_E Z = 1 would make B, the discriminant, [I:M] and A_L all U^(o(1)) | verified, except that the bound for the multiplier norm A_L in Section 20 was only followed |
| [11] Sections 21, 22 (expanded) | a generic E-linear embedding Φ of Z keeps every observed match, its image is no field, so [7] (10) bounds all equal-norm pairs by O(V); translation by a witness handles the exceptional subspaces; with (3) the sifted matches number O(V²Ω), against ≫ V²Ω·Ω√(log n) | verified given (3) and [7] (10) |
| [11] Sections 23 to 25 | what the theorem gives from energy; a triangle criterion (6) | Section 23 item 1 followed (Shao's theorem, as in [7] Section 12, now read: correct); the rest not audited, not needed for the chain |
| Appendices N, O | sharp constant | rest on the dense-subset and gap theorems of Hexagon 2612.04304 and its companions, which are ours and unrefereed |

No error was found anywhere. What the passes support:

- **[7] is proved**: few distances and m points in a progression of rank r and volume V give m ≤ C_r√(Vd), or
  X in a field F(√−Δ). No independence, properness or comparable sides needed.
- **[10] is, as far as one careful reading goes, proved**: with rationally independent steps the field comes
  from a finite list and all but εn points are integers with embeddings O(n^(1/s)). This is Problem 8 of
  the equilateral note for independent steps. Sections 9 to 21 deserve a second reader.
- **[11], third pass on the expanded version (`archive/Long-relations-expanded.pdf`, 25 pages, received
  29 December 2026): no error found, and the part that is new is now verified.** The step that had
  looked most doubtful, Sections 17 to 22, holds up line by line: the observed rotations act on the long
  coordinates through a field E, every observed match is a relation in a quotient space Z, and either Z is
  one-dimensional (then every component of U is U^(o(1)), impossible) or a generic embedding of Z keeps all
  matches while destroying the field, which contradicts the count of [7]. The graph sieve of Sections 15 and
  16 is verified too. What is graded "followed" and so rests on one reading without every constant tracked:
  the refined induction of Sections 2 to 4 (its bookkeeping across nodes), Section 5 (it reuses the charts of
  [10], Sections 7 to 9), the box rule of Sections 10 and 11, and the sieve set-up of Sections 12 to 14.
  The stored check script reproduces its output (`python3 -I S11/check_relations.py`, finite examples only).
  The test case of the second pass still stands (N translates of an N × N square of Z[i] by multiples of a
  huge Gaussian integer has ≫ n distances).

## The chain from energy to the lattice, as it now stands

Hypotheses in full: X ⊂ ℂ has n points and D distinct distances.

1. **E(X) ≥ c·n³ and D = o(n)** ⟹ at least α(c)·n points of X lie in a progression of rank r(c) and volume
   O(n). Published input: Shao's theorem 2.1 applied to X, X, −X, −X; lines carry at most D + 1 points.
   Followed.
2. **D ≤ Cn/√log n** (any fixed C) ⟹ a positive fraction lies in a progression with rationally
   independent steps, rank ≤ r, volume O(n). This is [11]. Uses [7] Sections 1 to 11 (verified), [10]
   Sections 2, 7 to 12 (verified or followed), Sheffer–Zahl–de Zeeuw for lines. Followed throughout, core
   verified; no error found.
3. **Same hypothesis** ⟹ after a similarity X lies in a non-real number field L stable under conjugation,
   of degree ≤ r, from a finite list depending on C, c; all but εn points are integers of L with every
   embedding O(n^(1/[L:ℚ])). This is [10]. Sections 1 to 8 verified, 9 to 21 followed.
4. **D ≤ (c_tri + o(1))·n/√log n** (the sharp constant) ⟹ L = ℚ(√−3) and X is, up to o(n) points, a dense
   piece of the triangular lattice. This uses the gap and dense-subset theorems of Hexagon 2612.04304 v3
   and the companion note on non-CM fields. Those are ours, and unrefereed.

So: **energy E ≫ n³ plus the sharp distance bound gives the lattice, with no theorem of Price or Goel**,
provided steps 2 and 3 survive a second reader and the theorems of step 4 are accepted. Nothing in the
chain is known to be wrong. What rests on a single reading (this one): [10] Sections 9 to 21, and in [11]
the items graded "followed" above. A second, independent audit of [10] and [11] is the natural next check;
a fully written version (as was done for three generators) would be about 60 pages.

## What is still open

The supply of partners (equivalently E ≫ n³) for extremal sets. Few distances give an average base at
least √(log n)/C points at the same distance from the pin, but no common group of bounded rank. In a lattice
disc a circle whose squared radius has r distinct split prime factors carries 6·2^r points and its rotations
generate a group of rank r, against the threshold 2^(r−1) + 1.
