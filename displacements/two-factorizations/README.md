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
(Appendix L) ⟹ X in a number field stable under conjugation ([7]) from a finite list, with most points
among integers of bounded embeddings ([10], [11]) ⟹ with the gap and dense-subset theorems of Hexagon
2612.04304, the triangular lattice at the sharp constant.

| part | status |
|---|---|
| Appendix L (energy to a progression, by Bogolyubov and Minkowski, no inverse theorem quoted) | read; standard; not checked in detail |
| [7] Section 11 (few distances ⟹ many perpendicular pairs ⟹ field or m ≤ C√(Vd)) | followed, correct; same reduction as Lemma 1 and Theorem 4 of [`../every-rank`](../every-rank), found independently |
| [7] Sections 6, 8, 10 (scalar field of a family of lines; pairing a strong list with a weak list) | followed, correct |
| [7] Sections 3 to 5, 7, 9 (weak and strong lemmas for arbitrary lattices, by flags and prefixes) | read; tested against examples (skew boxes, lattice discs, spreads from a field), not verified |
| [10] Sections 1 to 3 (the count for boxes with comparable sides = Problem 7 of the every-rank note) | followed, correct, with one step completed (the pairing of half-dimensional lines with smaller ones needs the strong/weak pairing of [7] Section 10, not Cauchy–Schwarz) |
| [10] Section 3, correction to Remark 6 of the every-rank note | Astra is right: Q(i·2^(1/4)) is not CM, in degree 4. Our note is corrected |
| [10] Sections 4 to 21 (unequal sides, order bound, sieve, outliers: finite list of fields, integers in a box) | not audited |
| [11] (progressions with dependent steps) | not audited |
| Appendices N, O (sharp constant) | rest on the dense-subset and gap theorems of Hexagon 2612.04304 and its companions, which are ours and unrefereed |

So the qualitative statement "few distances and a piece in a progression of any fixed rank put X in a
field" now has a proof that we have followed for boxes with comparable sides, and read but not verified in
general. The quantitative statements that the application needs ([10] Sections 4 to 21 and [11], about
110 pages of TeX source between them) are unaudited.

## What is still open

The supply of partners (equivalently E ≫ n³) for extremal sets. Few distances give an average base at
least √(log n)/C points at the same distance from the pin, but no common group of bounded rank. In a lattice
disc a circle whose squared radius has r distinct split prime factors carries 6·2^r points and its rotations
generate a group of rank r, against the threshold 2^(r−1) + 1.
