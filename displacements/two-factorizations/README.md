# Two factorizations of a pinned rotation (ChatGPT Astra, 28 December 2026)

`Two-factors.pdf` is the note as received from Alon on 29 December 2026 (17 pages). Its program
`check_factors.py` and the earlier notes of Astra's archive that it cites by number ([4], [7], [9] to [11],
[13] to [17]) were not sent. What follows is Claude's first reading, not an audit.

## What it claims

X is a set of n points with D = o(n) distances, E = Σ_t |X ∩ (X + t)|² its additive energy, and for three
points R = (y − z)/(x − z) when |y − z| = |x − z| (the rotation about the pin z that takes x to y).

- **Theorem 1.** Γ a finitely generated group of rotations of rank ≤ r. If for δn² bases (x, z) at least q
  points y have R ∈ Γ (y = x counts), then E ≫ n³, for (r, q) = (1, 2) and (2, 3); in general q = 2^(r−1) + 1
  (Section 14).
- **Theorem 2.** If on ≫ n² triples R factors in two of the three ways U(x)/V(y), I(x)J(z), K(y)L(z), then
  E ≫ n³.

Neither uses Price or Goel. The note says itself that the supply of partners is open.

## What was checked

| part | status |
|---|---|
| Section 1, fixed rotation: #{(x, z): Rx + (1 − R)z ∈ X} ≤ √(nE) | checked (two uses of Cauchy–Schwarz) |
| Section 1, rich affine maps: O(s) maps are γs-rich; if ≫ s are, then ≫ s are parallel or concurrent | the deduction is correct given complex Szemerédi–Trotter (Tóth) and Theorem 2.1 of Petridis, Roche-Newton, Rudnev, Warren; we did not check that the latter is stated over C |
| Section 1, R cannot depend on one role only | checked |
| Section 5, the displayed identity F = β_c f + B′(z − z′) + A(αz′ − β_c z) | checked by hand |
| Section 9, the formula for λ and the example x = A⁻², y = B⁻², z = −1/(AB) with R = A/B | checked by hand |
| Section 14, the count of words (r = 1: no pair; r = 2: at most 2) | checked |
| Sections 2 to 4, 6 to 8 (fibre sizes, rectangles) | read once; no error seen; the text is a sketch and every "≫" hides a pruning that should be written out |
| finitely many λ with \|S − λS\| ≤ K\|S\| ([13], reviewed in Section 12) | not checked here; it can be taken from the literature on sums of dilates (Krachun and Petrov; Conlon and Lim) instead of [13] |
| Sections 10 to 13 (places, landmarks, lifting), on which Theorem 1 rests | cannot be checked without [14], [16], [17] |

## Where it stands relative to this folder

- For a finite group Γ the hypothesis of Theorem 1 is a count for one fixed rotation and the conclusion is the
  first line of Section 1. With Γ the sixth roots of unity this is the hypothesis of
  [`../equilateral`](../equilateral) with any positive proportion in place of 38%. The new content is infinite
  Γ, where the rotation varies from base to base.
- The conclusion E ≫ n³ is weaker than what the equilateral note obtains above 38% (the triangular lattice).
  To go from E ≫ n³ to a field one needs the theorem for progressions of every rank
  ([`../every-rank`](../every-rank), Problem 8 of the equilateral note), proved only for rank ≤ 3. Section 16
  of the note refers to "proposed arguments [7, 10, 11]" for that step; we have not seen them.
- So the chain to the Erdős–Fishburn conclusion still has two open links: the supply of partners (or of
  equilateral triangles), and energy ≫ n³ ⟹ field.

## On supplying the partners

Few distances give, at an average base, at least √(log n)/C points y with |y − z| = |x − z|, an unbounded
number. What is not known is that the rotations between them lie in one group of bounded rank for a positive
proportion of the bases; that is already arithmetic information about the angles. In a lattice disc a circle
whose squared radius has r distinct split prime factors carries 6·2^r points and its rotations generate a
group of rank r, against the threshold 2^(r−1) + 1 of Section 14: the lattice passes with a factor to spare
at every rank, but nothing in the counting forces a general set to imitate this.
