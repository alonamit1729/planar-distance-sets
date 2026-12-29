# Rigidity of distance patterns below 16 (ChatGPT Astra, 28 December 2026)

- `Rigid-patterns.pdf`, `Rigid-patterns.tex`: note S24 of Astra's campaign, as received on 29 December 2026
  (17 pages).
- `Displacement-final.pdf`: the final report of the campaign (S25, 61 pages). Its Part II is this note with
  four small changes of wording. The whole archive (S01 to S25) is in the project files, not in this
  repository.

What follows is Claude's audit of 29 December 2026: one reader, one pass. **verified** = every step
reproduced; **followed** = every step read and found plausible; **not audited** = not read closely.

## The claims

X is a set of n labelled points in the plane with D = o(n) distinct distances. A *realization* is a map
b : X → ℂ² such that pairs at equal distance in X have equal, nonzero values of q(b(x) − b(y)),
q(z) = z₁² + z₂². (Real realizations are the planar sets with the same equalities; distance classes may
merge.) An *admissible velocity* is a first-order motion keeping equal distances equal.

- **Theorem A.** If some Y ⊂ X with m ≥ αn points has |Y − Y| ≤ (16 − ε)m, or additive energy
  E(Y) ≥ (e₄ + ε)m³ (e₄ the energy of a 4-ball), then for large n every realization is a similarity and
  every admissible velocity is an infinitesimal similarity. So the pattern of equal distances determines X
  up to similarity, globally and to first order, even among complex realizations.
- **Theorem B.** If only E(X) ≥ δn³, the number of realizations with two given points sent to (0,0), (1,0)
  is at most a bound depending on δ.
- **Consequences.** Under Theorem A, X lies (after a similarity) in an imaginary quadratic field ℚ(ih),
  h² ∈ ℚ. Under Theorem B, the coordinates of X generate a number field of bounded degree.

## Audit

| part | what it does | status |
|---|---|---|
| Section 1 | a difference t with more than 4D + 2 occurrences (x, x + t ∈ X) is a translation in every realization and velocity: the map b(x) ↦ b(x + t) is an isometry of ℂ² moving every point by the same squared amount, so unless it is a translation its domain lies on a circle or on two lines, which carry at most 2D + 1 points each | verified |
| Section 2 | the lift g(x) = (x, all realizations, all velocities) has energy E(Y) − o(m³); and a subset Y′ of m − o(m) points with \|g(Y′) − g(Y′)\| ≤ \|Y − Y\| + o(m), by the triangle removal lemma | verified |
| Section 3 | the hypothesis passes to the lift; Shao's theorem or van Hintum–Keevash–Tiba put ≫ n lifted points in a progression with at most 3 generators; transfer to integers | verified, given the two cited theorems in the form already checked in [`../REVIEW.md`](../REVIEW.md) |
| Section 4 | realizations and velocities are then linear in 3 integer parameters; forms Q, F with at most D joint values; if the second map factors through the physical one, similarity | verified |
| Section 5 | the pencil F − λQ: nonzero determinant, all members of rank ≥ 2, except when Q and F share a linear factor; that case by lines in the (V₀, T) plane | verified; the three determinant computations redone |
| Section 6 | pairs on lines with ≥ k points: O(N²/k + NH) (complex Szemerédi–Trotter); reduction to pairs d = u − v, s = u + v with s in the polar line of d | verified |
| Section 7 | pairing of lines without a logarithm: weights a_j ≪ √(V/j), Σ b_j/√j ≪ √V for lines with nonzero third coordinate; extension from the piece to X | verified |
| Sections 8 to 10 | Theorem B: realizations are points of a linear section of a Segre variety, at most B = C(2r−2, r−1) components; a positive-dimensional component is excluded by factoring products in its function field and by rich lines in two projections | verified; the inputs Balog–Szemerédi–Gowers, Freiman, the degree of the Segre variety and the bound for components of a linear section are standard and were not rechecked |
| Section 10, consequences | number field of degree ≤ B; under Theorem A the field ℚ(ih); reversed labels and bisector energy | first two verified; the bisector-energy remark not audited |
| Sections 11, 12 | branch choices in sparse reconstruction (uses note S23) | not audited |
| Section 13 | a rigid set at four times the triangular constant with no piece of ratio below 16 (uses note S09) | not audited |
| Sections 14, 15 | sharpness: the integer points of a 4-ball in ℤ[√2]² have O(n/√log n) distances, ratio → 16, energy → e₄, and exactly 4 normalized realizations | followed |

**Verdict: no error found; Theorems A and B hold on this reading.** The proofs are short, use only
published tools (triangle removal, Shao, van Hintum–Keevash–Tiba, complex Szemerédi–Trotter,
Balog–Szemerédi–Gowers, Freiman), and nothing of Price, Goel, the earlier campaign notes or our own
unrefereed theorems. `python3 -I S24/check_patterns.py` reproduces its stored output (finite examples only).

## What it means here

- It is a rigidity theorem in a new regime: few distances and one additively structured piece force
  global rigidity of the whole set. It is asymptotic (no explicit n₀), and it needs D = o(n) together with
  the additive hypothesis, so it says nothing for D ≥ cn.
- Section 1 is finite and exact, and usable on its own: in any planar set, a difference vector that occurs
  more than 4D + 2 times is a common translation in every set with the same pattern.
- For the route to Erdős–Fishburn it gives the field of the three-generator theorem by a different and
  much shorter argument (any imaginary quadratic field, no bound on the discriminant or denominators, so
  the sieve of [`../three-generators`](../three-generators) is still needed there). It does not supply the
  missing additive structure for extremal sets.
