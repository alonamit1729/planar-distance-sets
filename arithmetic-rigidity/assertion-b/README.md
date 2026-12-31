# The proof of Assertion B in Price's manuscript: a reading with constants

30 December 2026. A side note of the paper *Arithmetic rigidity of planar sets with few distinct distances*
([Hexagon 2612.04304](https://hexagonmath.org/2612.04304)), whose conditional theorems use Assertion B of
Price, *A proof of the planar Erdős distinct distances conjecture*
([Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1)), in a form stronger than the printed one.

| file | what it is |
|---|---|
| [`assertion-b.pdf`](assertion-b.pdf) ([`.tex`](assertion-b.tex)) | The report, 46 pages: what was read, the statement that the proof gives, every use of the bound on distances, where the proportion comes from, the 14 quoted statements against their sources, the comparison with the earlier readings, the target for a formal proof and the parts proved in Lean, what remains. |
| [`reading-log.md`](reading-log.md) | The record of the reading, section by section, in the order in which it was made: every step with its verdict and the constants. Its last section compares it with the notes of 19 December. |
| [`../lean/ArithmeticRigidity/PriceB.lean`](../lean/ArithmeticRigidity/PriceB.lean) | The statement `PriceB c` that a formal proof of Assertion B should target, and two deductions from it, compiled (no `sorry`): `PriceB (9/10)` gives (P2) of the paper, and (P1) with `PriceB (9/10)` gives Goel's Proposition 3.9 at the constant 1. The statement itself is not proved in Lean. |
| [`../lean/ArithmeticRigidity/AssertionB/`](../lean/ArithmeticRigidity/AssertionB) | The parts of the proof that are proved in Lean (no `sorry`, standard axioms only), in 31 files. `PairsToPoints.lean`: the count of Section 22.6 that turns retained pairs into points, with every constant explicit (Lemma 1 of the report, Steps 1 to 4). `Cut.lean`: the cut and the count of colours of Section 25.6, for a cut at any level (the arithmetic of Proposition 2). `Box.lean`: the last paragraph of the proof; it reduces `PriceB c` to the statement `PriceBCore c` that Sections 9 to 25 produce. `Overlap.lean`: estimate (22.4) of Section 22.2, the bound for the overlap of a set of small doubling with a rotated copy, with the explicit constants `C = 4` and `c = 1/14`, and the step of Section 25.2 that rests on it. `HeightCount.lean`: at most `exp(7 d² (q + 1))` elements of a number field of degree `d` have height at most `q`. `SmallMatches.lean`: the omissions of Section 22.2 that rest on this count; the last one takes a bound for a sum of squares as a hypothesis. `RichMotions.lean`: that bound from the theorem of Guth and Katz on rich motions in its usual form (`RichMotionTail`), which stays a hypothesis. `RotatedSums.lean`: the additive estimate of Section 22.3, the sum of the copies of the progression rotated by a basis has at most `n exp(40 d³ R⁴)` elements. `ModuleOverE.lean`: the algebra of Section 22.3: the field of rotations has a basis of products of at most `d − 1` significant rotations (the manuscript allows `d²`), their integral multiples `γ_j`, the relations of size `H` with their span `N_H`, and a level `e^{R⁵} ≤ H ≤ e^{2R⁵}` with `N_H = N_{H e^{2R³}}`. `Lifting.lean`: Section 22.4: the count for one rotation, the identities `s = αc` and `t = αc′`, the common integer `m₀ ≤ e^{R³}`, and equation (22.7). `IntegralBasis.lean`: the discriminant `Δ` of the basis `γ_j` is a nonzero integer with `|Δ| ≤ d! (d G²)^d`; it bounds the discriminant of `E` and the square of the index of the span of the `γ_j`, and `Δ z` has integer coordinates of controlled size in this basis for every integer `z` of `E`. `Evaluations.lean`: the count of evaluations of Section 22.3: at most `n e^{R⁷}` values `αx` for `x ∈ 𝒪_E^r` with conjugates at most `e^{R⁶} M_i`, when `2rd ≤ R` and `8d ≤ R`. `Rounding.lean`: every element of `E ⊗ ℝ` is within `e^{R³}`, at every place, of an integer of `E` (rounding in the basis `γ_j`). `LatticeCount.lean`: estimate (22.5) of Section 22.3: the quotient `W_* = E^r / N_H`, its lattice `Λ` and the convex body `𝒦`; every element of `Λ ∩ 𝒦` has an integral lift with conjugates at most `(1 + r H e^{R³}) M_i`, evaluation is injective on `Λ ∩ 𝒦`, and so `Λ ∩ 𝒦` is finite with at most `n e^{R⁷}` elements. `Cramer.lean`: Cramer's rule with a cleared denominator: for a basis of `E^m` of integral vectors with conjugates at most `B`, one integer `D ≤ (m! B^m)^d` makes the coordinates of every integral vector integral. `LongIndices.lean`: the last paragraph of Section 22.3: the span `W₀` of the long directions, the projection `ψ`, and the 2 consequences with one integer `D ≤ e^{R¹⁰}`: the classes `ψ(w_i)` have integral coordinates with conjugates at most `e^{R¹⁰}` in a basis of classes of standard vectors after multiplication by `D`, and `D (Λ ∩ W₀) ⊆ Λ₀`. `ProjectionFibers.lean`: the first count of Section 22.5 up to estimate (22.9): with `T` the number of values of `ψ([x])` on the box of `B`, `m₁ = |B|/T` and `Z` the set of that section, `m₁ ≤ |Z|`, `|Z − Z| ≤ 35^r m₁`, `T ≤ e^{R¹⁰}`, the classes `z = ψ([c + x])` take at most `9^r T` values, and for one rotation `u` and one class `z` there are at most `m₁ exp(18 r − h(u)/(14 d))` source displacements. `ClearedProjection.lean`: for a class `z ≠ 0` there is a nonzero integer `ζ` of `E` with conjugates at most `e^{R¹¹}` such that the denominator ideal of `u` divides `(ζ)` for every rotation `u` that has a source displacement with class `z`. `FixedIdeal.lean`: the count at a fixed ideal that Section 22.2 states and Section 22.5 uses: two rotations with the same denominator ideal differ by a unit, and at most `(2q + 2)^m e^{9m²}` rotations of a field of degree `m` with a given denominator ideal have all conjugates at most `e^q`. `DenominatorSum.lean`: the sum over the denominators of Section 22.5: the denominator ideal is the intersection of a part at the primes up to `R^J`, which the list of (22.3) determines, and a part above `R^J`, which divides one ideal with at most `2 [E:ℚ] R¹¹` prime factors, all of norm above `R^J`; so the sum of `N(𝔟)^{−θ}` over the denominators `𝔟` is at most `e` times the length of the list for every `θ ≥ 1/(112 d)`, and the product (22.10) is at most `e`. `NonzeroProjection.lean`: the first count of Section 22.5 for one pair of offsets: the pairs of a listed rotation `u` with `F₀ ≤ h(u) ≤ R²` and a source displacement of class `z ≠ 0` number at most `9^r |B| exp(18 r − F₀/(28 d)) (2R² + 2)^m e^{9m² + 1}` times the length of the list, where `m = [E:ℚ]` and `d = [K:ℚ]`. `ValuationBasis.lean`: the algebra at one prime for the second count of Section 22.5, with no localization: among finitely many vectors over a field with a valuation there is an independent subfamily in which all of them have coordinates in the valuation ring; and if the vectors span a space of dimension at least 2, `u p^{k+1}` is integral at a prime above `p`, `u p^k` is not and `p ∤ m`, there are 2 of them whose integer coefficients in any combination that `m u` maps to an integral combination are divisible by `p^{k+1}` as soon as the other coefficients are. `BoxCongruences.lean`: the count behind (22.11): let `X` be a set of integer vectors with `|x_i| ≤ L_i` and `S` a set of coordinates; if for each prime power `p^j ∥ Q` there are 2 coordinates outside `S` in which congruence modulo `p^j` of two members of `X` that agree on `S` follows from their congruence in the other coordinates outside `S`, then `#X · Q² ≤ ∏_{i ∈ S} (2L_i + 1) · ∏_{i ∉ S} (2L_i + Q)`; the 2 coordinates may depend on `p` (one injection and the Chinese remainder theorem). `ZeroProjection.lean`: estimate (22.11): the least positive integer `q(u)` with `q(u) u` integral (`intDen`), which is the `∏ p^{j_p}` of the manuscript, with `q(u) ≤ N_E den_E u ≤ e^{h(u)}` and the prime of `E` above `p` at which `u p^{j_p}` is integral and `u p^{j_p − 1}` is not; one integer `m ≤ e^{R¹⁰ + R³}` such that `m u [c + x]` is the class of an integral vector that vanishes at the short indices; and the count: if `dim_E W₀ ≥ 2`, a rotation `u` of height at most `R²` has at most `8^r ∏(2M_i + 1) / Q²` source displacements of class `z = 0`, for `Q` the part of `q(u)` prime to `m` or any part of it. `ZeroProjectionSum.lean`: the rest of the second count, for one pair of offsets: (22.11) to the power 3/4 times (22.9) at `z = 0` to the power 1/4, which gives `8^r ∏(2M_i + 1) · Q(u)^{−3/2} · exp(9r/2 − h(u)/(56d))` for one rotation, with `Q(u)` the part of `q(u)` at the primes `p > R^J` that do not divide `m`; the denominator ideal as the intersection of its parts at the primes above `p ≤ R^J`, above `p > R^J` with `p ∣ m`, and above `p > R^J` with `p ∤ m`; the sum of `N^{−θ}` over the second parts, at most `e` by the product (22.10) over the prime ideals that divide `m`; the third parts, which contain `Q(u)`: at most `Q^{1/8}` ideals contain an integer `Q` whose prime factors are above `2^{8[E:ℚ]}`, and `∑ Q^{−11/8} ≤ 4`; and the count: the pairs of a rotation `u` from the list with `F₀ ≤ h(u) ≤ R²` and a displacement of class `z = 0` number at most `8^r ∏(2M_i + 1) · exp(9r/2 − F₀/(112d)) · (2R² + 2)^m e^{9m² + 1} · 4` times the length of the list. `ExceptionalPairs.lean`: the sum over the pairs of offsets, which ends Section 22.5: the solutions of the motion equation (22.6) for a pair of offsets, the vector `c` of two witnesses, and the pairs of a rotation and a displacement that are exceptional for a pair of offsets (only one rotation occurs, or `z ≠ 0`, or `dim_E W₀ ≥ 2`); for one pair of offsets they number at most the sum of the bound for one rotation and the bounds of the 2 counts, and for a set of pairs of offsets at most its size times that sum; in the ranges of the manuscript (`r ≤ R^0.01`, `|U| ≤ e^{R^0.005} n`, `∏(2M_i + 1) ≤ e^{R^0.01} n`, at most `e^{4R^0.01}` pairs of offsets, a list of at most `e^{R^0.1}` members, `F₀ = R^0.2`) and for `224 d ≤ R^0.02` this is at most `n exp(−R^0.18)`, the bound that the manuscript states. `ComparisonCost.lean`: the first step of Section 22.6, the cost of the comparisons in the exceptional cases: the passing pairs in the products of the parts of the domain of one motion, by the second and third lines of (22.2); the sum over the label pairs, the translations (first moment) and the rotations, with the diagonal and with `n²` comparisons for each exceptional pair of a rotation and a displacement; the labels `(s_p, ψ([x_p]))` of the points, at most `e^{5R⁹}` of them, so at most `e^{R¹¹}` pairs of labels; and the cost: the exceptional comparisons whose ratio is a listed rotation with `R^0.2 ≤ h(u) ≤ R²` and whose first segment passes number at most `3 R^{C₀} e^{−R^0.18} ω n³`, which is at most `R^{−100} ω n³` for `R ≥ (100 (C₀ + 101))^100`. `LabelRelation.lean`: the rest of Section 22.6 as far as Assertion B uses it: the relation of (22.12) as a set of pairs of labels, with every label in at most `e^{4R^0.01}` pairs on either side; a comparison whose ratio is one of the rotations and whose first segment is outside the relation is exceptional; the comparisons between retained segments of one colour, the first one outside the relation, are of 4 kinds (ratio that fails (22.3), ratio of height at most `R^0.2`, motion with fewer than `n e^{−R⁴}` point matches, exceptional) and number at most `(c₂ + 12 C₁ C + 3) ω n³ R^0.21`; and the conclusion, with `c = c₂ + 12 C₁ C + 3`: at least `(θ − √(c C* R^−0.15)) ω n²` retained segments are in the relation, `(θ − √(c C* R^−0.15) − e^{−R} − 2 e^{−R^0.01}) n² ≤ C₁ |𝓔|`, and `dim_E W₀ = 1` when `√(c C* R^−0.15) < θ`. `LatticePoints.lean`: the geometry of numbers that Section 22.7 uses, with multiplicity (Mathlib has it for one lattice point): if a set has measure above `k` times that of a fundamental domain, some point lies in more than `k` of its translates by the lattice; a convex symmetric set of measure above `k 2^dim` times the covolume holds more than `k` lattice points; and for a nonzero fractional ideal `I` of a number field `K` and numbers `f_w` at the places, if the box `|x|_w < f_w` holds at most `N` elements of `I`, then `∏ f_w^{m_w} ≤ N √|disc K| N(I)`, the product over all embeddings. `IdealRadii.lean`: the first 2 paragraphs of Section 22.7: for a generator `w∗ = w_{i₀} ≠ 0`, the module `𝔞 = {a ∈ E : a w∗ ∈ Λ}` is a fractional ideal that contains 1, and `Λ ∩ W₀ = 𝔞 w∗` when `dim_E W₀ = 1`; the set `𝒞` of the `λ ∈ E ⊗ ℝ` with `λ w∗ ∈ 𝒦` is bounded and is a product of intervals and disks over the places (if `|c|_w ≤ |μ_w|_w` at every place `w` for some `μ_w ∈ 𝒞`, then `c ∈ 𝒞`); the radii `T_σ`, the suprema of the moduli on `𝒞`, are at least 1; and the volume estimate `∏_σ T_σ ≤ n e^{R⁷} √|disc E| N𝔞`, without the factor `exp(O(d log 2d))` of the manuscript; and if `z w∗` is the class of a vector with conjugates at most `s M_i`, then `|σ z| ≤ s T_σ` for every embedding. `Chain.lean`: one theorem with the strong Erdős–Fishburn conjecture for large `k` as conclusion and, as hypotheses, the 5 statements that a machine-checked proof still has to supply: the classical list, Bernays's theorem, Assertion A (which has a formal proof outside this project since 30 December, see [`requests-for-astra/2026-12-30-reply/`](../../requests-for-astra/2026-12-30-reply)), the core of Assertion B, and Assertion C below the constant 1. |
| [`../lean/AssertionBAudit.lean`](../lean/AssertionBAudit.lean), [`.log`](../lean/AssertionBAudit.log) | The check that these theorems use no `sorry` and no axiom beyond the 3 standard ones, and its output. |
| [`guth-katz-bridge/`](guth-katz-bridge) | The check that PriceEntropy24, Astra's Lean proof of Price's Assertion A, proves the theorem of Guth and Katz on rich motions in the form `RichMotionTail` that our project assumes: the bridge file, its output, the logs of two kernels, and a note on what this shows and what it does not. |

## What was read

Version 1 of the manuscript, 68 of its 113 pages: Section 25, where Assertion B is proved, Sections 9 to 24,
and what they use from Part I (the estimates (2.1), (2.2), (2.6) to (2.9), (2.11) and Lemma 2.1 of Section 2;
Section 5; Lemma 6.1; Sections 8.5 and 8.6). One reader, in the order of the proof, every inequality recomputed
with its constants, except the estimate (5.3), which is a direct application of a theorem of Sanders.

## What was found

- No error and no gap. Six points of wording, none of which affects a proof.
- Read with its constants, the proof gives more than the printed assertion. For every fixed constant `C` in
  `D(P) <= C n / sqrt(log 2n)`, every `delta > 0` and every `c0 < 9/10`, every large set that lies after a
  similarity in a conjugation-stable number field of degree at most `100 (log log 2n)^2` has a subset of at least
  `c0 n` points that admits a box of parameter `(log 2n)^delta` and degree at most `100 (log log 2n)^2`.
  This contains (P2) of the paper.
- The bound on distances enters at 22 places, each time for the set at hand and with a power of `log 2n` to
  spare.
- The proportion 9/10 comes from one cut in Section 25.6. With the cut moved, the same proof gives
  `1 - 1/5770` with the parameters of the manuscript, and every proportion below 1 after one parameter is made
  smaller. With that, Theorem C of the paper would hold for every `c < 0.97303...` in place of `c < 0.87573...`.
  The paper does not use this.
- The 14 statements quoted from other works agree with their sources.
- The passages that decide the proportion are finite counts and inequalities, and they are now proved in Lean:
  the count of Section 22.6 (the constant `C` enters one term only, and that term tends to 0), the cut and the
  colours of Section 25.6 (with `eta = a / 10^5` the cut may be at any level up to 5770, and not at 5771), and the
  last paragraph. Of the estimates that these counts take as hypotheses, Section 22.2 is proved in Lean as
  well: (22.4) with the constants `C = 4` and `c = 1/14`, for every element of the field and not only for
  rotations; the count of the rotations of small height, `exp(7 d² (q + 1))`; the count for a fixed
  denominator ideal, `(2q + 2)^m e^{9m²}` in a field of degree `m`; and the omissions of that
  section. One thing is missing there: the theorem of Guth and
  Katz on rich motions, which is a hypothesis in our project. That theorem has a formal proof elsewhere:
  Astra's Lean project for Assertion A proves it in the form that is assumed
  ([`guth-katz-bridge/`](guth-katz-bridge)). Section 22.3 is proved: the field of
  rotations has a basis of products of at most `d − 1` significant rotations, the sum of the copies of the
  progression rotated by this basis has at most `n exp(40 d³ R⁴)` elements, the level `H` exists, the integral
  vectors with conjugates at most `e^{R⁶} M_i` have at most `n e^{R⁷}` evaluations, every element of `E ⊗ ℝ` is
  within `e^{R³}` of an integer of `E`, estimate (22.5) holds (the lattice `Λ` has at most `n e^{R⁷}` points
  in the convex body `𝒦`), and the 2 consequences for the long indices hold with one integer `D ≤ e^{R¹⁰}`.
  Two conditions that the manuscript does not state are used, `2rd ≤ R` and `8d ≤ R`; they hold there for
  large `R`. That `𝒦` is compact and convex is not formalized; the Lean proofs for Section 22.7 do not need it.
  Section 22.4 is proved:
  the lifted motion equation (22.7), with the integer `m₀ ≤ e^{R³}` for `R ≥ 4d + 3`. Of Section 22.5 the first
  count is proved for one pair of offsets: estimate (22.9), in which `O(r + 1)` is `18 r` and `c₁ = 1/14`; for a
  class `z ≠ 0`, a nonzero integer `ζ` of `E` with conjugates at most `e^{R¹¹}` whose ideal the denominator of
  every rotation that occurs divides; the sum over the denominators, in which the product (22.10) is at most
  `e`; and the count itself: the pairs of a rotation `u` from the list of (22.3) with `F₀ ≤ h(u) ≤ R²` and a
  displacement with `z ≠ 0` number at most `9^r |B| exp(18 r − F₀/(28 d)) (2R² + 2)^m e^{9m² + 1}` times the
  length of the list, which is `|B| e^{−R^{0.2 − o(1)}}` in the ranges of the manuscript. Of the second
  count, for the class `z = 0` when the long directions span a space of dimension at least 2, the main
  estimate (22.11) is proved for one rotation `u`: at most `8^r ∏(2M_i + 1) / Q²` displacements, where `Q` is
  the part prime to one integer `m ≤ e^{R¹⁰ + R³}` of the least positive integer `q` with `q u` integral, and
  the product is `|B|` for a proper progression. The sum over the rotations follows: (22.11) to the power
  3/4 and (22.9) to the power 1/4, the product (22.10) at the primes that divide `m`, and a count of the
  denominators at the other primes, give at most
  `8^r ∏(2M_i + 1) exp(9r/2 − F₀/(112 d)) (2R² + 2)^m e^{9m² + 1} · 4` times the length of the list for the
  pairs of a listed rotation with `F₀ ≤ h(u) ≤ R²` and a displacement with `z = 0`, for one pair of offsets.
  This is again `|B| e^{−R^{0.2 − o(1)}}` in the ranges of the manuscript. The sum over the pairs of offsets
  ends the section: with the count for one rotation of Section 22.4, the pairs of a rotation and a displacement
  that are exceptional for at least one pair of offsets number at most `n exp(−R^0.18)`, in the ranges of the
  manuscript and for `224 d ≤ R^0.02`. So Sections 22.2 to 22.5 are formalized. So is Section 22.6,
  apart from 2 passages that Assertion B does not use. The comparisons of segments in the exceptional cases of
  Section 22.5, with a passing first segment, number at most `3 R^{C₀} e^{−R^0.18} ω n³`, under the second and
  third lines of (22.2) and for `2n ≥ e^{R¹⁰⁰}`; the manuscript states the cost `o(ω n³ R^{−100})`. With that,
  the comparisons between retained segments of one colour outside the relation of (22.12) are all counted, at
  most `(c₂ + 12 C₁ C + 3) ω n³ R^0.21` of them, so the relation has at least `(θ − o(1)) n² / C₁` pairs and
  `dim_E W₀ = 1`. These theorems take as hypotheses the bound (22.2), the retained segments with their colours
  and the exceptions to (22.3), and the theorem of Guth and Katz. Of Section 22.7 the first 2 paragraphs are
  proved: when the long directions span a line with generator `w∗`, the lattice points on it are `𝔞 w∗` for a
  fractional ideal `𝔞` of the field of rotations `E`, and the radii `T_σ` (the largest moduli of the `λ` with
  `λ w∗` in the convex body) satisfy `∏_σ T_σ ≤ n e^{R⁷} √|disc E| N𝔞`. The manuscript has a further factor
  `exp(O(d log 2d))`, which is not needed. The last paragraph of Section 22.7, which builds the box from the
  relation of (22.12), is not formalized yet. The other estimates are not formalized.

## What this is, and what it is not

This is the third reading of these sections. On 19 December 2026 each of Sections 9 to 25 was read twice, in
4 segments, by separate sessions ([`../journal/`](../journal), files `P-audit-sec*.md` and `P2-audit-sec*.md`).
Those notes were opened only after this reading and a first version of the report were complete. All three
readings report no error, and they agree on every constant; the observations on the proportion had been made on
19 December. What this reading adds is one reader for the whole chain, the tools from Part I, all 14 sources,
and a uniform statement with its Lean form.

All three readings are by sessions of Claude. No human has checked the proof of Assertion B. A proof assistant
has checked the 19 passages named above and nothing else of the 68 pages. Not read here: Assertion A (the field that Assertion B starts from), Assertion C, and Goel's
Proposition 3.4 (the field for a constant above 1).

## Checking

- `latexmk -pdf assertion-b.tex` rebuilds the report.
- Line numbers in the log refer to the TeX source `89-proof.tex` of the manuscript
  (`https://hexagonmath.org/src/2612.03581v1`), which is not copied here.
- `cd ../lean && lake exe cache get && lake build` checks the Lean files; then
  `lake env lean AssertionBAudit.lean` reproduces `AssertionBAudit.log` (every line must start with `PASS` or
  belong to a printed statement).
