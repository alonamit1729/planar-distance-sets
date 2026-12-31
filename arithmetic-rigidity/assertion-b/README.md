# The proof of Assertion B in Price's manuscript: a reading with constants

30 December 2026. A side note of the paper *Arithmetic rigidity of planar sets with few distinct distances*
([Hexagon 2612.04304](https://hexagonmath.org/2612.04304)), whose conditional theorems use Assertion B of
Price, *A proof of the planar Erdős distinct distances conjecture*
([Hexagon 2612.03581v1](https://hexagonmath.org/2612.03581v1)), in a form stronger than the printed one.

| file | what it is |
|---|---|
| [`assertion-b.pdf`](assertion-b.pdf) ([`.tex`](assertion-b.tex)) | The report, 76 pages: what was read, the statement that the proof gives, every use of the bound on distances, where the proportion comes from, the 14 quoted statements against their sources, the comparison with the earlier readings, the target for a formal proof and the parts proved in Lean, what remains. |
| [`reading-log.md`](reading-log.md) | The record of the reading, section by section, in the order in which it was made: every step with its verdict and the constants. Its last section compares it with the notes of 19 December. |
| [`../lean/ArithmeticRigidity/PriceB.lean`](../lean/ArithmeticRigidity/PriceB.lean) | The statement `PriceB c` that a formal proof of Assertion B should target, and three deductions from it, compiled (no `sorry`): `PriceB (9/10)` gives (P2) of the paper; (P1) with `PriceB (9/10)` gives Goel's Proposition 3.9 at the constant 1; and `PriceB (9/10)` alone gives that proposition at every constant, because Assertion A at every constant is a theorem of the project since 31 December ([`../assertion-a/`](../assertion-a)). The statement itself is not proved in Lean. |
| [`../lean/ArithmeticRigidity/AssertionB/`](../lean/ArithmeticRigidity/AssertionB) | The parts of the proof that are proved in Lean (no `sorry`, standard axioms only), in 74 files. The table [below](#what-is-proved-in-lean) lists them. |
| [`../lean/AssertionBAudit.lean`](../lean/AssertionBAudit.lean), [`.log`](../lean/AssertionBAudit.log) | The check that these theorems use no `sorry` and no axiom beyond the 3 standard ones, and its output. |
| [`guth-katz-bridge/`](guth-katz-bridge) | The check of 30 December that PriceEntropy24, Astra's Lean proof of Price's Assertion A, proves the theorem of Guth and Katz on rich motions in the form `RichMotionTail` of our project: the bridge file, its output, the logs of two kernels, and a note on what this shows and what it does not. Since 31 December the bridge is part of the project (`GuthKatzBound.lean`). |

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
- Parts of the proof are proved in Lean (next section). The constant `C` enters the count that decides the
  proportion in one term only, and that term tends to 0.

## What is proved in Lean

The numbers in the first column are those of Section 9 of the report, which describes each passage; the names of
the theorems are also in [`../lean/README.md`](../lean/README.md).

| no. | part of the manuscript | what is proved | files |
|---|---|---|---|
| 1 | 22.6 | The count that turns retained pairs into points, with every constant explicit (Lemma 1 of the report) | [`PairsToPoints.lean`](../lean/ArithmeticRigidity/AssertionB/PairsToPoints.lean) |
| 2 | 25.6 | The cut, at any level, and the count of colours (the arithmetic of Proposition 2 of the report) | [`Cut.lean`](../lean/ArithmeticRigidity/AssertionB/Cut.lean) |
| 3 | 25.6, end | The last paragraph: from a box counted with `n` to a box counted with the size of the subset | [`Box.lean`](../lean/ArithmeticRigidity/AssertionB/Box.lean) |
| 4 | 22.2, 25.2 | Estimate (22.4) with `C = 4` and `c = 1/14`, and the step of Section 25.2 that uses it | [`Overlap.lean`](../lean/ArithmeticRigidity/AssertionB/Overlap.lean) |
| 5 | 22.2 | At most `exp(7 d² (q + 1))` elements of a field of degree `d` have height at most `q`, and the omissions of the section, with the theorem of Guth and Katz | [`HeightCount.lean`](../lean/ArithmeticRigidity/AssertionB/HeightCount.lean), [`SmallMatches.lean`](../lean/ArithmeticRigidity/AssertionB/SmallMatches.lean), [`RichMotions.lean`](../lean/ArithmeticRigidity/AssertionB/RichMotions.lean) |
| 6 | 22.3 | The sum of the copies of the progression rotated by a basis has at most `n exp(40 d³ R⁴)` elements | [`RotatedSums.lean`](../lean/ArithmeticRigidity/AssertionB/RotatedSums.lean) |
| 7 | 22.3 | The basis of the field of rotations, its integral multiples and the level `H` | [`ModuleOverE.lean`](../lean/ArithmeticRigidity/AssertionB/ModuleOverE.lean) |
| 8 | 22.4 | The lifted motion equation (22.7) | [`Lifting.lean`](../lean/ArithmeticRigidity/AssertionB/Lifting.lean) |
| 9 | 22.3 | The discriminant of the basis, and at most `n e^{R⁷}` evaluations | [`IntegralBasis.lean`](../lean/ArithmeticRigidity/AssertionB/IntegralBasis.lean), [`Evaluations.lean`](../lean/ArithmeticRigidity/AssertionB/Evaluations.lean) |
| 10 | 22.3 | Rounding to integers of the field, and estimate (22.5): at most `n e^{R⁷}` lattice points in the convex body | [`Rounding.lean`](../lean/ArithmeticRigidity/AssertionB/Rounding.lean), [`LatticeCount.lean`](../lean/ArithmeticRigidity/AssertionB/LatticeCount.lean) |
| 11 | 22.3 | The long indices, with one integer `D ≤ e^{R¹⁰}` for both consequences | [`Cramer.lean`](../lean/ArithmeticRigidity/AssertionB/Cramer.lean), [`LongIndices.lean`](../lean/ArithmeticRigidity/AssertionB/LongIndices.lean) |
| 12 | 22.5 | First count: estimate (22.9), and for a class `z ≠ 0` one integer whose ideal every denominator divides | [`ProjectionFibers.lean`](../lean/ArithmeticRigidity/AssertionB/ProjectionFibers.lean), [`ClearedProjection.lean`](../lean/ArithmeticRigidity/AssertionB/ClearedProjection.lean) |
| 13 | 22.2, 22.5 | The count at a fixed denominator ideal, the sum over the denominators with (22.10), and the first count for one pair of offsets | [`FixedIdeal.lean`](../lean/ArithmeticRigidity/AssertionB/FixedIdeal.lean), [`DenominatorSum.lean`](../lean/ArithmeticRigidity/AssertionB/DenominatorSum.lean), [`NonzeroProjection.lean`](../lean/ArithmeticRigidity/AssertionB/NonzeroProjection.lean) |
| 14 | 22.5 | Second count: estimate (22.11) for one rotation | [`ValuationBasis.lean`](../lean/ArithmeticRigidity/AssertionB/ValuationBasis.lean), [`BoxCongruences.lean`](../lean/ArithmeticRigidity/AssertionB/BoxCongruences.lean), [`ZeroProjection.lean`](../lean/ArithmeticRigidity/AssertionB/ZeroProjection.lean) |
| 15 | 22.5 | The second count for one pair of offsets | [`ZeroProjectionSum.lean`](../lean/ArithmeticRigidity/AssertionB/ZeroProjectionSum.lean) |
| 16 | 22.5 | The sum over the pairs of offsets: at most `n exp(−R^0.18)` exceptional pairs | [`ExceptionalPairs.lean`](../lean/ArithmeticRigidity/AssertionB/ExceptionalPairs.lean) |
| 17 | 22.6 | The cost of the comparisons in the exceptional cases, at most `3 R^{C₀} e^{−R^0.18} ω n³` | [`ComparisonCost.lean`](../lean/ArithmeticRigidity/AssertionB/ComparisonCost.lean) |
| 18 | 22.6 | The relation (22.12) has at least `(θ − o(1)) n² / C₁` pairs, and `dim_E W₀ = 1` | [`LabelRelation.lean`](../lean/ArithmeticRigidity/AssertionB/LabelRelation.lean) |
| 19 | 22.7 | The fractional ideal, the radii and the volume estimate, by Minkowski's theorem for many lattice points | [`LatticePoints.lean`](../lean/ArithmeticRigidity/AssertionB/LatticePoints.lean), [`IdealRadii.lean`](../lean/ArithmeticRigidity/AssertionB/IdealRadii.lean) |
| 20 | 22.7 | The points of the box | [`BoxPoints.lean`](../lean/ArithmeticRigidity/AssertionB/BoxPoints.lean) |
| 21 | 22.1 to 22.7 | **Proposition 22.1**, first conclusion, from the hypotheses of Section 22.1 alone: for `R ≥ R₀`, a degree at most `A₁ (log R)²` and `b C₁ ≤ θ − ε`, a similarity puts at least `b n` of the points into a box of parameter `R²⁰` in a conjugation-stable subfield, with `n` in the bound for the radii | [`RotationField.lean`](../lean/ArithmeticRigidity/AssertionB/RotationField.lean), [`BoxTransport.lean`](../lean/ArithmeticRigidity/AssertionB/BoxTransport.lean), [`BoxFromRotations.lean`](../lean/ArithmeticRigidity/AssertionB/BoxFromRotations.lean), [`GuthKatzBound.lean`](../lean/ArithmeticRigidity/AssertionB/GuthKatzBound.lean) |
| 22 | 5.1 | Estimate (5.3) from the theorem of Sanders, and Proposition 22.1 with the bound `\|P − P\| ≤ exp(R^0.001) \|P\|` in place of the progression | [`DoublingProgression.lean`](../lean/ArithmeticRigidity/AssertionB/DoublingProgression.lean), [`GuthKatzBound.lean`](../lean/ArithmeticRigidity/AssertionB/GuthKatzBound.lean) |
| 23 | 2, 21.5 | Estimate (2.10), from Astra's Lean proof of Assertion A, and the ratios of the wide generators generate the field | [`WideGenerators.lean`](../lean/ArithmeticRigidity/AssertionB/WideGenerators.lean) |
| 24 | 21.4 | **Proposition 21.1** with Section 21.5, from the theorem of Sanders and 2 statements that are not proved: Proposition 18.1 and the height assertion of Section 21.2 | [`HeightCompression.lean`](../lean/ArithmeticRigidity/AssertionB/HeightCompression.lean) |
| 25 | 20.3 | At most `C (1 + D + log 2BH)^11 √B` integers `\|t\| ≤ B` at which an irreducible polynomial `F(t, Y)` has an integral root; the manuscript has the exponent 24 | [`IntegralRoots.lean`](../lean/ArithmeticRigidity/AssertionB/IntegralRoots.lean) |
| 26 | 21.1 | Estimate (21.2): the values of an affine form have at most `exp(4 L^τ)` contents outside a small part of the box (the manuscript has `exp(L^{2τ})`), and at most `exp(9 L^τ)` scalars relate two such forms | [`AffineContent.lean`](../lean/ArithmeticRigidity/AssertionB/AffineContent.lean), [`AffineScalars.lean`](../lean/ArithmeticRigidity/AssertionB/AffineScalars.lean) |
| 27 | 19.2 to 19.4 | The coefficient field `k` with (19.3), the quotients `E`, `F` and the bilinear map `M` of Section 19.3, the finiteness of the fibres of Section 19.4, and **Lemma 19.1** (no zero divisors, for every embedding of `k`) from the elimination estimate (19.2), which is a statement and not proved | [`CoefficientField.lean`](../lean/ArithmeticRigidity/AssertionB/CoefficientField.lean), [`ShortModel.lean`](../lean/ArithmeticRigidity/AssertionB/ShortModel.lean), [`FiniteFibers.lean`](../lean/ArithmeticRigidity/AssertionB/FiniteFibers.lean), [`ZeroDivisors.lean`](../lean/ArithmeticRigidity/AssertionB/ZeroDivisors.lean) |
| 28 | 20 | **Lemma 20.1**, the factors of a moving product: outside at most `exp(C (N + 1)²) (1 + log W + log 2B)^11 √B` integers `\|t\| ≤ B`, every factorization `M(w, w′) = Q(t)` has a factor proportional to an element of one finite set `𝒞` of factors of `M(e, e)`, which does not depend on `a`, `b`, or satisfies (20.3); with the rational specializations of Section 20.1 and the polynomial factors of Section 20.2, from the elimination estimate (19.1), which is a statement and not proved | [`FactorBounds.lean`](../lean/ArithmeticRigidity/AssertionB/FactorBounds.lean), [`Elimination.lean`](../lean/ArithmeticRigidity/AssertionB/Elimination.lean), [`MovingProduct.lean`](../lean/ArithmeticRigidity/AssertionB/MovingProduct.lean), [`PolynomialFactors.lean`](../lean/ArithmeticRigidity/AssertionB/PolynomialFactors.lean), [`MovingFactors.lean`](../lean/ArithmeticRigidity/AssertionB/MovingFactors.lean) |
| 29 | 21.2, 21.3 | **The height assertion of Section 21.2** (`HeightsFromCover`), from the elimination estimates (19.1) and (19.2), which are statements and not proved: for one ordered pair of offsets, the comparisons of bad segments of equal length go through few multipliers (line exclusions, Lemma 20.1 with `B = 2M₁`, the counts of Section 21.1); the bad segments number `o(n²)` (the theorem of Guth and Katz with reversing motions, and Cauchy–Schwarz); a base point and one clearing integer give the heights. Also Proposition 21.1 with Section 21.5 from the theorem of Sanders, Proposition 18.1 and the two estimates | [`LengthComparisons.lean`](../lean/ArithmeticRigidity/AssertionB/LengthComparisons.lean), [`ComparisonModel.lean`](../lean/ArithmeticRigidity/AssertionB/ComparisonModel.lean), [`PairComparisons.lean`](../lean/ArithmeticRigidity/AssertionB/PairComparisons.lean), [`BadSegments.lean`](../lean/ArithmeticRigidity/AssertionB/BadSegments.lean), [`LevelBounds.lean`](../lean/ArithmeticRigidity/AssertionB/LevelBounds.lean), [`HeightsOfPairs.lean`](../lean/ArithmeticRigidity/AssertionB/HeightsOfPairs.lean), [`HeightConditions.lean`](../lean/ArithmeticRigidity/AssertionB/HeightConditions.lean), [`HeightAssertion.lean`](../lean/ArithmeticRigidity/AssertionB/HeightAssertion.lean) |
| 30 | 18.2 | **Proposition 18.1** (`SmallDifferenceSets`) from the statement `OrderPatterns`, what Sections 16 and 17 and Section 18.1 give the end of Section 18.2, which is not proved: at each length the orders at all finite places of the retained displacements take at most `exp(2L^γ)` values, and at each embedding their log sizes lie in a list of `L^A` unit intervals. The orders determine the principal ideal, so displacements with the same orders and log sizes differ by units of modulus at most `e`; the set `M` of displacements has at most `(Cn/√L) exp(3L^γ)` elements; the points that miss at most a quarter of `U` form `V` with `\|V − V\| ≤ 2\|M\|²/\|U\|`. Also Proposition 21.1 with Section 21.5 from the theorem of Sanders, `OrderPatterns` and the two elimination estimates | [`DisplacementCount.lean`](../lean/ArithmeticRigidity/AssertionB/DisplacementCount.lean) |
| 31 | 18.2 | **The order patterns** (`OrderPatterns`, so Proposition 18.1) from 3 statements, which are not proved: Proposition 16.1 (`LargeCharacteristics`, places above the primes `p > L^A`), Proposition 17.1 with Section 17.5 (`SmallCharacteristics`, one place per prime with `L^(γ/10) ≤ p ≤ L^A`, at `S = L`, `H = L^0.005`, `ϵ = γ/10`) and the lists of levels of Section 18.1 (`ListsOfLevels`). The places where some difference has nonzero order are finitely many; the places above the primes `p ≤ X` number at most `d(X+1)` and fall into `d` classes with one place per prime, so Section 17 is applied `d` times; functions that differ from a fixed one at `m` places and take values in lists of `N` take at most `(\|F\|N+1)^m` values, which gives at most `exp(L^γ)` patterns over `p ≤ L^A`. Also Proposition 18.1, and Proposition 21.1 with Section 21.5, from the 3 statements | [`PatternCount.lean`](../lean/ArithmeticRigidity/AssertionB/PatternCount.lean) |
| 32 | 18.1 | **The lists of levels of Section 18.1** (`ListsOfLevels`), from estimate (2.6) of Section 2.3 for marked parts (`MarkedParts`), which no. 33 proves. At every place above `p ≤ L^A` the orders, and at every embedding the single-linkage level (the least `k` such that a chain of points with steps `\|σ(z) − σ(z′)\| ≤ e^k` joins the two points, within `log n + 1` of `log\|σ(x − y)\|`), are integer ultrametrics whose levels shift in a comparison by the multiplier up to `2 log n + 3` integers. The list at each coordinate is the levels where a ball of more than `nL^−(A+1)` points splits, with the threshold levels shared by at least `nL^−(6A+24)` points; the pairs off the lists are counted by Cauchy–Schwarz on lengths and (2.6) with 2 partitions per coordinate. Also the order patterns, Proposition 18.1, and Proposition 21.1 with Section 21.5, from Propositions 16.1 and 17.1 and (2.6) | [`BallTree.lean`](../lean/ArithmeticRigidity/AssertionB/BallTree.lean), [`LevelLists.lean`](../lean/ArithmeticRigidity/AssertionB/LevelLists.lean) |
| 33 | 2.3 | **Estimate (2.6)** for marked parts (`MarkedParts`), with (2.7) for one dyadic range, from the point-line theorem of Section 2.1 (`PointLineBound`: for `S` motions that are not translations and `E` pairs of points, at most `C(\|S\|^1/2 \|E\|^3/4 + \|S\|^2/3 \|E\|^1/3 n^1/3 + \|S\| + \|E\|)` incidences) and the bound (2.1) of Guth and Katz, both proved in ChatGPT's Lean proof of Assertion A ([`../assertion-a/`](../assertion-a)). As in the manuscript: each marked match allows fewer than `2^(s+1)` second matches in the range `2^s ≤ k_g < 2^(s+1)`; the point-line bound on each part, Cauchy–Schwarz and Hölder over the parts; the middle ranges from `2^6m > J⁶` to `n/J²`, (2.1) on the others, the translations by their first moment. The constant is `100 C_I (C + 1)`. So the lists of Section 18.1 are a theorem (`listsOfLevels`), and the order patterns, Proposition 18.1, and Proposition 21.1 with Section 21.5 follow from Propositions 16.1 and 17.1 alone (with, for the last, the theorem of Sanders and the elimination estimates) | [`PointLineBound.lean`](../lean/ArithmeticRigidity/AssertionB/PointLineBound.lean), [`MarkedParts.lean`](../lean/ArithmeticRigidity/AssertionB/MarkedParts.lean) |
| 34 | 17.5 | **Section 17.5, counting agreements** (`SmallCharacteristics`, the form of Section 17 that Section 18.2 uses), from Proposition 17.1 (`SmallResidueClasses`), which is a statement and not proved: outside `O(nL^−β)` points, each point is an outlier at most `b₀` times, and the points integral with the first residue of `x` at a sublist of at most `b` good places number at most `nL^D/q`; here with one coordinate per place, which is weaker. Then `∑ (N(x, y) choose b) ≤ n²L^D (∑ 1/p)^b` (17.6) for the number `N` of good places where two points agree, with the harmonic sum `∑ 1/p ≤ 1 + A log L`; Markov's inequality with `bγ/3 ≥ D + 4` leaves out at most `n²L^−3` pairs; on the others the order of `y − x` differs from that of the normalization at most at `L^{3η} + 2b₀ + L^{γ/3}` places. Also the order patterns, Proposition 18.1, and Proposition 21.1 with Section 21.5 from Propositions 16.1 and 17.1 | [`AgreementCount.lean`](../lean/ArithmeticRigidity/AssertionB/AgreementCount.lean) |
| 35 | 17.4 | **Proposition 17.1** with both coordinates at each place (`ResidueClasses`), from what Sections 17.1 to 17.3 give Section 17.4 (`ClassesStart`), which is a statement and not proved: at most `L^{3η}` places set aside; at each good place, each coordinate normalized to a smallest ball of mass at least `α = L^−η`, so at most `2αn` outliers and at most `αn` points in each first residue class; outside `nL^−β` points at most `b₀` outliers per point; and the sets `V_J` of (17.2). As in the manuscript: heavy classes are removed while (class size)·`q` exceeds `nL^D`, `D = C∗ + 5C₁ + 200`, `C₁ = 6(A + 1)(b₀ + 1)`; if at least `nL^−β` points are removed, the segments from the removed classes to the rest number at least `n²L^−β/2`, while their comparisons, in the 2 cases of the section with the single matches and the ends of the middle range, number `O_b(n³ log L)` (the theorem of Guth and Katz, (15.3) over classes, the mass-ratio estimate of Section 5.2, and (17.5) from the maximality); at `S = L` the rectangle bound is Cauchy–Schwarz on distances, `\|E\|² ≤ D(P)·#comparisons`, and `D(P) ≤ Cn/√L` gives a contradiction. Also Proposition 18.1, and Proposition 21.1 with Section 21.5, from Proposition 16.1 and `ClassesStart` | [`ResidueClasses.lean`](../lean/ArithmeticRigidity/AssertionB/ResidueClasses.lean), [`ComparisonCounts.lean`](../lean/ArithmeticRigidity/AssertionB/ComparisonCounts.lean), [`JointClasses.lean`](../lean/ArithmeticRigidity/AssertionB/JointClasses.lean), [`GreedyRemoval.lean`](../lean/ArithmeticRigidity/AssertionB/GreedyRemoval.lean), [`HeavyClasses.lean`](../lean/ArithmeticRigidity/AssertionB/HeavyClasses.lean) |
| 36 | 13, 17.3 | **The first assertion of Proposition 17.1**, and so `ClassesStart`, from the outputs of Sections 17.1 (`GoodStart`: the good places, the normalizations, and the sets `V_J` of (17.2)) and 17.2 (`ListComparisons`: estimate (17.3) at `K₀ = exp(L^{3/20})`, with `n³L^−99`), which are statements and not proved. Estimate (13.1) in the middle range for points of the field, from (2.7) summed over the dyadic ranges, with `λ^{1/4}L + K₀^{−1/3}` in place of `L(λ^{1/4} + K₀^{−1/8})`, and the ends of the middle range; the sampling of primes with probability `100a/k` (Chebyshev with averaging), the records and the dyadic ranges; the relation (17.4); the 2 cases (groups: (17.3) for an `a`-sublist of the record, at most `L^50` records; remainder: (13.1) with the pairs that share `2a` sampled outliers, at most `C(400a, 2a) L^−50 n²` of them, as one part); with `β = min(η/10, 10^−5)` and `b₀ = 400a` the segments of the larger part `U` contradict the rectangle bound. Also Propositions 17.1 and 18.1 from Proposition 16.1, `GoodStart` and `ListComparisons` | [`MiddleRange.lean`](../lean/ArithmeticRigidity/AssertionB/MiddleRange.lean), [`SampledPrimes.lean`](../lean/ArithmeticRigidity/AssertionB/SampledPrimes.lean), [`OutlierCounts.lean`](../lean/ArithmeticRigidity/AssertionB/OutlierCounts.lean) |

[`Chain.lean`](../lean/ArithmeticRigidity/AssertionB/Chain.lean) joins the results to the rest of the project: the strong
Erdős–Fishburn conjecture for large `k` as conclusion and, as hypotheses, the 4 statements that a machine-checked
proof still has to supply (`erdos_fishburn_strong_large_k_of_BC`): the classical list, Bernays's theorem, the core
of Assertion B, and Assertion C below the constant 1.

The second conclusion of Proposition 22.1 ("all but `O(n R^−0.03)` points") and 2 passages of Section 22.6 are not
formalized; Assertion B does not use them. The proof in Lean of Proposition 22.1 does not assume that `K` is stable
under conjugation, that `ω ≤ 1`, or that the passing pairs are pairs of points.

What is missing of Assertion B:

- the theorem of Sanders behind estimate (5.3) (T. Sanders, *On the Bogolyubov–Ruzsa lemma*, Theorem 1.1);
- Proposition 16.1 (`LargeCharacteristics`) and the outputs of Sections 17.1 (`GoodStart`) and 17.2
  (`ListComparisons`), which are statements: Proposition 18.1, the result of Sections 9 to 18, is proved from them
  (nos. 30 to 36);
- the elimination estimates (19.1) and (19.2) of Section 19.1, which are statements: the height assertion of
  Section 21.2, the result of Sections 19 to 21.3, is proved from them (nos. 25 to 29);
- Sections 23 to 25, which produce the bound (22.2), the retained segments with their colours and the estimate
  (25.6), and apply Proposition 22.1.

## What this is, and what it is not

This is the third reading of these sections. On 19 December 2026 each of Sections 9 to 25 was read twice, in
4 segments, by separate sessions ([`../journal/`](../journal), files `P-audit-sec*.md` and `P2-audit-sec*.md`).
Those notes were opened only after this reading and a first version of the report were complete. All three
readings report no error, and they agree on every constant; the observations on the proportion had been made on
19 December. What this reading adds is one reader for the whole chain, the tools from Part I, all 14 sources,
and a uniform statement with its Lean form.

All three readings are by sessions of Claude. No human has checked the proof of Assertion B. A proof assistant
has checked the 36 passages of the table above and nothing else of the 68 pages. Not read here: Assertion A (the field
that Assertion B starts from), Assertion C, and Goel's Proposition 3.4 (the field for a constant above 1). The
first and the third are covered by Astra's Lean proof of Assertion A ([`../assertion-a/`](../assertion-a)), which
holds for every constant.

## Checking

- `latexmk -pdf assertion-b.tex` rebuilds the report.
- Line numbers in the log refer to the TeX source `89-proof.tex` of the manuscript
  (`https://hexagonmath.org/src/2612.03581v1`), which is not copied here.
- `cd ../lean && lake exe cache get && lake build` checks the Lean files; then
  `lake env lean AssertionBAudit.lean` reproduces `AssertionBAudit.log` (every line must start with `PASS` or
  belong to a printed statement).
