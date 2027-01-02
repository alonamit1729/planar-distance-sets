# Lean formalization (started 19 December 2026)

Lean 4.37.1 with Mathlib v4.37.1. Build: `lake exe cache get && lake build`.

Dependency: D. Goel's Lean development for "Planar Sets with Few Distinct Distances Have
Number-Field Structure, Rich Lines and Sharp Line Covers" (Hexagon 2612.04101), the folder `lean/` of
https://github.com/david44hello/paper_few-distinct-distances-rich-lines at commit
`2c968b4cda0b42ab68978cc5e1605f540eda6145`, licensed Apache-2.0 (Copyright Dave Goel 2026). It is a
lake dependency (`planar_distinct_distances` in `lakefile.toml`), fetched by lake and not copied here.
It uses the same Lean 4.37.1 and Mathlib v4.37.1 as this project, and Tau Ceti v4.37.0. Use the
checked-in `lake-manifest.json` and avoid an unrestricted `lake update`.
For the Theorem 5.6 path alone, run `lake build ArithmeticRigidity.ErdosFishburn`.
The connection to his Theorem 5.6 was written by ChatGPT and checked by Claude. The move of his code to
Lean 4.37.1 started as a patch from here, [`goel-lean-4.37.1/`](goel-lean-4.37.1), which he adopted.

Second dependency, since 31 December 2026: the Lean proof of Price's Assertion A by ChatGPT (GPT-6.3
Astra), the package `priceEntropy24`. It is in this repository, in [`../assertion-a/`](../assertion-a)
(see the README there for what it proves and how it was checked), and `lakefile.toml` requires it by
path, so Lake fetches nothing for it. It uses the same Lean 4.37.1 and the same commit of Mathlib. The
first `lake build` compiles the 823 of its files that this library needs, about 12 minutes on 4 cores;
the whole build is then 22,550 jobs (1 January 2027). 71 of those files give deprecation warnings, which Lake shows again
at every later build; `lake build --log-level=error` hides them. The folder that is required,
`extended-renamed`, is Astra's package with one lemma renamed: Tau Ceti has a lemma of the same name,
`MvPolynomial.totalDegree_pderiv_le`, and Lean cannot load both.

Third dependency, since 2 January 2027: Liam Price's Lean library erdos-89 (Apache-2.0), extended to every
ratio bound and ported to Lean 4.37.1, the package `erdos89`. It is in this repository, in
[`../price-library/every-ratio-4.37.1/`](../price-library/every-ratio-4.37.1), and `lakefile.toml`
requires it by path. Only the library `PriceLibrary` of this project ([`PriceLibrary/`](PriceLibrary))
imports it, so `lake build` alone does not compile it; `lake build PriceLibrary` compiles its 401 files
and the seven modules of `PriceLibrary`, about 15 minutes on 4 cores, with the memory-map limit raised as
above.

A limit to know about on Linux. A process there may hold 65,530 memory maps unless the system is told
otherwise. Lean uses 1 for each compiled file of this library that it loads, and 5 for each file of
Mathlib and of the packages. A file that imports the whole library, as the three audits do, is at 64,689
(31 December 2026; 4,115 of them come from the second dependency), so there is room for about 840 more
files of ours, and none for a further large package or for `import Lean` in full. If Lean stops with
`failed to allocate … the process may have reached its memory mapping limit`, raise the limit as root:
`sysctl -w vm.max_map_count=1048576`. The library `PriceLibrary` (third dependency below) is over the
limit: a file that imports it is at 66,620 (2 January 2027), so on Linux `lake build PriceLibrary` and
`PriceLibraryAudit.lean` need the raised limit.

What is machine-checked (no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` only):

- `AssertionA.lean` (31 December 2026): Price's Assertion A. `AssertionA.as_printed` is (P1) of the
  paper with its definitions unfolded, and `price_P1 : PriceP1` in `Price.lean` is that theorem, so
  (P1) is no longer assumed. `AssertionA.nine_twentieths` is the same conclusion for sets with at most
  `n / (log 2n)^(9/20)` distances, and `AssertionA.every_constant` for sets with at most
  `C n / √(log 2n)` distances, for every real `C`. The proof is not ours: it is ChatGPT (GPT-6.3
  Astra)'s package `priceEntropy24` (second dependency above), and the file only translates two of its
  theorems into our vocabulary. `AssertionAAudit.lean` (beside `GoelAudit.lean`, not part of the
  library) checks the axioms and prints the statements; its output is `AssertionAAudit.log`.
- `PriceLibrary/` (2 January 2027), a library of its own beside `ArithmeticRigidity`: the statements
  of the two `sorry`s `price_P2_P3` and `goel_inputs_a` below, proved from Price's Lean library
  extended to every ratio bound (third dependency above) as `PriceLibrary.price_P2_P3` and
  `PriceLibrary.goelInputA`, and from them Theorems C and D and Corollary E with only the literature
  list `Asm5.Remaining5` (and Bernays' theorem) as hypotheses: `PriceLibrary.theoremC`, `theoremD`,
  `theoremD_full` (all statements of Theorem D), `spectrum`, `corollaryE` (all statements of
  Corollary E) and `erdos_fishburn_strong_large_k`. `PriceLibraryAudit.lean` (not
  part of the library) checks that the two statements are those of the `sorry`s, as Lean expressions,
  and the axioms; its output is `PriceLibraryAudit.log`. Two independent kernels accept the final
  theorems with the 142,884 declarations beneath them (`PriceLibrary/kernels/`). See
  [`PriceLibrary/README.md`](PriceLibrary/README.md).
- `Geometry.lean`: invariance and monotonicity of the number of distances; the circumcentre
  lemma; if more than `2 D(P)` points of `P` are mapped into `ℚ(ω)` by a similarity, then `P` is
  similar to a subset of the triangular lattice.
- `Constants.lean`, `cTri_pos`, `cTri_lt_cSq`, `cSq_lt`: the numerical facts `0 < c_△ < c_□ < 1.066`,
  from `1 ≤ P₃ ≤ 5/3` and `9/8 ≤ P₄ ≤ 21/16` (each Euler product is compared with a telescoping
  product over all integers).
- `Main.lean`, `theoremD_of_inputs`: Goel's structure theorem, the dense-subset bound and the gap
  imply rigidity for every `c < c_□` (Theorem D of the paper, first statement).
- `ErdosFishburn.lean`, `corollaryE_of_inputs`: Theorem D and the exact-`k` construction imply
  Corollary E (every set with at most `k` distances and at least `ϑ` times as many points as any
  set with exactly `k` distances, `ϑ > c_△/c_□`, lies in the triangular lattice, for large `k`).

- `PriceDeduction.lean`, `theoremC_of_inputs`: the Price hypothesis, the dense-subset theorem for
  all fields and the gap imply rigidity for every `c < 0.9 c_□` (Theorem C, first statement):
  descent through the boxes, Hermite's finiteness, uniformity over ideal classes.
- `GoelBridge.lean`, `goelHypothesis_of_inputs`: Goel's Theorem 6.1 (our `GoelHypothesis`) from his
  Propositions 3.9 and 4.5 (`GoelInputA`) and from the part of his Theorems 5.2 and 5.6 that his
  Remark 6.2 uses (`GoelInputB`), by his machine-checked `thm_4_10_of_props`,
  `thm_5_2_field_of_thmA1` and `rem_6_2`; with the dictionary between our definitions and his
  (`fewDistances_iff_distBound`, `mem_intBox_iff_boxPt`, `CField.ofGoel`).
- `PriceB.lean` (30 December 2026): the statement `PriceB c` that a formal proof of Price's Assertion B
  should target (every fixed constant in the bound on distances, every proportion below `c`), as read
  from the proof in [`../assertion-b/`](../assertion-b). `PriceB` is a definition here. Since 2 January 2027,
  `PriceB (9/10)`, copied word for word, is proved in Lean 4.35.0 from Price's own Lean library extended
  to every ratio bound ([`../price-library/every-ratio/`](../price-library/every-ratio)), and since the
  same day also in this project, from that library ported to Lean 4.37.1 (`PriceLibrary.priceB`). The parts of the manuscript's proof of Assertion B that are formalized here
  are in `AssertionB/` (next item). Proved from it:
  `priceP2_of_priceB` (`PriceB (9/10)` gives (P2) of the Price hypothesis for every `δ₀ > 0`) and
  `prop39_of_priceB` ((P1) and `PriceB c`, `c > 1/5`, give Goel's `Prop39 1 δ` for every `δ > 0`), with
  `priceBoxIn_of_admitsBoxWithField` (our boxes are Goel's `PriceBoxIn`). Since 31 December 2026, with
  Assertion A a theorem at every constant: `liesInField_of_fewDistances` (its field for sets with at most
  `C n / √(log 2n)` distances, `C` any real number), `prop39_of_priceB_of_constant` (`PriceB c`, `c > 1/5`,
  alone gives `Prop39 C δ` for every `C` and every `δ > 0`) and `goelInputA_of_priceB` (`PriceB c` and
  `Prop45 C` for every `C ≥ 1` give `GoelInputA`).
- `AssertionB/` (from 30 December 2026): the passages of the proof of Price's Assertion B that are
  formalized, proved with explicit constants and no `sorry`. The first three files hold the passages
  that decide the proportion of points: finite counts and inequalities between real numbers, which take
  the estimates of the manuscript as hypotheses. `Overlap.lean`, `HeightCount.lean`,
  `SmallMatches.lean`, `RichMotions.lean` and `FixedIdeal.lean` prove Section 22.2, the first step
  towards those estimates (with the theorem of Guth and Katz on rich motions as a hypothesis, which
  `GuthKatzBound.lean` proves from the second dependency).
  `RotatedSums.lean`, `ModuleOverE.lean`, `IntegralBasis.lean`, `Evaluations.lean`, `Rounding.lean`,
  `LatticeCount.lean`, `Cramer.lean` and `LongIndices.lean` prove Section 22.3, `Lifting.lean`
  proves Section 22.4, `ProjectionFibers.lean`, `ClearedProjection.lean`, `DenominatorSum.lean`
  and `NonzeroProjection.lean` prove the first of the 2 counts of Section 22.5 for one pair of
  offsets, and `ValuationBasis.lean`, `BoxCongruences.lean`, `ZeroProjection.lean` and
  `ZeroProjectionSum.lean` prove the second count for one pair of offsets.
  `ExceptionalPairs.lean` adds these counts, and the count for one rotation, over the pairs of
  offsets, which ends Section 22.5. `ComparisonCost.lean` proves the first step of Section 22.6,
  the cost of the comparisons in the exceptional cases, and `LabelRelation.lean` the rest of that
  section as far as Assertion B uses it: the relation (22.12) is large, and `dim_E W₀ = 1`.
  `LatticePoints.lean` and `IdealRadii.lean` prove the first 2 paragraphs of Section 22.7: the
  fractional ideal, the radii and the volume estimate. `BoxPoints.lean` proves its last paragraph,
  the points of the box. The theorems for Sections 22.2 to 22.7 each have hypotheses of their own;
  `RotationField.lean`, `BoxTransport.lean` and `BoxFromRotations.lean` derive them in one setting
  from the hypotheses of Section 22.1 and join the theorems, which proves the first conclusion of
  Proposition 22.1 on the theorem of Guth and Katz (`admitsBox_of_guthKatz`), and without that
  hypothesis in `GuthKatzBound.lean` (`admitsBox_of_progression`). `DoublingProgression.lean`
  proves estimate (5.3) of Section 5.1 on a theorem of Sanders, which is a hypothesis; it gives the
  progression among the hypotheses of the proposition from a bound for `|P − P|`.
  `WideGenerators.lean` proves Section 21.5 (with estimate (2.10), from the second dependency), and
  `HeightCompression.lean` Section 21.4: Proposition 21.1, the end product of Sections 9 to 21, from
  the theorem of Sanders and 2 statements that are definitions and not proved, Proposition 18.1
  (`SmallDifferenceSets`) and the height assertion of Section 21.2 (`HeightsFromCover`).
  `IntegralRoots.lean` proves Section 20.3, and `AffineContent.lean` and `AffineScalars.lean` prove
  Section 21.1; these are tools for the second statement. `CoefficientField.lean`, `ShortModel.lean`,
  `FiniteFibers.lean` and `ZeroDivisors.lean` prove Sections 19.2 to 19.4 and Lemma 19.1, the last from
  the elimination estimate (19.2) of Section 19.1, which is a statement (`SmallSolutions`) and not
  proved. `FactorBounds.lean`, `Elimination.lean`, `MovingProduct.lean`, `PolynomialFactors.lean`
  and `MovingFactors.lean` prove Sections 20.1 and 20.2 and Lemma 20.1, from the other elimination
  estimate (19.1), also a statement (`EliminationEstimate`) and not proved. `LengthComparisons.lean`,
  `ComparisonModel.lean`, `PairComparisons.lean`, `BadSegments.lean`, `LevelBounds.lean`,
  `HeightsOfPairs.lean`, `HeightConditions.lean` and `HeightAssertion.lean` prove Sections 21.2 and
  21.3, and with them the height assertion `HeightsFromCover` from the 2 elimination estimates.
  `DisplacementCount.lean` proves the end of Section 18.2, and with it Proposition 18.1
  (`SmallDifferenceSets`), from what Sections 16 and 17 and Section 18.1 give that section, a statement
  (`OrderPatterns`). `PatternCount.lean` proves the rest of Section 18.2, that statement, from 3
  statements: Proposition 16.1 (`LargeCharacteristics`), Proposition 17.1 with Section 17.5
  (`SmallCharacteristics`) and the lists of levels of Section 18.1 (`ListsOfLevels`).
  `BallTree.lean` and `LevelLists.lean` prove Section 18.1, the third, from estimate (2.6) of Section
  2.3 (`MarkedParts`), and `PointLineBound.lean` and `MarkedParts.lean` prove (2.6) from the
  point-line theorem of Section 2.1 and the bound (2.1), both from the second dependency.
  `AgreementCount.lean` proves Section 17.5, and with it the second statement, from Proposition 17.1
  (`SmallResidueClasses`). `ResidueClasses.lean`, `ComparisonCounts.lean`, `JointClasses.lean`,
  `GreedyRemoval.lean` and `HeavyClasses.lean` prove Section 17.4: Proposition 17.1 with both
  coordinates at each place (`ResidueClasses`, which gives `SmallResidueClasses`) from what Sections
  17.1 to 17.3 give it, a statement (`ClassesStart`). `MiddleRange.lean`, `SampledPrimes.lean` and
  `OutlierCounts.lean` prove Section 17.3, and with it `ClassesStart`, from the outputs of Sections
  17.1 and 17.2, statements (`GoodStart`, `ListComparisons`). `CosetClasses.lean` and
  `PrescribedLists.lean` prove Section 17.2, the second of them. `SeparatedPairs.lean` and
  `ListClasses.lean` prove the second half of Section 17.1, and with it the first of them, from the joint
  test (12.1) of Proposition 12.1 and the good places of Section 17.1, statements (`JointTest`,
  `GoodPlaces`), and `BallRectangles.lean` and `GoodPlaces.lean` prove the first half, the good places,
  from the joint test. `OrientedMotions.lean`, `PrimeReciprocals.lean`, `LargeClasses.lean`,
  `SegmentExclusions.lean`, `SelectedMotions.lean`, `ReferenceSegments.lean`, `GroupSegments.lean`,
  `OrderNumerics.lean`, `GroupBounds.lean` and `OrderAllocations.lean` prove Section 16, Proposition 16.1,
  from Propositions 10.1, 13.1 and 15.1 in the form that Section 16 uses them, a statement
  (`LargeResidueClasses`). `TestClasses.lean`, `RemovalOrder.lean`, `GroupCosts.lean`,
  `FirstRuleCosts.lean`, `TestRuns.lean`, `TestNumerics.lean`, `TestPhases.lean`, `StopRule.lean` and
  `ResidueTests.lean` prove Sections 15.3 and 15.4, and with them that statement, from Propositions 10.1
  and 13.1 in the form that Section 15 uses them and the incidence bound (15.4) of Section 15.1,
  statements (`NormalizedSet`, `TestIncidences`). `MassRanges.lean`, `RepeatedMatches.lean`,
  `PointLineStep.lean`, `IncidenceBound.lean` and `MapCounts.lean` prove Sections 15.1 and 15.2, and with
  them the second of these, from the counts of assigned maps of Section 15.2, a statement (`MapCounts`).
  `ResidueFields.lean`, `GridIncidences.lean` and `TestOneCount.lean` prove the count of test 1 in it from
  Theorem 4 of Stevens and de Zeeuw, stated as a hypothesis (`StevensDeZeeuw`), and
  `IsoscelesTriangles.lean` and `TestThreeCount.lean` the count of test 3 from the last assertion of
  Theorem 4 of Murphy, Petridis, Pham, Rudnev and Stevens, stated as a hypothesis (`MurphyEtAl`), and
  `AffineCorrelations.lean`, `LabelArrays.lean` and `TestTwoCount.lean` the count of test 2 from Lemma 14.1
  of the manuscript, a statement (`AffineCorrelations`). `TaoBSG.lean`, `CorrelationGrowth.lean`,
  `AffineMaps.lean`, `LineAverages.lean`, `LineRemoval.lean` and `RemovalBounds.lean` prove Sections 14.1
  and 14.2 of the proof of that lemma, from Tao's noncommutative Balog–Szemerédi–Gowers theorem, stated as a
  hypothesis (`TaoBSG`), `Translations.lean`, `FieldGrowth.lean` and `PureTranslations.lean` prove
  Section 14.3, with no hypothesis, and `FreeAction.lean`, `CosetCount.lean`, `ZeroLineSums.lean`,
  `CountFromGroup.lean`, `AffineCorrCount.lean` and `AffineCorrProof.lean` prove Section 14.4 and put the
  lemma together: Lemma 14.1 is a theorem from `TaoBSG` (`affineCorrelations_of_taoBSG`). `PreservedLines.lean`
  and `Collision.lean` prove Sections 12.2 and 12.3, the last 2 parts of the proof of the joint test (12.1), as
  abstract statements (the choice of the unit, the atom bound (12.4) and the collision argument), and
  `PopularSums.lean` and `ProjectedSums.lean` its additive combinatorics (Sections 11.4 and 11.5, (12.2)), and
  `PartIncidences.lean`, `CellPartition.lean` and `ChildEstimate.lean` the estimates (2.9) and (11.3) that it uses,
  `DepthClasses.lean` the parents, children and parts of Sections 11.1 and 11.3, with (11.3) for points of a field,
  `LopsidedMatches.lean` and `ComparingMasses.lean` the comparison of masses (11.2) of Section 11.2, and
  `DepthChoice.lean` and `DepthLabels.lean` the choice of depths (11.4) and the joint depth of Section 11.3,
  and `LabelSums.lean`, `RestrictedMatches.lean` and `UnpopularSums.lean` the restrictions of Section 11.4 with
  the count of the comparisons at unpopular sums for a pair of rectangles, and `PopularLabels.lean` and
  `LabelExtraction.lean` Proposition 11.1, the extraction of additive label sets (11.1), at `S = L`, and
  `ReferenceMotion.lean` and `ReferencePair.lean` the second part of Section 11.5 (the family `M`, (11.7) and
  the comparability at first residues), at `S = L`, and `CosetProgressions.lean`, `LongDirections.lean` and
  `DigitMaps.lean` the first part of Section 12 itself (estimate (5.3) in every abelian group, the long
  directions, (12.2) and the spaces `V_i` of Sections 12.1 and 12.2), and `LightParents.lean`,
  `AtomCounts.lean`, `SandersDirections.lean`, `RectangleData.lean`, `AtomBound.lean`, `FirstResidues.lean`,
  `PairClasses.lean` and `JointTestProof.lean` the rest of Section 12 and with it the joint test (12.1),
  Proposition 12.1 in the form that Section 17.1 uses, from the theorem of Sanders alone
  (`jointTest_of_sanders`). So what is missing
  of Assertion B is the theorems of Sanders, of Stevens and de Zeeuw, of Murphy, Petridis, Pham, Rudnev and
  Stevens and of Tao, `NormalizedSet` (Sections 9, 10 and 13, with the test in large characteristic of
  Proposition 12.1 that Section 13.1 uses), the 2 elimination estimates, and Sections 23 to 25. Report:
  [`../assertion-b/`](../assertion-b), Section 9.
  - `PairsToPoints.lean`: the count of Section 22.6 (Lemma 1 of the report). `card_pass_inter_rel_le`
    (the passing pairs inside the relation, product by product), `sq_card_le_card_image_mul` and
    `outside_le` (Cauchy-Schwarz for colours; the only place where the constant of the bound on
    distances enters), `exists_card_rel_le` (a point with many partners), `pairs_to_points_explicit`
    (the whole count with the parameters of the manuscript, for all `R` above an explicit bound; the
    errors are `√(c₂ C R^(-0.15)) + e^{-R} + 2 e^{-R^0.01}`), `tendsto_error`.
  - `Cut.lean`: Section 25.6. `card_kept_ge` (Markov's inequality at the level `A η W`),
    `card_colours_le_rpow` (at most `D R^0.04` colours when `A η log 2 ≤ 0.04 a`),
    `two_rpow_le_rpow_iff`, `colour_condition_5770`, `colour_condition_5771`,
    `colour_condition_retuned`, and `pairs_to_points_after_cut` (the proportion is
    `(1 - 1/A - errors) / C₁`).
  - `Box.lean`: the last paragraph of the proof. `PriceBCore c` is what Sections 9 to 25 produce (a box
    counted with `n`, of parameter `L^{δ/5}`); `priceB_of_core` gives `PriceB c` from it for `c > 1/2`.
  - `Overlap.lean`: estimate (22.4) of Section 22.2, for a number field `K` of degree `d`, a finite
    `V ⊆ K` with `|V - V| ≤ e^b |V|` and a progression of length `N` in `2(V - V)`:
    `overlap_le_of_height` gives
    `|V ∩ (uV + t)| ≤ |V| exp(2b + (15/7) log 2 - min(log N, h(u)) / (14 d))` for every `u`, `t` in `K`
    (so `C = 4`, `c = 1/14` in the manuscript's form, `overlap_le_of_height'`). Its two halves:
    `overlap_pow_le` (additive: Ruzsa's triangle inequality, Plünnecke-Ruzsa and Ruzsa's covering lemma,
    all from Mathlib, give `T |V ∩ (uV + t)|^7 ≤ 4^7 K₀^14 |V|^7` when `u` satisfies no integer
    relation with coefficients below `T`, `SmallFree u T`), and `exists_smallFree_of_height`
    (arithmetic: such a `T ≥ e^{h(u)/(2d)} / 2` exists, by `smallFree_of_le_norm` for a large conjugate
    and `smallFree_of_pow_le_absNorm`, `absNorm_denIdeal_le` for a large denominator). `rotHeight` is
    the height `h` of Section 22.1, with the denominator ideal defined as `{x ∈ 𝓞 K | x u ∈ 𝓞 K}`
    (`denIdeal`; its equality with the product of the primes of negative order is not proved here).
    For Section 25.2: `card_ratioPairs_le_of_kappa` (with `U = P - P`, `|U| ≤ e^κ |P|`, the pairs of
    segments of `P` with displacement ratio `u` number at most
    `|P|³ exp(11κ - min(log N, h(u)) / (14 d))`) and `sum_card_ratioPairs_le_explicit` (a list of at
    most `exp(R^1.1)` ratios of height at least `R²` gives at most `|P|³ exp(-R^1.8)` such pairs, for
    `R ≥ 182^10`, `κ ≤ R^0.005`, `d ≤ R^0.1`, `N ≥ exp(R²)`).
  - `HeightCount.lean`: the count of Section 22.2. `ncard_height_le`: at most `exp(7 d² (q + 1))`
    elements `u` of `K` have `rotHeight K u ≤ q` (the manuscript: `exp(O(d²(q+1)))` rotations).
    `height_subset`: such a `u` is `v / m` with `1 ≤ m ≤ e^q` an integer and `v` an algebraic integer
    with conjugates at most `e^{2q}`; `ncard_boundedIntegers_le` counts those `v` by their minimal
    polynomials. `height_finite` is the finiteness.
  - `SmallMatches.lean`: the omissions of Section 22.2. `matchSet P u t` is the set of points of `P`
    that `z ↦ u z + t` maps into `P` (its size is the manuscript's `k_g`). `card_smallComparisons_le`:
    for one ratio `u`, the comparisons whose first segment passes and whose motion has `k_g < k₀`
    number at most `B (k₀/n)^{2s-1} ω n³`, from the third line of (22.2) and `sum_card_matchSet_le`
    (`∑_t k_g ≤ n²`). `omission_small_matches`: summed over ratios of height at most `R²`, with
    `k₀ = n e^{-R⁴}`, `d ≤ R^0.1`, `R ≥ max(20, C₀)`, at most `ω n³ e^{-R³}`.
    `sum_card_largeComparisons_le`: the motions with `k_g ≥ l` contribute at most `C₁ ω M`, where `M`
    bounds the sum of the `k_g²`; that bound is a hypothesis (the manuscript's (2.1), from Guth and
    Katz). `small_height_cost`: all comparisons with ratio of height at most `R^0.2` number at most
    `(1 + C₁ c (R^0.21 + 1)) ω n³`.
  - `RichMotions.lean`: the hypothesis of `small_height_cost` from the theorem of Guth and Katz in its
    usual form. `RichMotionTail Q C`, for a finite set `Q` of complex numbers: for every real `r ≥ 2`,
    at most `C |Q|³ / r²` motions `z ↦ u z + t` with `|u| = 1` map at least `r` points of `Q` into
    `Q`. `sum_sq_le_of_tail`: a family of numbers in `[l, n]` of which at most `M / r²` are at least
    `r`, for every `r ≥ l`, has sum of squares at most `M (4 + 6 log(n/l))` (summation over the
    intervals `[2^j l, 2^(j+1) l)`, `sum_sq_le_of_tail_dyadic`). `sum_sq_matchSet_le_of_tail`: for `P`
    in a field with an embedding `ι` into the complex numbers, `RichMotionTail (ι P) C` gives
    `∑ k_g² ≤ C |P|³ (4 + 6 log(|P|/l))` over motions with `|ι u| = 1` and `k_g ≥ l ≥ 2`.
    `small_height_cost_of_tail`: at most `(1 + 6 C₁ C (R^0.21 + 1)) ω n³` comparisons with ratio of
    height at most `R^0.2`, when the ratios are rotations under `ι` and `|P| ≥ 2 e^{R^0.21}`. The
    theorem of Guth and Katz is a hypothesis in this file; `GuthKatzBound.lean` proves it.
  - `RotatedSums.lean`: the second paragraph of Section 22.3, for any field. Let `|P - P| ≤ K₀ |P|`.
    `card_sub_image_mul_card_inter_le` (`|P - uP| · |P ∩ (uP + t)| ≤ |P - P|²`) and
    `card_sub_image_mul_le` (`|P - uvP| · |P| ≤ |P - uP| · |P - vP|`) are Ruzsa's triangle inequality;
    `card_sub_image_prod_le` (`|P - u₁⋯u_k P| ≤ K₀ Δ^k |P|` when `|P - u_i P| ≤ Δ |P|`);
    `card_biUnion_sub_le` (the union `S` of the sets `vP`, `v ∈ vs`, has `|S - S| ≤ |vs|² Γ² |P|`
    when `|P - vP| ≤ Γ |P|`); `card_sum_image_le` (for `B ⊆ 2(P - P)`,
    `|∑_{v ∈ vs} vB| ≤ (|vs|² Γ²)^(4|vs|) |vs| |P|`, by Plünnecke-Ruzsa);
    `card_sum_image_le_of_overlap` (the same when every `v` is a product of at most `D` multipliers
    that each map at least `|P| e^{-ρ}` points of `P` into `P` by some motion, with
    `Γ = K₀ (K₀² e^ρ)^D`); `card_sum_image_le_explicit` (the parameters of the manuscript:
    `K₀ = e^κ`, `κ ≤ R⁴`, `ρ = R⁴`, `D = d²`, at most `d` multipliers: at most `|P| exp(40 d³ R⁴)`,
    where the manuscript has `n e^{O((d+2)⁴ R⁴)}`).
  - `ModuleOverE.lean`: the algebra of Section 22.3. `exists_eq_succ_of_monotone` (a growing chain
    `W 0 ≤ W 1 ≤ ⋯` of subspaces of a space `T` of finite dimension has `W j = W (j + 1)` for some
    `j ≤ dim T − dim W 0`); `monomials S D` (the products of at most `D` elements of `S`);
    `span_monomials_eq_adjoin` (if the algebra `F[S]` has dimension `m` over the field `F`, the
    monomials of degree at most `m − 1` span it; the manuscript chooses at most `d` generators and
    allows degree `d²`); `exists_monomial_basis`, `exists_monomial_basis_adjoin` (a basis of such
    monomials that contains 1, for `F[S]` and for the field `F(S)`); `exists_basis_card_sum_image_le`
    (the first two paragraphs of Section 22.3 together: for a set `S` of nonzero elements of a number
    field, each with a motion that maps `n e^{-R⁴}` points of `P` into `P`, with `[ℚ(S) : ℚ] ≤ d`, the
    field `ℚ(S)` has a rational basis `v_j` of products of at most `d − 1` elements of `S`, including
    1, with `|∑_j v_j B| ≤ n exp(40 d³ R⁴)`); `ClearedBy u Q` (an integer `1 ≤ D ≤ Q` makes `D u`
    integral, and the conjugates of `u` are at most `Q`), which holds with `Q = e^q` for an element of
    height at most `q`, the height taken in `E` or in a number field containing `E`
    (`clearedBy_of_rotHeight`, `clearedBy_of_rotHeight_algebraMap`);
    `exists_integral_multiple_of_mem_monomials` (the integral elements `γ_j`: a product `v` of at most
    `D` rotations cleared at `e^{R²}` has a multiple `m v`, `1 ≤ m ≤ e^{DR²}`, that is integral with
    conjugates at most `e^{2DR²}`); `IntBounded x b` (entries in `𝒪_E`, conjugates of `x_i` at most
    `b_i`); `shortRelations α M H` and `relSpan α M H` (the integral relations `αx = 0` of size `H`
    for a linear map `α : E^r → K`, and their span `N_H`); `exists_stable_level` (for `2r ≤ R²` there
    is `e^{R⁵} ≤ H ≤ e^{2R⁵}` with `N_H = N_{H e^{2R³}}`). The rest of Section 22.3 is in the files
    `IntegralBasis.lean` to `LongIndices.lean` below.
  - `Lifting.lean`: Section 22.4, the lifted motion equation. `card_filter_mul_mem_le_of_progression`
    (one rotation: if `|U| ≤ e^κ n`, `κ ≥ 1`, the progression `B` of (22.1) lies in `2U`,
    `log X ≥ r F₀` for some `X ≤ ∏ (2M_i + 1)`, and `h(u) ≥ F₀`, then at most
    `n exp(11κ − F₀ / (14d))` elements `v ∈ U` have `uv ∈ U`); `liftC`, `liftC'` (the vectors `c`,
    `c′`); `offsets_eq_of_witnesses` (`s = αc`, `t = αc′`, for any linear map over a field);
    `exists_cofactor` (a nonzero integer `δ` of `E` with conjugates at most `B` divides a positive
    integer `n₀ ≤ B^d`, and the conjugates of `n₀ / δ` are at most `B^{d−1}`); `exists_clearing`
    (the common integer: `m₀ ≤ Q (2Q³)^d`, and `m₀c`, `m₀c′` have entries in `𝒪_E` with conjugates at
    most `16 Q² (2Q³)^d M_i`, when `u₁ ≠ u₂` are cleared at `Q`); `exists_clearing_explicit` (for
    `4d + 3 ≤ R` and `Q = e^{R²}`: `m₀ ≤ e^{R³}` and entries at most `e^{R³} M_i`, as in the
    manuscript); `lift_mem_relSpan` and `lifted_motion_equation` (equation (22.7): for every further
    solution of (22.6) with the same offsets, `c′ + y − u(c + x) ∈ N_H` for every `H ≥ e^{R⁵}`);
    `lifted_motion_equation_quotient` (the same as `[c′ + y] = u[c + x]` in `E^r / N_H`);
    `lifted_motion_equation_of_height` (the case of the manuscript: integer vectors with
    `|x_i|, |y_i| ≤ 4M_i` and rotations of height at most `R²` in a number field containing `E`).
  - `IntegralBasis.lean`: Section 22.3, "by the basis determinant", for a basis `γ` of a number field
    `E` of degree `d` that consists of algebraic integers with conjugates at most `G`.
    `exists_discr_int` (the discriminant `Δ` of the basis is a nonzero integer with
    `|Δ| ≤ d! (d G²)^d`); `exists_int_coords` (for every algebraic integer `z` of `E` with conjugates
    at most `X`, `Δ z = ∑ a_j γ_j` with integers `|a_j| ≤ d² · d! (d G²)^d · G · X`, by Cramer's rule
    for the matrix of traces); `discr_eq_index_sq_mul` (`Δ = I² · disc E` for the index `I` of the
    integer span of the basis in `𝒪_E`), `abs_numberField_discr_le` (`|disc E| ≤ |Δ|`) and
    `index_span_sq_le` (`I² ≤ d! (d G²)^d`).
  - `Evaluations.lean`: Section 22.3, the count of evaluations. `intBox`, `prog` (the progression
    `B` of (22.1)), `exists_centred_div` and `prog_mul_subset` (the box of widths `T M_i` is covered
    by at most `(2T + 1)^r` translates of the box of widths `M_i`); `exists_finset_evaluations` (for
    `γ_j = m_j v_j` and `T ≥ m_j · d² · d! (d G²)^d · G · X`, all `αx = ∑ x_i β_i` with `x ∈ 𝒪_E^r`
    and conjugates of `x_i` at most `X M_i` lie in one set of at most `(2T + 1)^{rd} · |∑_j v_j B|`
    elements); `exists_integral_basis` (the basis `γ_j` of `ℚ(S)` with its integers `m_j`, used here
    and in `Rounding.lean`); `card_evaluations_le` (the statement of the manuscript: for `E = ℚ(S)`
    of degree at most `d`, `S` a set of significant rotations, `2rd ≤ R` and `8d ≤ R`, at most
    `n e^{R⁷}` evaluations with conjugates at most `e^{R⁶} M_i`).
  - `Rounding.lean`: Section 22.3, "by rounding in this basis". `E_∞ = E ⊗ ℝ` is Mathlib's mixed space
    of `E`, with `normAtPlace w` for the absolute value at the place `w`.
    `span_mixedEmbedding_basis` (the images of a basis of `E` over `ℚ` span `E_∞` over `ℝ`);
    `normAtPlace_mixedEmbedding_le` and `norm_le_of_normAtPlace_le` (a bound for all conjugates of
    `x ∈ E` is the same as a bound at every place); `exists_round` (for a basis of `d` algebraic
    integers with conjugates at most `G`, every element of `E_∞` is within `d G / 2`, at every place,
    of an element of `𝒪_E`); `exists_round_of_heights` (the statement of the manuscript: within
    `e^{R³}` for `E = ℚ(S)` of degree at most `d`, heights at most `R²` and `8d ≤ R`).
  - `LatticeCount.lean`: Section 22.3, estimate (22.5). `toMixed` (the map `E^r → E_∞^r`),
    `relSpanReal α M H` (the extended `N_H`: the `E_∞`-span of the images of the integral relations
    of size `H`), `InBody α M H x` (the class of `x ∈ E^r` lies in the convex body `𝒦`: some
    `y ∈ E_∞^r` with `|y_i| ≤ M_i` at every place has `x − y` in the extended `N_H`),
    `latticeInterBody α M H` (the set `Λ ∩ 𝒦` of classes in `W_* = E^r / N_H`) and `evalQ α M H` (the
    map `φ : W_* → K`); `exists_finset_span_eq_relSpan` (at most `r` integral relations of size `H`
    span `N_H`); `exists_intBounded_lift` (if every element of `E_∞` is within `ρ₀` of `𝒪_E`, every
    element of `Λ ∩ 𝒦` has a lift in `𝒪_E^r` with conjugates at most `(1 + r ρ₀ H) M_i`);
    `evalQ_injOn` (for `2 (1 + r ρ₀ H) ≤ H'` and `N_H = N_{H'}`, `φ` is injective on `Λ ∩ 𝒦`);
    `ncard_latticeInterBody_le` (then `Λ ∩ 𝒦` is finite, with at most as many elements as there are
    evaluations of those lifts); `ncard_latticeInterBody_le_explicit` and
    `exists_level_ncard_latticeInterBody_le` (estimate (22.5): under the hypotheses of
    `card_evaluations_le` there is `e^{R⁵} ≤ H ≤ e^{2R⁵}` with `N_H = N_{H e^{2R³}}`, and for every
    such `H` the set `Λ ∩ 𝒦` is finite with at most `n e^{R⁷}` elements).
  - `Cramer.lean`: linear algebra over a number field `E` for the last paragraph of Section 22.3.
    `norm_det_le` (a determinant of order `m` whose entries have conjugates at most `B` has
    conjugates at most `m! B^m`); `det_mul_repr` (Cramer's rule for a basis of `E^m`);
    `exists_clearing_of_basis` (for a basis of `E^m` of vectors of `𝒪_E^m` with conjugates at most
    `B` there is an integer `1 ≤ D ≤ (m! B^m)^d`, `d = [E : ℚ]`, such that `D` times every coordinate
    of every vector of `𝒪_E^m` in this basis is in `𝒪_E`, with conjugates at most `(m! B^m)^d` when
    the vector has conjugates at most `B`); `exists_clearing_of_span` (for a set `G` of such vectors
    with span `V`: a basis of `V` from `G` extends by standard vectors `e_l`, `l ∈ I₀`, to a basis of
    `E^m`; the `e_l` are independent modulo `V`; `D e_i` is congruent modulo `V` to a combination of
    the `e_l` with coefficients in `𝒪_E` of conjugates at most `(m! B^m)^d`; and `D x` is a
    combination of elements of `G` with coefficients in `𝒪_E` for every `x ∈ V ∩ 𝒪_E^m`).
  - `LongIndices.lean`: Section 22.3, the long indices, for any set `Lg` of indices called long.
    `wCls` (the classes `w_i`), `longSpan` (`W₀`, the span of the `w_i` with `i` long), `projLong`
    (`ψ : W_* → W_*/W₀`); `longSpan_ne_bot` (`W₀ ≠ 0` when some long index has `α e_i ≠ 0`);
    `mk_mem_longSpan_iff` and `mk_mem_longSpan_iff_restr` (`[x] ∈ W₀` exactly when the restriction of
    `x` to the short coordinates lies in the span of the restrictions of the integral relations of
    size `H`); `exists_cleared_basis_projLong` (the 2 consequences with one integer: if `H M_i ≤ B`
    for the short indices, there are a set `I₀` of short indices and `1 ≤ D ≤ (r! B^r)^d` such that
    the `ψ(w_l)`, `l ∈ I₀`, are a basis of `W_*/W₀`, `D ψ(w_i) = ∑ a_l ψ(w_l)` with `a_l ∈ 𝒪_E` of
    conjugates at most `(r! B^r)^d`, and `D [x] = [y]` with `y ∈ 𝒪_E^r` zero at the short indices
    for every `x ∈ 𝒪_E^r` with `[x] ∈ W₀`, which is `D (Λ ∩ W₀) ⊆ Λ₀`);
    `exists_cleared_basis_projLong_explicit` (the statement of the manuscript, `D ≤ e^{R¹⁰}` and
    conjugates at most `e^{R¹⁰}`, for short widths at most `e^{R⁸}`, `0 ≤ H ≤ e^{2R⁵}`, `2rd ≤ R`
    and `8d ≤ R`).
  - `ProjectionFibers.lean`: Section 22.5, the first count up to estimate (22.9). The statements are
    proved for 2 additive maps on `ℤ^r`, an evaluation and a projection, and then read for
    `x ↦ αx` (`evInt`) and `x ↦ ψ([x])` (`projInt`), with widths `M_i` that are natural numbers.
    `card_image_intBox_mul_le` (covering by translates: the image of the box of widths `T M_i` has
    at most `(2T + 1)^r` times as many elements as the image of the box of widths `M_i`);
    `zeroFiber` (the set `Z`); `card_image_le_mul_card_zeroFiber` (`|B| ≤ T |Z|`, which is
    `m₁ ≤ |Z|`); `card_image_mul_card_sub_le` (`T |Z − Z| ≤ 35^r |B|`, if integer vectors with
    `|x_i| ≤ 34 M_i` and evaluation zero have projection zero, which holds for `H ≥ 34` by
    `projInt_eq_zero_of_evInt_eq_zero`; properness of `B` is not used);
    `card_image_projInt_le_exp` (`T ≤ e^{R¹⁰}` for short widths at most `e^{R⁸}`, `r ≤ R`,
    `R ≥ 2`); `card_image_projLong_add_le` (the classes `ψ([c + x])`, `|x_i| ≤ 4M_i`, take at
    most `9^r T` values); `sources`, `card_sources_le` (solutions with prescribed projections have
    at most `|Z ∩ uZ|` source displacements), `card_sources_mul_le` (so, by (22.4), at most
    `m₁ exp(18 r − h(u)/(14 d))`); `sourcesProj` (the source displacements of the solutions of
    (22.6) with rotation `u` and `ψ([c + x]) = z`), `card_sourcesProj_mul_le` (estimate (22.9)
    with (22.7) as a hypothesis) and `card_sourcesProj_mul_le_of_two_witnesses` (estimate (22.9)
    for a two-witness offset pair: `T |sourcesProj| ≤ |B| exp(18 r − h(u)/(14 d))`, `d = [K : ℚ]`,
    for `e^{R⁵} ≤ H`, `R ≥ 4[E : ℚ] + 3` and a long index `i₀` with `α e_{i₀} ≠ 0`).
  - `ClearedProjection.lean`: Section 22.5, the coordinate that carries the denominator.
    `clearedCoord` and `smul_projLong_mk_eq_sum` (the coordinates `∑_i v_i a_{il}` of `D ψ([v])` in
    the basis `ψ(w_l)`, `l ∈ I₀`); `clearedCoord_eq_of_projLong_eq_smul` (if `ψ([v′]) = u ψ([v])`,
    the coordinates of `v′` are `u` times those of `v`); `exists_clearedCoord_ne_zero`;
    `exists_integral_coordinate_of_two_witnesses` (for a two-witness offset pair and a class
    `z ≠ 0` there is `ζ ∈ 𝒪_E`, `ζ ≠ 0`, with conjugates at most `e^{R¹¹}`, such that `uζ ∈ 𝒪_E`
    for every `u` cleared at `e^{R²}` that has a solution of (22.6) with `ψ([c + x]) = z`; for
    `e^{R⁵} ≤ H ≤ e^{2R⁵}`, short widths at most `e^{R⁸}`, `2rd ≤ R`, `8d ≤ R`);
    `exists_integral_coordinate_of_height` (the same with heights: `denIdeal E u ∣ (ζ)` whenever
    `sourcesProj` is not empty, and `N(ζ) ≤ e^{[E:ℚ] R¹¹}`). The sum over the denominators that
    the manuscript derives from this is in the next 3 files.
  - `FixedIdeal.lean`: the count at a fixed ideal that Section 22.2 states and Section 22.5 uses.
    `card_le_of_integral_ratios` is the count for any set of nonzero elements whose ratios are
    algebraic integers, which Section 21.1 uses as well.
    `isIntegral_div_of_denIdeal_eq` (if `u`, `u′` have the same denominator ideal, and `u⁻¹`,
    `u′⁻¹` too, then `u′/u` is an algebraic integer, because it maps the lattice
    `den(u⁻¹) = u · den(u)` into itself); `denIdeal_ringEquiv_eq` and `isIntegral_div_of_rotation`
    (for rotations, `u τ(u) = 1` with `τ` an automorphism of `E`, the denominator ideal of `u`
    alone is enough); `card_rotations_of_denIdeal_le` (at most `(2q + 2)^m e^{9m²}`, `m = [E:ℚ]`,
    rotations with a given denominator ideal have all conjugates at most `e^q`: unit bins for the
    numbers `log |σu|`, and at most `e^{9m²}` integers of `E` with conjugates at most `e`,
    `ncard_boundedIntegers_exp_one_le`); `card_rotations_of_denIdeal_le_of_height` (the same for
    `h(u) ≤ q` with the height of a field `K ⊇ E`); `two_mul_add_two_pow_mul_exp` (the bound is
    `exp(9m² + m log(2q + 2))`). No factorization of ideals is used.
  - `DenominatorSum.lean`: Section 22.5, the sum over the denominators and the product (22.10).
    `SameOrdersUpTo K X u w` (the orders of `u` and `w` agree at every prime of `K` above a
    rational prime `p ≤ X`; the list of (22.3) is a finite set `T ⊆ K`); `placeDen`, `smallDen`,
    `largeDen` (the integers `x` of `E` such that `x w` is integral at the primes of `K` above
    the `p ≤ X`, respectively above the `p > X`); `denIdeal_eq_inf`
    (`den_E(u) = smallDen ⊓ largeDen`); `smallDen_eq_of_sameOrdersUpTo` (the small part depends
    only on the entry of the list); `exists_smooth_mul_rough`, `natCast_mem_largeDen` and
    `exists_rough_ideal` (for `ζ ≠ 0` in `𝒪_E` there is an ideal `𝔞 ∋ ζ`, all of whose prime
    ideals have norm above `X`, that lies in the large part of every denominator ideal containing
    `ζ`); `sum_divisors_le_prod` (in a Dedekind domain, the sum of a multiplicative weight over
    the divisors of `𝔞` is at most `∏_{𝔭 ∣ 𝔞} (1 − w(𝔭))⁻¹`); `normWeight θ` (the weight
    `N(·)^{−θ}`); `sum_normWeight_denIdeal_le` (the sum of `N(𝔟)^{−θ}` over the denominators
    is at most `#T ∏_{𝔭 ∣ 𝔞} (1 − N(𝔭)^{−θ})⁻¹`); `two_pow_card_normalizedFactors_le` and
    `prod_inv_one_sub_normWeight_le` (the product is at most `exp(2 Ω X^{−θ})`, with
    `Ω ≤ log₂ N(𝔞)` the number of prime factors); `sum_normWeight_denIdeal_le_exp_one` (for
    `X = R^J`, `J = (d + 2)^{10} ⌈log R⌉`, `θ ≥ 1/(112 d)`, `R ≥ 4[E:ℚ] + 3` and
    `N(ζ) ≤ e^{[E:ℚ] R¹¹}` the sum is at most `e · #T`, so the product (22.10) is at most `e`);
    `sum_rotations_normWeight_le` ("Sum over `u` by (22.10)": the sum of `N(den_E u)^{−θ}` over
    the listed rotations of height at most `R²` whose denominator contains `ζ` is at most
    `(2R² + 2)^m e^{9m²} · e · #T`). The orders at the primes of `E` never appear.
  - `NonzeroProjection.lean`: Section 22.5, the first count for one pair of offsets.
    `denIdeal_eq_comap`, `absNorm_denIdeal_le_absNorm_denIdeal`,
    `log_absNorm_denIdeal_le_rotHeight` (`h(u) ≥ log N_E den_E u` for the height of `K`);
    `exp_neg_height_le` (if `h(u) ≥ F₀`, then
    `e^{−h(u)/(14d)} ≤ e^{−F₀/(28d)} (N_E den_E u)^{−1/(28d)}`);
    `sum_card_sourcesProj_nonzero_le` (for a two-witness offset pair, a finite list `T` and a
    finite set `𝒰` of listed rotations with `F₀ ≤ h(u) ≤ R²`, the sum of `#sourcesProj` over
    `u ∈ 𝒰` and the classes `z ≠ 0` is at most
    `9^r |B| exp(18 r − F₀/(28 d)) (2R² + 2)^m e^{9m²} · e · #T`, `m = [E:ℚ]`, `d = [K:ℚ]`);
    `card_pairs_nonzero_le` (the same bound for any finite set of pairs `(u, v)` with `u ∈ 𝒰`
    and `v` a source displacement of nonzero class). Not formalized: the sum over the pairs of
    offsets.
  - `ValuationBasis.lean`: Section 22.5, second count, the algebra at one prime, with no
    localization. `exists_valuation_basis` (among finitely many vectors `g_i` of a vector space
    over a field with a valuation `v` there is an independent subfamily `I` such that every `g_i`
    is a combination of it with coefficients of valuation at most 1; a smallest subfamily with
    the second property works); `coord_eq_of_smul_sum_eq` and
    `valuation_mul_le_one_of_smul_sum_eq` (if `μ ∑ δ_i g_i = ∑ η_i g_i` with `v(η_i) ≤ 1`, and
    `v(μ δ_i) ≤ 1` outside `I`, then `v(μ δ_a) ≤ 1` for `a ∈ I`); `valuation_natCast_eq_one`,
    `valuation_intCast_eq_one` (an integer prime to `p` is a unit at a prime of `E` above `p`);
    `pow_succ_dvd_of_valuation_le_one` (if `u p^k` is not integral at such a prime, `p ∤ m` and
    `m u n` is integral there, then `p^{k+1} ∣ n`); `exists_two_coordinates` (if the `g_i` span
    a space of dimension at least 2, `u p^{k+1}` is integral at the prime and `u p^k` is not,
    there are `a ≠ b` such that, whenever `m u ∑ δ_i g_i` is a combination of the `g_i` with
    coefficients in `𝒪_E` and `p^{k+1}` divides the integers `δ_i`, `i ≠ a, b`, it divides
    `δ_a` and `δ_b`).
  - `BoxCongruences.lean`: Section 22.5, second count, the count in the box.
    `card_mul_sq_le_of_congruences` (let `X` be a set of integer vectors with `|x_i| ≤ L_i`, `S`
    a set of coordinates and `Q > 0`; if for every prime power `p^j ∥ Q` there are coordinates
    `a ≠ b` outside `S` such that two members of `X` that agree on `S` and are congruent modulo
    `p^j` outside `S ∪ {a, b}` are congruent modulo `p^j` at `a` and `b`, then
    `#X · Q² ≤ ∏_{i ∈ S} (2L_i + 1) · ∏_{i ∉ S} (2L_i + Q)`); `coordModulus` (the modulus `N_i`
    of the coordinate `i`: the product of the `p^j` for which `i` is not one of the 2
    coordinates) and `prod_coordModulus_mul_sq` (`∏_{i ∉ S} N_i · Q² = Q^n` for the number `n`
    of coordinates outside `S`). The proof is one injection: the coordinates in `S`, the
    residues modulo `N_i` and the quotients of `x_i + L_i` by `Q` determine `x`.
  - `ZeroProjection.lean`: Section 22.5, second count, estimate (22.11) for one rotation.
    `primePart P n` (the part of `n` at the primes with the property `P`) with
    `factorization_primePart_of_dvd`; `intDen u` (the least positive integer `q` with `q u`
    integral, the `∏ p^{j_p}` of the manuscript; the equality with the formula for `j_p` is not
    formalized) with `intDen_le_absNorm_denIdeal`, `intDen_le_exp_rotHeight`
    (`∏ p^{j_p} ≤ N_E den_E u ≤ e^{h(u)}`) and `exists_valuation_of_prime_dvd_intDen` (for
    `p^j ∥ intDen u` a prime of `E` above `p` at which `u p^j` is integral and `u p^{j−1}` is
    not); `exists_modulus_smul_mk_eq` (one integer `1 ≤ m ≤ e^{R¹⁰ + R³}`, the product of `m₀`
    of Section 22.4 and `D` of Section 22.3, such that for every solution of (22.6) with
    `ψ([c + x]) = 0` the class `m u [c + x]` is the class of a vector of `𝒪_E^r` that vanishes at
    the short indices); `exists_modulus_card_sourcesProj_zero_le` (**(22.11)**: if
    `dim_E W₀ ≥ 2`, the short widths are at most `e^{R⁸}` and the long ones at least `e^{R⁸}`,
    then for every `u` of height at most `R²` and every `Q` whose primes do not divide `m` and
    have the same exponent in `Q` as in `intDen u`,
    `#(sourcesProj … u 0) · Q² ≤ 8^r ∏_i (2M_i + 1)`);
    `exists_modulus_card_sourcesProj_zero_le_primePart` (the same for `Q = ∏_{p ∤ m} p^{j_p}`).
    Properness of the progression is not used; for a proper one `∏_i (2M_i + 1) = |B|`.
  - `ZeroProjectionSum.lean`: Section 22.5, second count, the sum over the rotations.
    `le_mul_rpow_mul_rpow` (`x q² ≤ A` and `x ≤ A ε` give `x ≤ A q^{−3/2} ε^{1/4}`: (22.11) to
    the power 3/4 and (22.9) at `z = 0` to the power 1/4); `exp_neg_height_div_le`
    (`e^{−h/c} ≤ e^{−F₀/(2c)} N(den_E u)^{−1/(2c)}` for `h(u) ≥ F₀`); `PlaceAbove`,
    `denIdeal_eq_inf_three` (the denominator ideal is the intersection of its parts at the
    primes above `p ≤ X`, above `p > X` with `p ∣ m`, above `p > X` with `p ∤ m`),
    `primePart_mem_placeDen`, `natCast_pow_mem_placeDen`;
    `sum_normWeight_le_exp_one_of_pow_mem` (the primes that divide `m`: ideals that all contain
    one power of an integer `b ≤ e^{R¹⁰ + R³}` with prime factors above `X = R^J` have
    `∑ N^{−θ} ≤ e` for `θ ≥ 1/(112 d)`, by the product (22.10));
    `card_divisors_le_two_pow`, `card_ideals_natCast_mem_pow_le` (the other primes: if the
    prime factors of `Q` are above `X ≥ 2^{8[E:ℚ]}`, a set `S` of ideals that contain `Q` has
    `#S⁸ ≤ Q`), `sum_Icc_rpow_le` (`∑_{Q ≤ N} Q^{−11/8} ≤ 4`),
    `sum_rpow_le_four_of_natCast_mem`; `sum_rotations_roughPart_weight_le`
    (`∑_u Q(u)^{−3/2} N(den_E u)^{−θ} ≤ (2R² + 2)^{[E:ℚ]} e^{9[E:ℚ]²} · 4e · #T` over the listed
    rotations of height at most `R²`, `Q(u)` the part of `intDen u` at the primes `p > X` that
    do not divide `m`); `exists_long_index_of_finrank_pos`; `sum_card_sourcesProj_zero_le`
    (**the second count for one pair of offsets**: at most
    `8^r ∏_i (2M_i + 1) · exp(9r/2 − F₀/(112d)) · (2R² + 2)^{[E:ℚ]} e^{9[E:ℚ]²} · 4e · #T`
    pairs of a listed rotation with `F₀ ≤ h(u) ≤ R²` and a displacement of class 0) and
    `card_pairs_zero_le`.
  - `ExceptionalPairs.lean`: Section 22.5, the sum over the pairs of offsets. `MotionSol`
    (a solution `(u, x, y)` of (22.6) for the offsets `o = (s, t)`, with `u` in a finite set
    `𝒰` of rotations and `v = s + αx ≠ 0`, `w = t + αy` in `U`), `IsLift` (`c` is the vector of
    Section 22.4 for 2 solutions with distinct rotations), `liftOf`, `isLift_liftOf`,
    `eval_eq_of_isLift` (`s = αc`), `Exceptional` (the pair `(u, v)` comes from a solution for
    `o`, and `u` is the only rotation that occurs for `o`, or `ψ([c + x]) ≠ 0`, or
    `dim_E W₀ ≥ 2`); `card_filter_smul_mem_le` (the count for one rotation in the setting of
    Section 22.3); `card_exceptional_offset_le` (**one pair of offsets**: at most the sum of the
    bound for one rotation and the bounds of the 2 counts); `card_exceptional_le` (**the sum
    over the pairs of offsets**: `#𝒪` times that sum bounds the pairs that are exceptional for
    some `o ∈ 𝒪`); `exceptional_saving_le`, `exceptional_total_le` and the lemmas before them
    (the arithmetic, in terms of `a = R^0.01`); `card_exceptional_le_exp` (**the bound of the
    manuscript**: if `r ≤ R^0.01`, `|U| ≤ e^{R^0.005} n`, `∏_i (2M_i + 1) ≤ e^{R^0.01} n`,
    `#𝒪 ≤ e^{4R^0.01}`, `#T ≤ e^{R^0.1}`, `F₀ = R^0.2` and `224 [K:ℚ] ≤ R^0.02`, the exceptional
    pairs number at most `n exp(−R^0.18)`). The bound is used in `ComparisonCost.lean`.
  - `ComparisonCost.lean`: Section 22.6, first 2 paragraphs: the cost of the comparisons in the
    exceptional cases. A comparison is a pair of segments `((p, q), (p', q'))` of points of `P`
    with `p' − q' = u (p − q)`. `card_pass_inter_rel_domain_le` (**one domain**: for `D ⊆ P`
    with at most `N` labels, the passing pairs of `D × D` with labels in a given set number at
    most `N² B ε₂^{s₁} ω n |D|` plus `B ω` times the number of all such pairs, by the third and
    the second line of (22.2)); `excComparisons` (the comparisons with a given ratio, a passing
    first segment and a condition on the 4 labels), `card_excComparisons_fiber_le`,
    `card_rel_matchSet_le` (for one motion they are the pairs of points of its domain),
    `card_excComparisons_le` (one ratio, by the first moment), `sum_card_excComparisons_le`
    (**the sum over the ratios**: at most `#Us · N² B ε₂^{s₁} ω n³ + B ω (#Us · n² + n² · #X)`,
    for a set `X` that contains the pair `(u, p − q)` of every comparison in question with
    `p ≠ q`); `ptLabel` (the label `(s_p, ψ([x_p]))`), `card_image_ptLabel_le` (at most
    `#A · ∏_{i short} (4M_i + 1)` labels), `sq_card_image_ptLabel_le_exp` (at most `e^{R¹¹}`
    pairs of labels for `R ≥ 4`); `ExcComparison` (the comparison is exceptional for `u`: for
    its pair of offsets, `u` is the only rotation, or `ψ([c + x_p − x_q]) ≠ 0`, or
    `dim_E W₀ ≥ 2`), `ExcLabels`, `excLabels_iff` (this depends on the 4 labels only),
    `exceptional_of_excComparison` (such a comparison with `p ≠ q` gives an exceptional pair
    of `ExceptionalPairs.lean`); `sum_card_excComparisons_le_exp` (**the cost**: in the ranges
    of the manuscript, with `2|A| ≤ e^{R^0.01}`, `2n ≥ e^{R¹⁰⁰}` and the second and third lines
    of (22.2) with `B = R^{C₀}`, exponent `0.95` and threshold `e^{−R³⁰}`, the exceptional
    comparisons with a passing first segment, over all rotations of `𝒰`, number at most
    `3 R^{C₀} e^{−R^0.18} ω n³`); `sum_card_excComparisons_le_rpow` (at most `R^{−100} ω n³`
    for `R ≥ (100 (C₀ + 101))^100`). The rest of Section 22.6 is in `LabelRelation.lean`.
  - `LabelRelation.lean`: Section 22.6 from its third paragraph on: the relation `𝓔` of (22.12).
    `RelLabel`, `relLabels` (the pairs of labels of (22.12): `dim_E W₀ ≤ 1`, and for some pair
    of offsets `o = (s, t)` with two witnesses, `s_p − s_q = s` and
    `ψ([x_p]) − ψ([x_q]) = −ψ([c_o])`; the relation is `rel P lab (relLabels …)`),
    `mem_rel_relLabels`; `card_filter_fst_relLabels_le`, `card_filter_snd_relLabels_le` (a
    label is in at most `#𝒪` pairs on either side), `card_offsets_le_exp`
    (`#((A − A) ×ˢ (A − A)) ≤ e^{4R^0.01}`); `motionSol_of_comparison`,
    `excComparison_of_not_mem_rel` (**outside the relation, a comparison is exceptional**: if
    its ratio is in `𝒰`, `p ≠ q` and `(p, q)` is not in the relation, it is one of the
    comparisons of `ComparisonCost.lean`); `Listed` (the condition (22.3) on a ratio);
    `card_monoPairs_outside_le` (**the same-colour comparisons outside the relation are all
    counted**: for a set `S` of nonzero passing segments with a colouring that refines length,
    the ordered pairs of segments of one colour with the first one outside the relation number
    at most `(c₂ + 12 C₁ C + 3) ω n³ R^0.21`; they are of 4 kinds: ratio that fails (22.3), by
    hypothesis at most `c₂ ω n³ R^0.21`; ratio of height at most `R^0.2`
    (`small_height_cost_of_tail`); motion with fewer than `n e^{−R⁴}` point matches
    (`omission_small_matches`); middle rotation, and then exceptional
    (`sum_card_excComparisons_le_rpow`)); `card_sdiff_rel_le` (the Cauchy–Schwarz step: at
    most `√(c C* R^−0.15) ω n²` segments of `S` outside the relation), `pairs_to_relation`,
    `pairs_to_relation_explicit` (the count of `PairsToPoints.lean` for the relation itself);
    `rel_relLabels_large` (**the relation is large, and `dim_E W₀ = 1`**: with
    `c = c₂ + 12 C₁ C + 3`, at least `(θ − √(c C* R^−0.15)) ω n²` retained segments are in the
    relation, `(θ − √(c C* R^−0.15) − e^{−R} − 2 e^{−R^0.01}) n² ≤ C₁ |𝓔|`, and
    `dim_E W₀ = 1` if `√(c C* R^−0.15) < θ`). Hypotheses that are not proved: the bound (22.2),
    the retained segments with their colours and the exceptions to (22.3). Two more hypotheses are
    proved in other files: the theorem of Guth and Katz (`RichMotionTail`; `GuthKatzBound.lean`),
    and that `𝒰` contains every rotation of height above `R^0.2` that satisfies (22.3) and occurs in
    a motion with at least `n e^{−R⁴}` point matches (`exists_mem_listedRot` in
    `RotationField.lean`). Not formalized: the 2 passages of Section 22.6 on the additional
    hypotheses of Proposition 22.1, which Assertion B does not use.
  - `LatticePoints.lean`: lattice points with multiplicity, for Section 22.7 (Mathlib has
    Blichfeldt's principle and Minkowski's theorem for one lattice point).
    `sum_measure_le_mul_of_card_le`, `exists_card_lt_forall_mem_vadd` (if `k μ(F) < μ(s)` for a
    fundamental domain `F` of a countable group that preserves `μ`, some point lies in more than
    `k` translates of `s`), `exists_card_lt_lattice_of_mul_measure_lt` (a convex symmetric set
    with `k μ(F) 2^dim < μ(s)` holds more than `k` lattice points),
    `exists_card_lt_mem_ideal_lt` (the same for a nonzero fractional ideal `I` of a number
    field and the box `|x|_w < f_w`), `prod_pow_mult_le_of_card_le` (**the count in a box
    bounds its volume**: if that box holds at most `N` elements of `I`, then
    `∏_w f_w^{mult w} ≤ N √|disc K| N(I)`).
  - `IdealRadii.lean`: Section 22.7, first 2 paragraphs, for the generator `w∗ = wCls α M H i₀`
    with `w∗ ≠ 0` (`wCls_ne_zero`: this holds when `α e_{i₀} ≠ 0`) and `1 ≤ M i₀`.
    `lineCoeffs`, `lineIdeal` (`𝔞 = {a : a • w∗ ∈ Λ}`), `isFractional_lineCoeffs`,
    `one_mem_lineIdeal`, `lineIdeal_ne_zero`, `exists_smul_wCls_eq` (on a line `W₀` every
    element is a multiple of `w∗`), `mem_lattice_inter_longSpan_iff`
    (**`Λ ∩ W₀ = 𝔞 w∗`** when `dim_E W₀ = 1` and `i₀` is a long index); `InLine` (the set `𝒞`
    of the `c ∈ E ⊗ ℝ` with `c w∗ ∈ 𝒦`), `inLine_mixedEmbedding_iff`, `inLine_one`,
    `diagMixed`, `diagMixed_mem` (a submodule of `(E ⊗ ℝ)^r` over `E ⊗ ℝ` is a product over
    the places), `InLine.of_normAtPlace_le` (**`𝒞` is a product of intervals and disks**: if
    `μ_w ∈ 𝒞` for every place `w` and `|c|_w ≤ |μ_w|_w` for all `w`, then `c ∈ 𝒞`),
    `exists_bound_of_inLine` (`𝒞` is bounded); `lineRadius` (`T_w`, the supremum of `|c|_w`
    on `𝒞`), `normAtPlace_le_lineRadius`, `one_le_lineRadius`,
    `inLine_of_normAtPlace_lt_lineRadius`; `smul_wCls_mem_latticeInterBody`,
    `prod_normAtPlace_pow_le`, `prod_lineRadius_pow_le` (if `|Λ ∩ 𝒦| ≤ N`, then
    `∏_w T_w^{mult w} ≤ N √|disc E| N𝔞`), `prod_mk_embeddings_eq`,
    `prod_lineRadius_le_explicit` (**the volume estimate**: under the hypotheses of (22.5),
    `∏_σ T_σ ≤ n e^{R⁷} √|disc E| N𝔞`, the product over the embeddings; the manuscript has a
    further factor `exp(O(d log 2d))`), `apply_le_mul_lineRadius` (if `z • w∗` is the class of
    a vector with conjugates at most `s M_i`, then `|z|_w ≤ s T_w`). The radii are suprema, so
    that `𝒦` is compact and convex is not used.
  - `BoxPoints.lean`: Section 22.7, last paragraph. `finrank_longSpan_eq_one`, `exp_add_four_le`,
    `exists_box_point` (**one pair of the relation**: for `(p, q)` in the relation of (22.12),
    a long index `i₀` with `w∗ ≠ 0`, rotations of `𝒰` of height at most `R²` and
    `4 [E:ℚ] + 3 ≤ R`, there is `z : E` with `p − q = z • α e_{i₀}`, with
    `|z|_w ≤ e^{2R³} T_w` at every place `w`, and with `m z ∈ 𝔞` for an integer
    `1 ≤ m ≤ e^{R³}`); `discr_exponent_le`, `log_abs_discr_adjoin_le` (**the discriminant bound
    of Section 22.3**: `log|disc ℚ(S)| ≤ 2d(d − 1) + 2d · 2(d − 1)R²` for a set `S` of elements
    of height at most `R²`, with `d = [ℚ(S):ℚ]`), `log_abs_discr_adjoin_le_pow` (at most `R¹⁰`
    when `8d ≤ R`); `box_exponent_le`, `prod_exp_mul_radii_le` (from the volume estimate and
    `log|disc E| ≤ R¹⁰`: `∏_σ e^{2R³} T_σ ≤ n e^{R²⁰} N`); `box_of_relation_param` and
    `box_of_relation_explicit` (**the box**: a nonzero fractional ideal `𝔞` and radii
    `ρ_w > 0` with `log|disc E| ≤ R²⁰` and `∏_σ ρ_σ ≤ n e^{R²⁰} N𝔞`, such that every pair of
    the relation has `p − q = z • γ` with `z : E`, `|σ z| ≤ ρ_σ` for every embedding and
    `m z ∈ 𝔞` for an integer `1 ≤ m ≤ e^{R²⁰}`; the first takes the discriminant bound and the
    volume estimate as hypotheses, the second is in the setting of (22.5), with `E = ℚ(S)` and
    `γ = β i₀ ≠ 0`); `card_eq_sum_card_rows`, `exists_row_card_ge`, `exists_row_card_ge_mul`
    (**the choice of `q`**: a relation `𝓔 ⊆ P²` has a point `q` with at least `|𝓔|/|P|` first
    partners, and with at least `b |P|` of them if `b |P|² ≤ |𝓔|`). These theorems are joined
    with `rel_relLabels_large` in `BoxFromRotations.lean`.
  - `RotationField.lean`: the last paragraph of Section 22.2, for a number field `K` with an
    embedding `emb : K →+* ℂ`. `conj_eq_inv_of_norm_eq_one`, `exists_conj_mem_adjoin` (**a field
    generated by numbers of modulus 1 is stable under complex conjugation**: every `x` of `ℚ(S)`
    has a `y` of `ℚ(S)` with `emb y` the conjugate of `emb x`), `conjOn`, `conjEquiv`,
    `emb_conjEquiv`, `mul_conjEquiv_eq_one` (complex conjugation as an automorphism `τ` of such a
    field, with `u · τ u = 1` when `|emb u| = 1`); `card_matchSet_eq_card_inter`,
    `mem_ratios_of_two_matches` (the rotation of a motion with 2 point matches is a ratio of 2
    differences of points); `sigRot` (the significant rotations), `rotField` (the field `E`),
    `rotField_conj`, `finrank_rotField_le`, `rotConj`, `emb_rotConj`, `sigRot_spec`; `listedRot`
    (the middle rotations that satisfy (22.3), a finite set), `listedRot_spec` and
    `exists_mem_listedRot` (the 2 hypotheses of `rel_relLabels_large` on the set `𝒰`).
  - `BoxTransport.lean`: `InBox E n R Z` (the elements of `Z` lie in a box of the number field
    `E` with the parameters of Section 22.7: `log|disc E| ≤ R¹⁰`, a nonzero fractional ideal `𝔞`
    and numbers `T_w` at the places with `∏_σ T_σ ≤ n e^{R⁷} √|disc E| N𝔞`, and every `z` of `Z`
    has `|z|_w ≤ e^{2R³} T_w` and `m z ∈ 𝔞` for an integer `1 ≤ m ≤ e^{R³}`), `InBox.mono`;
    `absNorm_map_ringOfIntegers`, `exists_fractionalIdeal_map`, `embEquiv`, `InBox.map` (**a box
    is carried along an isomorphism of number fields**).
  - `BoxFromRotations.lean`: Proposition 22.1, first conclusion. `ProgressionHyp` (the hypotheses
    (22.1)) with `card_prog`, `sizes`, `exists_rep` and `exists_long` (**a long index exists**:
    some `M_i ≥ e^{R⁸}` when `e^{R^100} ≤ 2n` and `R ≥ 2`); `SieveHyp` (the passing pairs with
    (22.2), the retained segments, the colours, the list and the exceptions to (22.3));
    `GuthKatz` (the theorem of Guth and Katz for all finite sets, a hypothesis in this file and
    the theorem `guthKatz` of `GuthKatzBound.lean`);
    `exp_pow_le_of_le_rpow_log` (`R ≤ L^0.01` gives `e^{R^100} ≤ 2n`), `one_lt_mul_exp_neg`,
    `eventually_mul_log_pow_le`, `loss_le`, `degree_conditions`, `eventually_box_conditions`
    (**one threshold for all conditions on `R`**), `assembly_arith`;
    `box_of_rotations_explicit` (**Sections 22.2 to 22.7 joined**, with explicit conditions on
    `R`: a relation `𝓔 ⊆ P²` with
    `(θ − √((c₂ + 12 C₁ C + 3) C* R^−0.15) − e^{−R} − 2 e^{−R^0.01}) n² ≤ C₁ |𝓔|` and a set `Z`
    with `InBox E n R Z` that holds `(p − q)/β_{i₀}` for every pair of `𝓔`), `box_of_rotations`
    (for `R ≥ R₀`, with `(θ − ε) n² ≤ C₁ |𝓔|`); `rotFieldC` (the copy of `E` in `ℂ`),
    `rotField_map`, `rotFieldEquiv`, `coe_rotFieldEquiv`, `rotFieldC_numberField`,
    `rotFieldC_conj`, `inBox_rotFieldC`, `rotFieldC_subset_range`, `finrank_rotFieldC_le`;
    `InBox.param` (box parameters at most `R²⁰`), `AdmitsBoxCounted` (a box in the sense of
    Definition 1.2 with the number `n` in place of `|S|` in the bound for the radii),
    `AdmitsBoxCounted.admitsBoxWithField`, `admitsBoxCounted_of_inBox`,
    `priceBCore_iff_admitsBoxCounted` (the conclusion of `PriceBCore` is of this form);
    `admitsBox_of_rotations` and `admitsBox_of_guthKatz` (**Proposition 22.1, first
    conclusion**: for all constants there is `R₀` such that, for `R ≥ R₀`, a degree at most
    `A₁ (log R)²` and every `b` with `b C₁ ≤ θ − ε`, a set of at least `b n` of the points
    admits a box of parameter `R²⁰` with field `rotFieldC`, counted with `n`). `K` is not
    assumed stable under conjugation. The second conclusion of the proposition is not
    formalized.
  - `GuthKatzBound.lean`: the theorem of Guth and Katz on rich motions, from the second dependency.
    `GuthKatzBridge.rich_motions` (the bound in the vocabulary of `priceEntropy24`, composed from 7 of
    its theorems), `GuthKatzBridge.guthKatz_richMotions` (`∃ C ≥ 0, ∀ Q, RichMotionTail Q C`), both
    as in the check of 30 December in
    [`../assertion-b/guth-katz-bridge/`](../assertion-b/guth-katz-bridge); `guthKatz : GuthKatz`;
    `admitsBox_of_progression` (**Proposition 22.1, first conclusion, with no hypothesis from outside
    the proposition**) and `admitsBox_of_sanders` (the same with `|P − P| ≤ exp(R^0.001) |P|` in place
    of `ProgressionHyp`, on the theorem of Sanders alone).
  - `PointLineBound.lean`: the point-line theorem of Section 2.1 for direct motions, from the second
    dependency. `PointLineBound C` (for a finite `Q ⊆ ℂ`, a set `S` of motions `z ↦ uz + t` with
    `|u| = 1`, `u ≠ 1`, and a set `E ⊆ Q × Q`: at most
    `C(|S|^{1/2}|E|^{3/4} + |S|^{2/3}|E|^{1/3}|Q|^{1/3} + |S| + |E|)` pairs `(g, m)` with `g(m₁) = m₂`),
    `PointLineBridge.point_line` (composed from 2 of its theorems, `exists_spatial_bound` and
    `planar_incidence`) and `pointLineBound : ∃ C ≥ 1, PointLineBound C`.
  - `DoublingProgression.lean`: estimate (5.3) of Section 5.1, the progression of a set with small
    doubling, and the hypotheses (22.1) from it. `SandersBR K C` is Theorem 1.1 of T. Sanders, *On the
    Bogolyubov–Ruzsa lemma*, for the additive group of a field `K` in the case without a subgroup,
    with the constant `C`, and `Sanders` says that it holds for `ℂ` with some `C ≥ 0`; these are
    hypotheses, not proved. `card_nsmul_sub_nsmul_le` ((5.2), from Mathlib's Plünnecke–Ruzsa
    inequality: `|U − U| ≤ e^κ |U|` gives `|mU − nU| ≤ e^{(m+n)κ} |U|`);
    `exists_cover_of_large_subset` (in any abelian group: for `B ⊆ 2(U − U)` with `|B| ≥ e^{−h} |U|`
    there is `A ⊆ U` with `U ⊆ A + (B − B)`, `|log(|B|/|U|)| ≤ max(4κ, h)` and
    `log(2|A|) ≤ log 2 + 5κ + h`, by Mathlib's Ruzsa covering lemma); `neg_prog`, `prog_sub_prog`,
    `prog_comp_of_width_zero`, `ne_zero_of_injOn` (progressions are symmetric, generators of width 0
    can be left out, the others are nonzero when the progression is proper); `SandersBR.comap`
    (Sanders's theorem passes to a field that embeds); `exists_progression_of_doubling` (**(5.3) with
    its constants**: rank at most `C s⁶` with `s = κ + log 2`, and
    `|log(|B|/|U|)| + log(2|A|) ≤ 9κ + log 2 + 2 C s⁶ log(2s)`), `exists_progression_of_doubling'`
    (for `κ ≥ 1`: `25 C κ⁶` and `(100 C + 10) κ⁶ log(2 + κ)`), `exists_progression_of_doubling_pow`
    (for `|U − U| ≤ e^t |U|` with `225 C + 20 ≤ t³`, all of it at most `t^10`),
    `exists_progressionHyp_of_doubling` (**the hypotheses (22.1)** from `|P − P| ≤ exp(R^0.001) |P|`,
    for `225 C + 20 ≤ R^0.003`); `admitsBox_of_doubling` and `admitsBox_of_guthKatz_of_sanders`
    (Proposition 22.1 with that bound in place of the progression).
  - `WideGenerators.lean`: Section 21.5, and estimate (2.10) in the vocabulary of this library.
    `ratioField P` is the field generated by the ratios `(a − b)/(c − d)` of differences of points of
    `P` (`ratioField_le_iff`, `ratioField_eq_adjoin`, `ratioField_image_similarity`).
    `exists_adjoin_richMultipliers` (**(2.10)**: for `D(P) ≤ n/L^{9/20}`, `H ≥ H₀`, `H² ≤ L^{9/20}`
    the multipliers of the motions with between `e^H` and `n e^{−H}` matches generate `ratioField P`;
    the proof is Astra's, `PriceEntropy.closure_middle_multipliers`); `mem_of_card_sq_lt`,
    `mem_of_cover` (the freezing argument: a motion with more matches than the square of the number of
    cosets has its multiplier in the field); `ProperCover`, `coverSize` (the progression of (21.1) and
    the quantity that it bounds); `exists_adjoin_wideRatios` (Section 21.5 with its inequalities) and
    `exists_wide_generators` (**Section 21.5**: for `ρ + 0.4 a < 0.2` and large `n` the largest width is
    at least `exp(L^{1−2ρ})`, and the ratios of the generators of width at least `exp(R^0.4)`,
    `R = L^a`, to any fixed generator generate `ratioField P`).
  - `HeightCompression.lean`: Section 21.4. `SmallDifferenceSets` (Proposition 18.1) and
    `HeightsFromCover` (the height assertion of Section 21.2) are statements, not theorems; the first
    is proved from `OrderPatterns` in `DisplacementCount.lean`, from Propositions 16.1 and 17.1
    and the lists of Section 18.1 in `PatternCount.lean`, and from Propositions 16.1 and 17.1 and
    estimate (2.6) in `LevelLists.lean`, and from Propositions 16.1 and 17.1 alone in
    `MarkedParts.lean`, the second from the elimination estimates in `HeightAssertion.lean`.
    `exists_clear_denominator`, `exists_integral_similarity` (the last similarity: division by a
    difference and multiplication by its norm), `prog_map`, `ProperCover.map`, `coverSize_map`,
    `exists_coverHyp_of_doubling` (the covering (21.3) by (5.3)), `conjStable_ratioField` (by
    Assertion A), and `exists_compressed_of_statements` (**Proposition 21.1 with Section 21.5** from
    the theorem of Sanders and the 2 statements; its conclusion is the structure `Compressed`).
  - `IntegralRoots.lean`: Section 20.3. `exists_card_integral_roots_le`: for `F ∈ ℤ[T, Y]` irreducible,
    monic in `Y` of degree at least 2, with degrees at most `D` and coefficients at most `H`, at most
    `C (1 + D + log(2BH))^11 √B` integers `|t| ≤ B` have an integer `y` with `F(t, y) = 0`; the
    manuscript has the exponent 24. The steps: `card_common_zeros_le` (resultant),
    `exists_local_branch` (Newton's iteration in `ℤ[Z]`), `exists_auxiliary_coeffs` (Thue's
    pigeonhole principle, in place of the vanishing determinants), `card_class_le` (one residue
    class), `card_integral_points_le`, `exists_many_primes` (Chebyshev), `card_integral_roots_le_nat`.
  - `AffineContent.lean`: Section 21.1, the contents of the values of an affine form
    `F(x) = A₀ + ∑ x_j A_j` over the integers of a number field, with explicit constants. `resChar` (the
    prime number below a prime ideal), `two_pow_card_primes_le`, `card_primes_above_le`,
    `card_mul_width_le`, `card_le_of_line_congr` (counting in a box by its lines), `Hit`,
    `exists_hit_variable` (each prime ideal has a variable that a hit determines), the 4 kinds of
    exceptional points (`card_minorAt_zero_le`, `card_hits_list_le`, `card_hits_minor_le`,
    `card_small_hits_le`), `exists_good_points`, `card_contents_le`.
  - `AffineScalars.lean`: Section 21.1 with the parameters of the manuscript. `exists_content_count`
    (**(21.2)**: outside a proportion `exp(−L^{τ/8}/2)` of the box the values are nonzero and have at
    most `exp(4 L^τ)` contents; the manuscript has `exp(L^{2τ})`), `exists_scalar_count` (at most
    `exp(9 L^τ)` scalars `λ` in `F₁(x) = λ F₂(y)`), with `isIntegral_div_of_vecContent`,
    `log_conjugate_bounds`, `card_scalars_le`, `exists_minor_of_rank` and
    `exists_content_count_param` (the same in terms of `u = L^{τ/8}`).
  - `CoefficientField.lean`: Section 19.2. `LogSize` (log size in the sense of the manuscript),
    `smallField` (the field generated by the elements of log size at most `h`),
    `exists_eq_succ_of_doubling`, `exists_coefficientField` (**(19.3)**: at some `H = exp(2^j a)`,
    `2^j ≤ d`, the elements of log size at most `H²` lie in the field generated by those of log size
    at most `H`), `exists_extend_embedding`.
  - `ShortModel.lean`: Section 19.3. `linEval`, `prodEval`, `tens`, `relLin`, `relProd` (the spans of
    the short relations among a list and among its products), `exists_stable_pair` (**(19.4)**),
    `QuotCoords` (coordinates of the quotients `E`, `F` with a basis among the coordinate vectors,
    cleared by one integer), `exists_quotCoords_relLin`, `exists_quotCoords_relProd`,
    `tens_mem_relProd` and `proj_tens` (the bilinear map `M` of (19.6) is well defined),
    `prodEval_proj_tens` (evaluation takes `M` to multiplication), `proj_eq_zero_of_linEval` and
    `proj_eq_zero_of_prodEval` (the transfer of relations of log size at most `Gh`).
  - `FiniteFibers.lean`: Section 19.4, finiteness. `zeros_finite_of_bounded` (a bounded algebraic
    subset of `ℂⁿ` is finite: Noether normalization, lying over, Nullstellensatz),
    `exists_bound_tensC`, `finite_fiber` (without zero divisors the normalized fibres of a bilinear
    map at a nonzero value are finite).
  - `ZeroDivisors.lean`: Lemma 19.1. `SmallSolutions` (the elimination estimate (19.2), a statement:
    a system with a complex solution has an algebraic one with bounded degrees and conjugates),
    `exists_transport` (a conjugate solution for another embedding of `k`), `finrank_adjoin_le_prod`,
    `norm_trace_le`, `false_of_algebraic_relation` (the trace argument), `no_zero_divisors`
    (**Lemma 19.1** for every embedding of `k`, from `SmallSolutions`).
  - `FactorBounds.lean`: Section 20.1 for one coordinate. `kron` (the Kronecker substitution),
    `abs_coeff_le_of_dvd` (the bound of Mignotte by the Mahler measure), `factor_bounds`,
    `integralNormalization_bounds`, `exists_monic_factors`, `exists_rational_specializations` (outside
    few integers `t`, every rational root of `F(t, Y)` is `−p(t)/A(t)` for one of at most `l`
    polynomials `p`).
  - `Elimination.lean`: `EliminationEstimate` (the elimination estimate (19.1), a statement: for
    quadratic systems with integer coefficients and the parameter in the constant terms, one
    polynomial `F(T, Y)` for each unknown that vanishes in every finite fibre),
    `eq_zero_of_forall_embedding` (the embedding matrix is invertible), the Weil restriction
    (`weilQ`, `weilL`, `weilC`, `sum_quadEval_weil`, `finite_weil_fibre`), `exists_weil_elimination`
    ((19.1) over `k`), `exists_small_solutions` (the version without parameter: at most
    `exp(C (N + 1)²)` solutions, cleared by one integer).
  - `MovingProduct.lean`: Section 20.1. `finite_supported_fiber`, the system (20.4) (`mpQ`, `mpL`,
    `mpC`, `quadEvalk_mp_iff`), `finite_mp_fibre`, the candidate tuples (`candDen`, `candVec`) and
    their residuals (`candRes`, `intRoots`), `exists_moving_specializations` (**the conclusion of
    Section 20.1**: outside few integers, every solution of (20.4) specializes a polynomial one).
  - `PolynomialFactors.lean`: Section 20.2. `polyM`, `RootFree` ("primitive" as "no common complex
    zero"), `exists_primitive`, `exists_const_of_rootFree`, `vdeg`, `vtop`, `linVec`,
    `polynomial_factors` (**Section 20.2**: a constant factor that divides `M(e, e)`, or two linear
    factors with (20.5) coefficientwise), `rootFree_Q`, `linProd` and `linProd_noZD` (the product of
    two linear vectors has no zero divisors).
  - `MovingFactors.lean`: Lemma 20.1. `exists_fibre_set` (the normalized fibres without parameter
    lie in one set of size `exp(C (N + 1)²)`), `factor_cases`, `exists_moving_factors` (**Lemma
    20.1** over `k`), `proj_tens_eq_bilk`, `proj_single_symm` (`M` is symmetric), `eval_cases`,
    `transfer_cross` (the second identity of (20.3), transferred without `λ`),
    `exists_moving_factors_model` (**Lemma 20.1** in the model of Section 19.3).
  - `LengthComparisons.lean`: the last step of Section 21.3. `revMatchSet`, `Compared` (two segments
    compared by a multiplier, directly or reversing), `card_direct_le`, `card_reverse_le`,
    `sum_sq_le_poor_add_rich`, `card_matchSet_le_union`, `card_revMatchSet_le_union` (a reversing motion
    of `P` is a direct motion of `P ∪ P̄`), `sq_card_le_of_compared` (**Guth and Katz with reversing
    motions, and Cauchy–Schwarz**: `|S|² ≤ D(P) (2 |Λ| T n² + 16 C n³ (4 + 6 log(2n/T)))`).
  - `ComparisonModel.lean`: Sections 21.2 and 21.3, the model of Section 19 for one ordered pair of
    offsets. `exists_small_basis` (a rational basis of integers of the coefficient field), `CmpIdx`,
    `cmpList` (the list `β₁, …, β_r, s, t` with its conjugates, `m = 2r + 4`), `disp`, `shortPart`,
    `BadDisp` (the bad displacements), `proj_single_conj_one`, `logSize_of_proj_mem_span` (rank one gives
    small log sizes), `not_mem_span_of_bad` (**rank at least two, including the constant**),
    `card_mul_le_of_mem_line` (the line exclusions), `card_fiber_excl_le`, `proj_tens_icast_eq` (the
    product relation `M(ŵ, ŵ*) = M(v̂, v̂*)` in `F`), `eq_zero_of_proj_tens`, `formConst`, `formCoeff`,
    `two_le_finrank_form` (the forms of (21.5) keep rank two), `conjRing`, `PairLevel` (the numerical
    conditions of one level of Section 19.3).
  - `PairComparisons.lean`: `exists_pair_multipliers` (**Section 21.3 for one ordered pair of offsets**,
    from `SmallSolutions` and `EliminationEstimate`: outside a proportion `η` of the parameters on each
    side, the comparisons of bad displacements of equal length go through at most `Λ_max` multipliers),
    with `card_image_shortPart_le`, `exists_line_excl`, `exists_fiber_excl`, `affForm_tgt`, `affForm_src`.
  - `BadSegments.lean`: `sub_eq_of_rep`, `card_seg_fiber_le`, `card_bad_le` (**the bad-segment
    assertion**, summed over the ordered pairs of offsets, with `sq_card_le_of_compared`).
  - `LevelBounds.lean`: exponential bounds for the bounds of Sections 19 and 20 (`bLin_le_exp`,
    `bProd_le_exp`, `mfW_le_exp`, `elimBound_le_exp`, `zdBound_le_exp`) and `pairLevel_of_bounds` (the
    conditions of one level from a few inequalities).
  - `HeightsOfPairs.lean`: `exists_cover_rep` (one representation per point), `exists_common_clearing`,
    `exists_base_point`, `heights_of_pairs` (**the base point and the scaling**).
  - `HeightConditions.lean`: `HeightArith` (the inequalities in `L` that the proof uses, for
    `τ = ξ/4`), `eventually_heightArith` (they hold for large `L`), `pairLevel_of_heightArith`,
    `badBound_of_heightArith`, `posLog_le_of_heightArith`.
  - `HeightAssertion.lean`: `cover_bounds` (the sizes in a covering (21.3); the largest width is at least
    `e^{√L}`), `PairMultipliers`, `heights_normalized`, `heightsFromCover_of_estimates` (**the height
    assertion of Section 21.2** from `SmallSolutions` and `EliminationEstimate`), and
    `exists_compressed_of_estimates` (Proposition 21.1 with Section 21.5 from the theorem of Sanders,
    `SmallDifferenceSets` and the 2 estimates).
  - `DisplacementCount.lean`: the end of Section 18.2. `bothOrders`, `wellJoined`,
    `card_offDiag_sdiff_bothOrders_le`, `card_sub_wellJoined_mul_le` (`|V − V| |U| ≤ 2|M|²`, the graph
    argument), `card_sdiff_wellJoined_mul_le` (few deleted points), `orderVector` (the valuations at
    all nonzero primes), `isIntegral_div_of_orderVector_eq` (the orders determine the principal
    ideal), `card_le_of_levels`, `card_displacementSet_le` (the count of displacements, summed over
    the lengths), `OrderPatterns` (what Sections 16 and 17 and Section 18.1 give Section 18.2, a
    statement), `SmallDifferenceSetsInField` (Proposition 18.1 for points of the field),
    `smallDifferenceSets_of_orderPatterns` (**Proposition 18.1** from `OrderPatterns`), and
    `exists_compressed_of_patterns` (Proposition 21.1 with Section 21.5 from the theorem of Sanders,
    `OrderPatterns` and the 2 elimination estimates).
  - `PatternCount.lean`: the rest of Section 18.2. `card_filter_resChar_le` (at most `d` places above
    a prime), `card_places_le` and `exists_places_le` (at most `d(X+1)` places above the primes
    `p ≤ X`), `exists_places_support` (the places where some difference has nonzero order),
    `log_absNorm_le` (`log N𝔭 ≤ d log p`), `exists_classes` (`d` classes with one place per prime),
    `sum_choose_le_pow`, `card_image_near_base_le` (functions near a fixed one with values in short
    lists: at most `(|F|N+1)^m` of them), `LargeCharacteristics` (Proposition 16.1),
    `SmallCharacteristics` (Proposition 17.1 with Section 17.5, at `S = L`, `H = L^0.005`, `ϵ = γ/10`),
    `ListsOfLevels` (the lists of Section 18.1), three statements, `eventually_patterns_arith`,
    `patterns_count_arith`, `loss_arith` (the arithmetic), `orderPatterns_of_sections`
    (**`OrderPatterns`** from the 3 statements), `smallDifferenceSets_of_sections` (**Proposition
    18.1** from them), and `exists_compressed_of_sections` (Proposition 21.1 with Section 21.5 from
    the theorem of Sanders, the 3 statements and the 2 elimination estimates).
  - `BallTree.lean`: integer ultrametrics on a finite set and their trees of balls, for Section 18.1.
    `uball`, `IsUltra`, `uball_eq_or_disjoint` (balls of one level are equal or disjoint), `thr` (the
    threshold level of a point: the least level at which its ball has more than `a` points), `excl`
    and `card_excl_le` (pairs whose smallest common ball has at most `a` points: at most `|P|a`),
    `brLevels` and `card_brLevels_mul_le` (the levels where a ball splits into 2 balls of more than
    `a` points: at most `|P|/a`), `heavy`, `levList`, `card_levList_le` (with the threshold levels of
    at least `b` points, a list of at most `|P|/a + |P|/b` levels), `mem_brLevels_or_thr` and
    `light_of_not_mem_levList` (a retained pair off the list has a point whose threshold level is the
    level of the pair and belongs to fewer than `b` points).
  - `LevelLists.lean`: Section 18.1 from estimate (2.6). `comparisons`, `motionOf` (the comparisons of a
    finite set and the direct motion of one), `MarkedPartsWith`, `MarkedParts` (**estimate (2.6)** for
    marked parts, a statement, proved in `MarkedParts.lean`), `sq_card_le_D_mul` (Cauchy–Schwarz on
    lengths), `bad_pairs_count` (the pairs off the lists of integer ultrametrics at a finite list of
    coordinates, counted through (2.6) with 2 partitions per coordinate), `ordLevel`,
    `isUltra_ordLevel`, `ordLevel_shift` (the orders at a place: an ultrametric that shifts by the order
    of the multiplier), `linkGraph`, `linkLevel`, `linkLevel_bounds`, `isUltra_linkLevel`,
    `linkLevel_shift`, `floor_log_sub_linkLevel_mem` (the single-linkage level at an embedding:
    `log|σ(x−y)| − log n ≤ level < log|σ(x−y)| + 1`, an ultrametric whose shift lies within `log n + 1`
    of `log|σ(u)|`), `eventually_lists_arith` (the arithmetic), `listsOfLevels_of_markedParts`
    (**Section 18.1**, `ListsOfLevels`, from (2.6)), `orderPatterns_of_marked`,
    `smallDifferenceSets_of_marked` (**Proposition 18.1** from Propositions 16.1 and 17.1 and (2.6)) and
    `exists_compressed_of_marked` (Proposition 21.1 with Section 21.5 from the theorem of Sanders,
    Propositions 16.1 and 17.1, (2.6) and the 2 elimination estimates).
  - `MarkedParts.lean`: estimate (2.6) of Section 2.3, with (2.7) for one dyadic range, as in the
    manuscript. `card_translations_le` (the translations: at most `n³`), `markedMatches`,
    `card_marked_le_sum` (the other comparisons with a marked first match, at most the sum over their
    motions of marked matches times matches), `holder_parts` (Cauchy–Schwarz and Hölder with the
    exponents 3/2 and 3 over the parts), `level_bound` (**(2.7)**: the point-line bound on each part
    for the motions with `2^s ≤ k_g < 2^{s+1}`), `sum_cube_root_le`, `sum_inv_pow_le`, `upper_cutoff`,
    `log_cutoff_le` (the sums over the middle ranges, from `2^{6m} > J⁶` to `n/J²`), `final_arith`,
    `markedPartsWith_of_bounds` (**(2.6)** with the constant `100 C_I (C + 1)` from the point-line bound
    and (2.1)), `markedParts : MarkedParts`, `listsOfLevels : ListsOfLevels`, and
    `orderPatterns_of_characteristics`, `smallDifferenceSets_of_characteristics` (**Proposition 18.1**
    from Propositions 16.1 and 17.1 alone) and `exists_compressed_of_characteristics` (Proposition 21.1
    with Section 21.5 from the theorem of Sanders, Propositions 16.1 and 17.1 and the 2 elimination
    estimates).
  - `AgreementCount.lean`: Section 17.5, counting agreements. `SmallResidueClasses` (**Proposition
    17.1** with `S = L`, `H = L^{0.005}`, in a weaker form with one coordinate per place: the good
    places, the normalizations `z ↦ (z − z₀)/a`, at most `b₀` outliers per retained point, and the
    class bound `nL^D/q` (17.1); a statement, not proved), `sum_powersetCard_prod_le_pow`,
    `sum_choose_card_eq`, `card_filter_mul_choose_le`, `sum_inv_le_one_add_log` (sums over
    `b`-subsets, double counting, Markov's inequality for a binomial moment, the harmonic sum),
    `agreements`, `card_agree_on_le`, `sum_choose_agreements_le` (**(17.6)** from (17.1)),
    `orderVector_sub_eq_of_integral`, `smallCharacteristics_of_residueClasses` (**Section 17.5**:
    `SmallCharacteristics` from Proposition 17.1), and `orderPatterns_of_residueClasses`,
    `smallDifferenceSets_of_residueClasses` (**Proposition 18.1** from Propositions 16.1 and 17.1) and
    `exists_compressed_of_residueClasses` (Proposition 21.1 with Section 21.5 from the theorem of
    Sanders, Propositions 16.1 and 17.1 and the 2 elimination estimates).
  - `ResidueClasses.lean`, `ComparisonCounts.lean`, `JointClasses.lean`, `GreedyRemoval.lean`,
    `HeavyClasses.lean`: Section 17.4. `coordHom`, `NInt`, `Outlier`, `SameRes`, `SameLabel` (the 2
    coordinates `z`, `z̄` at a place, integrality after normalization, outliers, first residues, labels),
    `val_coord_eq_one`, `sameRes_motion_iff` (a comparison of separated integral points acts by units),
    `ResidueClasses` (**Proposition 17.1** at `S = L` with both coordinates; a statement) and
    `smallResidueClasses_of_residueClasses`. `cmpBetween`, `motK`, `card_cmp_self_le`,
    `sum_offDiag_matches_le`, `card_cmp_lt_le`, `card_cmp_swap_lt_le` (comparisons, motions, (15.3)
    and the ends of the middle range, from the theorem of Guth and Katz), `sq_card_le_D_mul_cmp` (the
    rectangle bound at `S = L`: Cauchy-Schwarz on distances). `jcls`, `UnitOn`, `sum_offDiag_first_le`
    ((15.3) summed over target classes), `card_smallToBig_le`, `sum_sq_repeated_le` (the mass-ratio
    estimate of Section 5.2 with the partial bijection). `greedy_removal` (the removal of heavy classes,
    with the maximality behind (17.5)). `card_cases_le`, `card_piece_le` (the 2 cases of the section for
    one removed class and one sublist, with Price's constants), `card_cmp_removed_le`, `cmp_bound_le`
    (all comparisons of the segments: `O_b(n³ log L)`), `card_partners_ge`, `card_pieces_ge` (at least
    `n²L^−β/2` segments), `false_of_removed` (the contradiction with the rectangle bound), `ClassesStart`
    (what Sections 17.1 to 17.3 give Section 17.4; a statement), `residueClasses_of_start`
    (**Proposition 17.1** from it), `smallDifferenceSets_of_start` (**Proposition 18.1** from
    Proposition 16.1 and `ClassesStart`) and `exists_compressed_of_start` (Proposition 21.1 with
    Section 21.5 from the theorem of Sanders, Proposition 16.1, `ClassesStart` and the 2 elimination
    estimates).
  - `MiddleRange.lean`, `SampledPrimes.lean`, `OutlierCounts.lean`: Section 17.3, with estimate (13.1).
    `card_translations_mid_le`, `card_mid_marked_C`, `MidRange`, `card_mid_marked_le`,
    `card_mid_marked_snd_le` (**estimate (13.1)** in the middle range `K₀ ≤ k_g ≤ n/K₀`, from (2.7)
    summed over the dyadic ranges, for points of the field, the first or the second match in one
    prescribed part per motion), `card_cmp_not_mid_le` (both ends of the middle range in both target
    orders: at most `4Cn³(4 + 6 log K₀)`). `sampleWeight`, `sum_sampleWeight_sq_dev` (independent
    sampling: weights, mean and variance of a sampled count), `exists_sample` (Chebyshev with
    averaging), `exists_records` (the records of Section 17.3), `exists_dyadic`. `Vset` (the sets
    `V_J` of (17.2)), `outs`, `segs`, `listCmp`, `GoodStart` (the output of Section 17.1; a
    statement), `ListComparisons` (estimate (17.3), the output of Section 17.2; a statement, proved in
    `PrescribedLists.lean`),
    `outlier_of_cmp`, `outs_subset_union` ((17.4)), `card_midCmp_records_le`, `card_shared_le`,
    `card_midCmp_remainder_le` (the 2 cases), `card_segs_ge` (the partner count), `false_of_segs`,
    `false_of_many_outliers` (the contradiction with the rectangle bound), `classesStart_of_good`
    (**`ClassesStart`** from `GoodStart` and `ListComparisons`, with `β = min(η/10, 10^−5)` and
    `b₀ = 400a`), `residueClasses_of_good` (**Proposition 17.1**) and `smallDifferenceSets_of_good`
    (**Proposition 18.1** from Proposition 16.1, `GoodStart` and `ListComparisons`).
  - `CosetClasses.lean`, `PrescribedLists.lean`: Section 17.2, estimate (17.3). `SameCos`, `jcos`
    (cosets modulo the valuation rings in the normalized coordinates, joint over a list of places),
    `sameRes_of_pole` (a pole of the multiplier forces the source residue), `sameCos_of_unit`,
    `sameCos_image_of_unit` (a unit multiplier forces the source coset and the target coset),
    `card_heavy_le` (at most `|Z|/μ` joint cosets have more than `μ` points), `val_sub_lt_one_of_cosets`
    (the cosets of `x` and `x′` fix the first residue of the multiplier), `TRes`, `trcls`, `tRes_of_match`,
    `card_trcls_le` (translation residues: the matches of a motion lie in one class, and a class has at
    most `|P|` times a joint class of a source). `midBnd` (the bound of (13.1) for parts of mass `λn²`),
    `listBound_eventually` (the numerics in `L`), `card_caseA_le` (Case A: a pole at each place of a
    sublist), `card_light_src_le`, `card_light_tgt_le` (Case B with a light coset of `x` or `x′`, through
    the first and the second match of the swapped motion), `card_heavy_pair_le`, `card_heavyCase_le`
    (Case B for one pair of heavy cosets), `card_unitCase_le` (Case B), `listCmp_subset_cover` (the 2
    cases cover the comparisons of (17.3)), `card_listCmp_le` (the sum over sublists and choices),
    `listComparisons` (**`ListComparisons`**, with `a = 2r`, `r = ⌈(|C∗| + 8800)/ϵ⌉`, from the theorem
    of Guth and Katz and the point-line theorem), `classesStart_of_goodStart`, `residueClasses_of_goodStart`
    (**Proposition 17.1** from `GoodStart`) and `smallDifferenceSets_of_goodStart` (**Proposition 18.1**
    from Proposition 16.1 and `GoodStart`).
  - `SeparatedPairs.lean`, `ListClasses.lean`: Section 17.1, the sets `V_J` of (17.2). `card_colourings_ge`,
    `exists_separated_rect` (the colouring of residues: one colouring keeps `4^−|T|` of the separated pairs
    in a rectangle), `card_sep_eq_sum`. `JointTest` (**the joint test (12.1)** of Proposition 12.1 at
    `S = L`, whole list, one chosen coordinate per place; a statement), `GoodPlaces` (the good places and
    their normalizations, the first half of the output of Section 17.1; a statement), `Pint` (`P_J`),
    `card_sdiff_Pint_le`, `resLabel`, `card_separated_ge` (at least `n − 4|J|αn` separated partners),
    `exists_separated_rect_list`, `card_le_of_classes`, `card_heavyList_le` (heavy joint classes hold at
    most `h₀` points, from the test on one rectangle), `card_sdiff_Vset_le` (**(17.2)**), `heavy_nu_le`,
    `heavy_fin_le`, `four_card_le_half`, `final_le` (numerics), `goodStart_of_goodPlaces` (**`GoodStart`**
    from `JointTest` and `GoodPlaces`, with `C∗ = C₀(1) + 10` and `c_V = 2b + 4^b`),
    `residueClasses_of_goodPlaces` (**Proposition 17.1**) and `smallDifferenceSets_of_goodPlaces`
    (**Proposition 18.1** from Proposition 16.1, `JointTest` and `GoodPlaces`).
  - `BallRectangles.lean`, `GoodPlaces.lean`: Section 17.1, the good places. `ordC` (the order of a
    coordinate difference at a place), `Tight`, `RowFun`, `ColFun`, `BallRect` (**the rectangles split by
    balls**), `TestAt` and `JointTest.testAt` (the joint test for one list), `rowCls`, `card_light_rows_lt`
    (the light vectors of orders give fewer than `ν` segments, by (13.1) in the middle range and the
    rectangle bound), `card_mul_le_of_disjoint`, `false_of_ballRect` (**a ball rectangle at `b₂` places is
    impossible** when `ϵb₂ ≥ C₀(40) + 45`, through (12.1) at `C = 40`), `rows_final`, `ballRect_eventually`
    (numerics). `ballC`, `GoodAt` (no ball with between `m` and `n − m` points), `ordC_le_max`,
    `ordC_cross` (ultrametric), `exists_min_ball`, `exists_children_half`, `exists_quarter` (**the
    quarter argument**), `exists_rect_of_bad` (a rectangle of area `≥ m²/16` at a bad place),
    `exists_common_greedy`, `exists_common_rect` (`b₂` rectangles with common area
    `≥ (δ/2)(δ/4)^{b₂}|Ω|`, chosen one at a time), `exists_norm_of_good` (the normalization at a good
    coordinate), `goodPlaces_eventually` (numerics), `card_badPlaces_le` (**the exception bound**, at most
    `L^{3η}` bad places), `goodPlaces_of_jointTest` (**`GoodPlaces` from `JointTest`**, with
    `b₂ = max(1, ⌈(C₀(40) + 45)/ϵ⌉)`, `η = min(ϵ/8, 1/(8000(b₂ + 1)))`, `m = ⌈L^−η n⌉`),
    `goodStart_of_jointTest`, `residueClasses_of_jointTest` (**Proposition 17.1** from (12.1)) and
    `smallDifferenceSets_of_jointTest` (**Proposition 18.1** from Proposition 16.1 and (12.1)).
  - `OrientedMotions.lean`, `PrimeReciprocals.lean`, `LargeClasses.lean`, `SegmentExclusions.lean`,
    `SelectedMotions.lean`, `ReferenceSegments.lean`, `GroupSegments.lean`, `OrderNumerics.lean`,
    `GroupBounds.lean`, `OrderAllocations.lean`: Section 16, Proposition 16.1. `omatch`, `omotion`
    (motions `w ↦ u σ_ε(w) + t` of either orientation, the in-order motion of a comparison), `OUnit`,
    `exists_forced_coord` (**the forced input residue** at a nonunit place), `val_sub_of_oUnit`,
    `val_sub_two` (the 2 allocations), `sum_sq_omatch_le` (Guth and Katz for both orientations);
    `sum_inv_primes_le` (`∑_{p ≤ n} 1/p ≤ 4(1 + log(2 log 2n))`, from Chebyshev); `bigF`, `kStar`,
    `eligBound`, `ivStart`, `InIv`, `RichSeg` and `LargeResidueClasses` (**Propositions 10.1, 13.1 and
    15.1** in the unrestricted range with the 2 consequences of Section 10.9, as Section 16 uses them; a
    statement); `hitPlaces`, `hitPrimes`, `sum_choose_hitPrimes_le` (**(16.1)**), `card_many_primes_le`,
    `sum_inv_places_le`; `oUnit_of_small_classes`, `card_nonunit_primes_lt`, `card_vectors_le` (at most
    `2(2|H| + 1)^m` vectors); `exists_refs`, `card_cmp_bad_le`, `card_unselected_le` (the reference
    segments); `remSegs`, `card_sdiff_remSegs_le`, `nonunit_places`, `exists_group_good` (one group);
    `card_intervals_le` (at most `11 log L + 1` intervals), `OrderArith`, `eventually_orderArith` (the
    inequalities in `L`); `ClassesOut`, `grp`, `sfx`, `gsegs`, `actPl`, `inactive_classes`,
    `large_classes`, `card_sdiff_rem_le`, `sqrt_cost_le`, `exists_group_bound` (the bound for one group
    with the manuscript's numbers); `vec_total_le`, `largeCharacteristics_of_classes` (**Proposition 16.1
    from `LargeResidueClasses`**, with `ζ = θ/10`, `b = 2s`, `ζs ≥ |C| + 1`, `A = max(A₀, 3|C| + 20)`)
    and `smallDifferenceSets_of_classes` (**Proposition 18.1** from `LargeResidueClasses` and (12.1)).
  - `TestClasses.lean`, `RemovalOrder.lean`, `GroupCosts.lean`, `FirstRuleCosts.lean`, `TestRuns.lean`,
    `TestNumerics.lean`, `TestPhases.lean`, `StopRule.lean`, `ResidueTests.lean`: Sections 15.3 and 15.4,
    Proposition 15.1 as Section 16 uses it. `zcls`, `zclasses`, `zshift` (the classes of a partition, a
    set of pairs of a place and a coordinate, and the target partition of a motion), `zcls_omotion` (a
    unit motion maps a class into a single class), `exists_forced_pair`, `ointo`, `oinv`,
    `sum_offDiag_ointo_le` (**(15.3)** in either orientation, from Guth and Katz); `InRange`, `StepOK`,
    `RunTo`, `sum_sq_run_le` (**(15.8) for a run of removals**, `∑ k_g(U₀)² ≤ 8κ|U₀|`);
    `sum_card_mul_le` (the split at `e ≥ 2`), `sum_sq_range_le`, `graphZ`, `exists_target_graph`,
    `rule2_list_cost`, `rule2_double_cost`, `sum_offDiag_nonunit_le`, `heavyMatches`, `light_cost` (the
    mass-ratio estimate (5.5)), `rule1_cost` (the costs of the 2 rules of Section 15.3); `listThr`,
    `dblThr`, `ListConcl`, `DblConcl`, `exists_run_all`, `list_step`, `dbl_step` (the 2 rules give a removal
    of cost at most `κ` per point); `rule1_num`, `rule2_sqrt_num`, `range_moment_num`, `dbl_nonunit_num`
    (the numbers, `κ = K₀n²L^−49`, `K₀ = 240(C_G + 1)2^b`, `A ≥ 15000150`); `IncBound`, `IncTests`
    (**the incidence bound (15.4)** for the 3 tests), `TestSetting`, `TestSetting.phase_one` (test 1 at all
    places), `TestSetting.interval_run` (one interval: test 3, then test 2 by list length); `stop_num`,
    `card_sdiff_run_lt` (**the stop rule of Section 15.4**, by Cauchy–Schwarz on distances with Section
    10.9); `NormalizedSet` (**Propositions 10.1 and 13.1** in the unrestricted range with the 2
    consequences of Section 10.9, as Section 15 uses them; a statement), `TestIncidences` (**(15.4)**, a
    statement), `ResArith`, `eventually_resArith` (the inequalities in `L`), `card_sdiff_phase_lt` (test 1
    removes fewer than `nL^−1/50` points), `runSeq`, `TestSetting.exists_groups` (the groups `U_j`,
    property 2 and (15.2)), `largeResidueClasses_of_tests` (**`LargeResidueClasses` from `NormalizedSet`
    and `TestIncidences`**, `C = 10⁷`, `C_b = max(8K₀, C_b')`), `largeCharacteristics_of_tests`
    (**Proposition 16.1**) and `smallDifferenceSets_of_tests` (**Proposition 18.1** from the 2 statements
    and (12.1)).
  - `MassRanges.lean`, `RepeatedMatches.lean`, `PointLineStep.lean`, `IncidenceBound.lean`, `MapCounts.lean`:
    Sections 15.1 and 15.2, the incidence bound (15.4). `massRange` (the heavy classes `C` of a partition with
    `n < r|C| ≤ 2n`), `rangeHits` (the count `m` of (15.5): classes of the source range with at least 2
    matches into the target range), `projLines` (the point-pair lines of a motion for a projection),
    `card_projLines_full_le` (`r|Λ| ≤ 2n²` in the full projection); `heavyCls`, `cellWeight` (`A'_g`),
    `sum_cellWeight_le` (`∑_g A'_g ≤ C_G(4 + 6 log 2n)n²`, by (15.3)), `card_heavyMatches_le` (at most
    `n/m_h` singletons), `massIdx`, `repPart`, `sq_card_repPart_le` (**Cauchy–Schwarz for (15.5)**);
    `count_le_of_incidences` (`N ≤ c²M^(3/2) + c³QM + cM` from the point-line bound of Section 2.1),
    `sum_sq_bin_le` (one dyadic range of `k_g`, in place of (15.6)), `sum_translations_le`; `LineSums`,
    `MapCount`, `lineSums_of_mapCount` (the sums `U₁`, `U₂` from a count of reduced maps),
    `incBound_of_lineSums` (**(15.4) for one test** from its line sums); `incConst`, `inc_arith`,
    `incBound_of_lineSums_L` (the parameters `θ = L^−1000`, `θ₁ = L^1000`), `MapArith`, `incBound_test1`,
    `incBound_test2`, `incBound_test3` (the 3 tests), `MapTests`, `MapCounts` (**the counts of assigned maps
    of Section 15.2**; a statement), `testIncidences_of_mapCounts` (**`TestIncidences` from `MapCounts`**,
    `C_b = incConst C_G C_I`, `A ≥ max(A₀, 15000150)`), `largeResidueClasses_of_maps`,
    `largeCharacteristics_of_maps` and `smallDifferenceSets_of_maps` (**Proposition 18.1** from
    `NormalizedSet`, `MapCounts` and (12.1)).
  - `ResidueFields.lean`, `GridIncidences.lean`, `TestOneCount.lean`: Section 15.2, **the count of test 1**
    from the theorem of Stevens and de Zeeuw. `valRing`, `resFld` (the valuation ring of `K` at `𝔭` and its
    residue field), `redAt` (the residue of an integral element), `ringChar_resFld` (its characteristic is
    that of `𝓞_K/𝔭`), `ncoord`, `lab` (the label of a point, the residue of its normalized coordinate),
    `lab_eq_lab_iff` (same label iff same first residue), `rslope`, `rshift`, `rmap` (the reduced map of a
    motion), `val_rslope` (unit slope), `val_rshift_le` (integral intercept once the motion has a match),
    `sameRes_iff_rmap` (`g(x)` has the first residue of `y` iff the reduced map sends the label of `x` to
    that of `y`); `gridInc` (incidences of `A × B` with lines `y = sx + t`), `SdZBound`, `StevensDeZeeuw`
    (**Theorem 4 of Stevens and de Zeeuw** for lines that are not vertical; a hypothesis), `exists_pad`,
    `card_lt_of_sdz`, `sdz_arith` (`C(M^(5/4)N^(3/4) + N) < NΛ^−4 r` for `Λ ≥ 6 max(C, 1)`, `r ≥ Λ⁵`);
    `clsLab`, `card_massRange_le` (at most `r` classes in a mass range), `projLines_eq_filter` (the lines of
    the full projection from the reduced map), `rangeHits_le_incidences`, `mapCount_test1` (**fewer than
    `rL^40000` sets of lines** for `log 2n ≥ max(6 max(C, 1), 16/c₀, 4)`), `MapTests23`, `MapCounts23` (the
    counts of tests 2 and 3; a statement), `mapCounts_of_sdz` (**`MapCounts` from `StevensDeZeeuw` and
    `MapCounts23`**, constant `max(C₁, 1)`), `testIncidences_of_sdz`, `largeResidueClasses_of_sdz`,
    `largeCharacteristics_of_sdz` and `smallDifferenceSets_of_sdz` (**Proposition 18.1** from
    `NormalizedSet`, `StevensDeZeeuw`, `MapCounts23` and (12.1)).
  - `IsoscelesTriangles.lean`, `TestThreeCount.lean`: Section 15.2, **the count of test 3** from the
    theorem of Murphy, Petridis, Pham, Rudnev and Stevens. `sqDist`, `isoTriangles` (the triples
    `(a, b, c)` with `d(a, b) = d(a, c)` and `d(b, c) ≠ 0`), `MPPRSBound`, `MurphyEtAl` (**the last
    assertion of Theorem 4 of Murphy, Petridis, Pham, Rudnev and Stevens**: at most `C|A|^(7/3)` such
    triples for `|A| < char(F)^(4/3)`; a hypothesis), `prodDist`, `prodTriangles`, `toSquares`,
    `prodTriangles_le` (the same for the form `(x₁ − y₁)(x₂ − y₂)` when `2 ≠ 0`, through the algebraic
    closure), `prodComparisons`, `apexPairs`, `prodComparisons_le_card_mul_apex` (Cauchy–Schwarz over
    apexes), `prodDist_ne_zero_of`, `prodComparisons_le_of_mpprs` (**at most `(C + 1)|S|^(10/3)`
    comparisons of equal nonzero form**), `diagMap`, `prodDist_diagMap` (reciprocal slopes preserve the
    form), `goodPairs`, `card_mul_le_prodComparisons` (maps that each send `m` pairs of nonzero form of
    `D` into `E` number at most the comparisons of `D ∪ E` over `m`), `sq_card_le_goodPairs`; `lab2`,
    `clsLab2`, `rmap2` (the labels and the reduced map in both coordinates), `rslope_mul_rslope` (the
    slopes multiply to `uū = 1`), `sameRes_both_iff`, `projLines_eq_filter2`,
    `card_filter_clsLab_mul_le` (a single coordinate repeats at most `r₁L^−(10⁸)` times),
    `four_mul_lt_rpow`, `mapCount_test3` (**at most `32(C + 1)r^(4/3)L^16000` sets of lines**, for
    `A ≥ 3301` and `log 2n ≥ 64`), `MapTests2`, `MapCounts2` (the count of test 2; a statement, proved
    from Lemma 14.1 in `TestTwoCount.lean`),
    `mapCounts23_of_mpprs` (**`MapCounts23` from `MurphyEtAl` and `MapCounts2`**, constant
    `max(C₁, 32(C + 1))`), `mapCounts_of_mpprs`, `testIncidences_of_mpprs`,
    `largeResidueClasses_of_mpprs`, `largeCharacteristics_of_mpprs` and `smallDifferenceSets_of_mpprs`
    (**Proposition 18.1** from `NormalizedSet`, `StevensDeZeeuw`, `MurphyEtAl`, `MapCounts2` and (12.1)).
  - `AffineCorrelations.lean`, `LabelArrays.lean`, `TestTwoCount.lean`: Section 15.2, **the count of test 2**
    from Lemma 14.1. `corr` (the correlation `M_J(g) = ⟨g_J a_J, b_J⟩` of 2 arrays on a product of finite
    fields under a family of affine maps), `CorrBounds` (the bounds (14.1) with the loss `X`), `CorrMap` (the
    maps of (14.2)), `AffCorrAt`, `AffineCorrelations` (**Lemma 14.1** in uniform form: for every `m` and
    `δ > 0` there are `κ > 0` and `P₀` such that for `P ≥ P₀` fewer than `rP^δ` maps satisfy (14.2) when the
    bounds (14.1) hold with the loss `P^κ` and `P^−κ ≤ η ≤ 1`; a hypothesis), `CorrBounds.mono`,
    `AffCorrAt.mono`; `finite_resFld` (the residue fields are finite), `labs`, `labArr`, `rmaps` (labels,
    arrays of classes and reduced maps at the places of a sublist `I`), `corr_labArr`, `pairsAt`,
    `corr_labArr_eq` (**the correlation `M_I` counts the pairs of classes whose labels the reduced maps
    match**), `rangeHits_le_pairsAt` (the count of (15.5) is at most `M_J`), `projLines_eq_lines`,
    `card_projLines_le_of_classes`, `charProd` (`q_I`), `charProd_lt_sqrt`, `listThr_of_lt`,
    `card_mul_prod_le` (**(15.7)**), `charProd_le_of_range` (the minimum mass per label), `scArr`,
    `corrBounds_scArr` (**the bounds (14.1) for the arrays divided by `q_(J∖I)`**), `card_pairsAt_mul_le`,
    `exists_minimal_subset`, `sums_le_of_card`; `card_rmaps_lt` (**Lemma 14.1 on one projection**),
    `card_image_projLines_le`, `theta_le`, `le_theta` (the thresholds of the minimal lists), `sums_proj_le`
    (the line sums of one projection), `sums_le_of_parts`, `lineSums_test2` (**the line sums of test 2**,
    with the numbers as hypotheses), `test2_numbers`, `mapCounts2_of_affine` (**`MapCounts2` from
    `AffineCorrelations`**, `δ = 1/100`, `C₁ = 4·2^b`, `A ≥ max(6·10⁷, 10⁷/κ)`,
    `log 2n ≥ max(4, 100^(b²), P₀)`), `mapCounts23_of_affine`, `mapCounts_of_affine`,
    `testIncidences_of_affine`, `largeResidueClasses_of_affine`, `largeCharacteristics_of_affine` and
    `smallDifferenceSets_of_affine` (**Proposition 18.1** from `NormalizedSet`, `StevensDeZeeuw`,
    `MurphyEtAl`, `AffineCorrelations` and (12.1)).
  - `TaoBSG.lean`, `CorrelationGrowth.lean`, `AffineMaps.lean`, `LineAverages.lean`, `LineRemoval.lean`,
    `RemovalBounds.lean`: **Sections 14.1 and 14.2** of the proof of Lemma 14.1. `TaoBSGBound`, `TaoBSG`
    (**Tao's noncommutative Balog–Szemerédi–Gowers theorem**, (ii) ⟹ (iv) of his Theorem 5.4 for finite
    sets in a group, with the losses written `CK^C`; a hypothesis), `approx_insert_one`, `pow_subset_of_sq`,
    `card_pow_le_of_sq` (`H^n ⊆ Y^(n−1)H`); `cor` (`⟨gu, w⟩ = ∑_x u(x)w(gx)` for a finite group acting on
    a finite set), `sum_pairs_cor`, `sum_cor_sq_le`, `cor_le`, `cor_inv`, `card_corPairs` (**one step of
    the growth argument**), `card_pairs_le_of_mem`, `exists_small_ratio`, `nthr`, `levThr`, `levSet` (the
    thresholds and the level sets), `card_levSet_ge`, `approxGroup_of_cor` (**the growth argument with
    Tao's theorem**); `AffMap` (the maps `z ↦ sz + t`, `s ≠ 0`, of a field, a group acting on it),
    `AffMap.eq_of_two_points`, `affPi_eq_of_two_points`, `sum_maps_le`, `sq_weight_le`, `card_level_le`,
    `card_corSet_le` (**the size of the sets of strongly correlated maps**, at most `2‖a‖₁⁴/θ²`); `tconv`
    (weighted translates), `lineK`, `line`, `lines` (the directions `𝔽_p e`), `avgL` (`E_V`),
    `sum_avgL_mul`, `avgL_avgL`, `avgL_avgL_le`, `sum_sq_avgL_avgL_le` (`‖E_VE_Wa‖² ≤ rX²/P`); `dlt`, `remW`,
    `remKer`, `removeAt` (`f = removeAt 𝒱 univ a`), `remNorm` (`N = ∏_i (1 + |𝒱_i|)`),
    `sum_sq_tconv_remW_le`, `sum_sq_removeAt_univ_le`, `sum_sq_avgL_removeAt_le`,
    `sum_sq_avgL_removeAt_sel_le` (**(14.3)**), `corrBounds_abs_removeAt` (the bounds (14.1) for `|f|`),
    `card_mul_le_of_sel'` (**the number of chosen directions**), `affPair`, `sum_corr_translate`,
    `sum_prod_mul_corr`, `sum_powerset_corr_le`, `corr_removeAt_ge` (**(14.4)**), `selDirs`,
    `removal_of_selection` (**Section 14.1** for `𝒱_i = {V : ‖E_Va‖² ≥ θ}`).
  - `Translations.lean`, `FieldGrowth.lean`, `PureTranslations.lean`: **Section 14.3** of the proof of
    Lemma 14.1, with no hypothesis. `transl`, `tvec`, `slopeVec`, `translSubgroup` (the translations of
    `∏_i Aff(F_i)`), `conj_transl`, `commutator_eq_transl` (**translations and commutators**),
    `exists_transl_cover`, `card_tvec_pow_le` (**the covering**: `H^k ∩ N ⊆ n(H² ∩ N)` with
    `|n| ≤ |Y|^(k−1)`), `AffMap.card_fiber_le_slopes`, `card_fiber_le_of_comm` (**the count outside `I`**),
    `bexpr` (the vectors of cost `c`), `slopeVec_mem_bexpr`, `card_le_of_bexpr` (**in place of (14.6)**);
    `qset`, `stepSet`, `quotSet`, `QuotClosed`, `card_stepSet_of_not_quotClosed`, `card_stepSet_mul_le`,
    `growIter`, `exists_subfield_of_growth`, `natCast_mem_of_closed`, `card_sq_le_of_not_mem_line`
    (**the growth fact in finite fields and the prime field**); `bval`, `growCost`, `slopeSet`,
    `exists_closed_bval` (**growth at a coordinate**), `exists_sep_of_char`, `exists_sep_of_slopes`
    (**separation of coordinates**), `exists_pure_transl_of_sep`, `card_mul_pure_le`, `exists_pure_transl`
    (**translations purely at one coordinate, and the slopes in the prime field**), `largeCoords`,
    `pureCost`, `exists_pure_transl_all` (**Section 14.3 as Section 14.4 uses it**).
  - `FreeAction.lean`, `CosetCount.lean`, `ZeroLineSums.lean`, `CountFromGroup.lean`: **Section 14.4** of
    the proof of Lemma 14.1, with no hypothesis, in physical space (no Fourier analysis).
    `sum_sq_nonvertical_le`, `sum_sq_line_pairs_le`, `dirSet`, `sclSet`, `card_dirSet`, `free_action`
    (**the free action**: for `M` with zero sums on the lines `s + 𝔽_(p_i)e_i` in its first variable,
    `∑_σ ∑_t (∑_s M(s, σs + t))² ≤ |V| ∑ M²`); `slopeKey`, `heavy_bound`, `light_bound`, `exc_bound`,
    `card_sq_mul_le_pairs`, `sum_sq_cor_ge`, `count_cosets` (**the count on the cosets of `V`**);
    `starDirs`, `removeAt_starDirs_line_sum`, `sum_sq_sub_removeAt_starDirs_le` (**the function `f*`**: zero
    line sums, and its cost), `cor_ge_of_sub`, `corrBounds_abs_removeAt'`; `card_key_fiber_le`,
    `count_of_approxGroup` (**Sections 14.3 and 14.4 together**:
    `(θ/2)⁴|B|³ ≤ 72L²(|Y|^(4cm)|H|)²(⌊P_τ⌋ + |Y|³)^m(4^mΦ)²Φ(rX)²`).
  - `AffineCorrCount.lean`, `AffineCorrProof.lean`: **the assembly of Lemma 14.1**. `pairMap`,
    `cor_pairMap` (a pair array as a map of `∏_i Aff(F_i)`), `exists_removed` (**Section 14.1** with
    `P = Q^D`, the loss `Q` and `η ≥ 1/Q`), `exists_approx_group` (**Section 14.2 and (14.5)** from
    `TaoBSGBound`), `count_bound`, `card_lt_of_exponents` (**Lemma 14.1 with explicit exponents**: fewer
    than `rQ^B` maps when 11 linear inequalities hold), `affCorr_exponents` (one choice of the exponents),
    `affineCorrelations_of_taoBSG` (**Lemma 14.1 from Tao's theorem**: `κ = 1/D`, `P₀ = Q₀^D`),
    `smallDifferenceSets_of_tao` (**Proposition 18.1** from `NormalizedSet`, `StevensDeZeeuw`,
    `MurphyEtAl`, `TaoBSG` and `JointTest`).
  - `PreservedLines.lean`, `Collision.lean`: **Sections 12.2 and 12.3** of the proof of the joint test
    (12.1), as abstract statements about vectors of first residues in products of fields, with the
    probabilities written as counts over a finite set of comparisons. `twistHom` (the action of
    `(w, w⁻¹)` on a pair of residues), `prime_le_card`, `card_sup_twist` (**a line is preserved only by
    `±1`**), `count_pm_le`, `exists_good_unit` (**the choice of `s`**), `atom_bound_of_unit`,
    `atom_bound` (**(12.4)** from (12.3) for `B` and for `B + sB`); `restrTo` (the projection `π_I`),
    `card_fiber_mul_card_image_le` (the fiber bound of (11.6)), `prod_le_of_support` ((12.5) from
    (12.4)), `collision_lower`, `collision_upper`, `collision_bound` (**the collision argument**:
    `q_J ≤ 8^b K¹³ |E|`).
  - `PopularSums.lean`, `ProjectedSums.lean`: **the additive combinatorics of the joint test**
    (Sections 11.4, 11.5 and (12.2)) in abelian groups. `card_mul_le_of_fibers`,
    `card_sub_mul_le_of_partners`, `card_add_mul_le_of_triples` (the popular sums),
    `card_nsmul_sub_nsmul_le_pow` and `exists_cover_of_card_sub_le` ((5.2) and (5.1) from Mathlib),
    `card_sub_le_of_add` (`|X − Y| ≤ K⁴|X|`), `sq_sum_le_card_support_mul`, `sq_sum_pairs_le`;
    `card_image_mul_card_fiber_le`, `card_fiber_mul_card_image_sub_le` (the fiber bound (11.6)),
    `card_image_mul_card_le` (comparability), `card_parents_mul_children_le` (**(12.2)**),
    `card_sub_mul_le_of_common` (the triangle estimate for (11.7)), `sum_sum_card_inter`,
    `exists_ref_of_sets` (**the choice of `g₀`**).
  - `PartIncidences.lean`, `CellPartition.lean`, `ChildEstimate.lean`: **estimates (2.9) and (11.3)**
    (Sections 2.4 and 11.3), from the point-line theorem (`SpatialBound`, `exists_spatial_bound`) and the
    bound of Guth and Katz (`guthKatz`) of the Lean proof of Assertion A. `heightFlip`,
    `matchLine_plane_target`, `planeCap_targets` (**the plane bound by the targets**), `through_pairs`,
    `le_of_incidence`, `card_rich_rotations_le`, `sum_sq_le_of_tail3`, `sum_sq_part_le` (**one part**);
    `card_cellPairs_le`, `sum_sqrt_cells_le`, `sum_sq_translations_le`, `sum_sq_part_le_log`,
    `sum_parts_le`, `sum_products_le`, `sum_small_le`, `sq_big_le`, `cell_final_arith`,
    `sum_sq_counted_le` (**(2.9)**, with `C₀ = 576C² + 1 + 20C_G + 3456C³ + 96C` and the factor `b⁴`),
    `cellPartition` (one absolute constant); `sideMatches`, `card_part_le_of_child`,
    `card_tgt_image_le_one`, `card_src_image_le_one`, `card_part_image_le_one`, `sum_sq_child_le`,
    `childEstimate` (**(11.3)**, which is (2.9) with `b = 1`), `sum_mul_le_of_sum_sq_le`.
  - `DepthClasses.lean`: **parents, children and parts** (Sections 11.1 and 11.3) for points of a field
    with finitely many valuations. `depthBound`, `depthSubgroup`, `val_mul_le_depth_succ` (depths),
    `SameDepth`, `depthClass`, `classRep` (parents), `sameDepth_map_iff` (**the partial bijection**),
    `partLabel` (the parts, the digit vector without a uniformizer), `partLabel_eq_of_match` (**one part
    per parent pair**), `sameDepth_succ_of_partLabel_eq`, `card_part_le_depth` (**fixing the target
    point**), `childEstimate_depths` (**(11.3) for points of a field**), `comparisonEstimate_depths`
    (the comparisons as (12.3) uses them), `ncoord_direct`, `val_dslope` (direct motions between 2
    normalizations in a number field).
  - `LopsidedMatches.lean`, `ComparingMasses.lean`: **the comparison of masses (11.2)** (Section 11.2, with
    (5.4) and (5.5) of Section 5.2 for labels), from the bound of Guth and Katz (`guthKatz`) of the Lean proof
    of Assertion A. `labelPop` (populations), `LabelBij` (the partial bijection), `Lopsided`, `repLop`,
    `singBig`, `sum_lopsided_rep_le` (**(5.4)–(5.5) for labels**, on arbitrary sides), `card_singBig_le`
    (the singletons); `badSegs`, `MedianOf`, `MassIn`, `lopsided_or_of_bad` (**a bad segment gives a
    lopsided match**), `median_comparison` (**the halves**), `card_cmp_bad_pair_le`, `card_midCmp_bad_le`
    (the comparisons of bad segments), `eventually_masses_arith`, `massesComparable` (**(11.2)** at `S = L`,
    for every system of labels in partial bijection).
  - `DepthChoice.lean`, `DepthLabels.lean`: **the choice of depths (11.4) and the joint depth** (Section 11.3),
    from (11.2). `medHi`, `MedGe`, `medianOf_medHi`, `le_medHi` (medians), `exists_step` (the last depth),
    `med_le_of_alphabet` (**the step of setting 1**), `card_small_joint_le` (**the joint median**),
    `card_image_ge_of_upper` (the projections), `natCard_resFld` (the residue field has `N𝔭` elements),
    `card_children_le` (**the alphabet bound**), `eventually_sameDepth_eq` (single points at large depths),
    `dlab`, `labelBij_dlab_motK` (depth labels in partial bijection under every comparison),
    `eventually_depth_arith`, `depthChoice` (**(11.4)**, the joint median at least `e^(−10bH)n` and (11.2) at
    the joint depth, at `S = L`, `H = L^(1/200)`, both coordinates at every place of the list).
  - `LabelSums.lean`, `RestrictedMatches.lean`, `UnpopularSums.lean`: **the restrictions and the unpopular
    sums** (Section 11.4), from (5.4)–(5.5). `jlab`, `jlab_eq_iff_dlab`, `labelBij_jlab` (labels as elements of
    the quotients at the depths), `jlab_add_eq_pairSum` (**the label sum** `ℓx + ℓy` read off any match of the
    swapped motion); `rstMatch`, `motWt`, `Restricted`, `card_unrestricted_le` (**the restrictions and their
    cost**), `sum_rst_le_of_restricted` (**(11.5)**), `card_rst_image_ge` (the number of label pairs);
    `repCount`, `card_unpop_fiber_le` (the comparisons at one motion with an unpopular sum: at most
    `k_g²/T³⁵`), `card_cmp_unpop_pair_le` (**one pair of rectangles**: 3 times the cost plus `Γ/T³⁵`).
  - `PopularLabels.lean`, `LabelExtraction.lean`: **Proposition 11.1** at `S = L` (the end of Section 11.4),
    from the files above, (5.1)–(5.2) and the rectangle bound. `unpopSegs`, `keepFst`, `keepSnd`, `popSums`,
    `card_sub_kept_le`, `card_add_kept_le` (popular partners and popular triples), `AddExtraction` (the
    conclusions of (11.1): `1 − δ` of each side, populations within `T⁴` of `v`, `|X − X|`, `|X + Y|`,
    `|X − Y| ≤ 81T¹³³²|X|`, `|Y − Y| ≤ 81T¹³³²|Y|`), `addExtraction_keep` (**one rectangle**),
    `card_cmp_unpop_jlab_le`, `card_cmp_unpopSegs_le` (the comparisons of unpopular segments of 2 normalized
    rectangles), `card_image_jlab_proj` (the projections), `labelExtraction` (**Proposition 11.1**: outside
    rectangles of area `2L^(−3/200)n²`, every rectangle of area at least `L^(−C−3)n²` has depths, a median
    `v ≥ e^(−20|J|H)n` and the conclusions of (11.1) at `δ = 24L^(−1/200)`, with projections of size at least
    `e^(3H)`).
  - `ReferenceMotion.lean`, `ReferencePair.lean`: **the second part of Section 11.5** at `S = L`, from (11.1),
    the restrictions, (5.1)–(5.2) and the rectangle bound. `dmul`, `labQ_motion`, `jlab_motion`, `coarsen` (a
    motion maps labels by `w ↦ G_g w + τ_g`, `G_g` the diagonal multiplication by units), `card_sub_images_mul_le`
    (**the triangle estimate through a common part**), `card_mul_card_image_le_of_subset` (the fiber bound),
    `card_image_jlab_le_of_rst` (**comparability** at any smaller depths from a restricted first match),
    `exists_refMotion` (**one pair of rectangles**: `q₀` and the family `M`, at least `1/(2T²⁵)` of the
    comparisons, with **(11.7)** `|X − sX| ≤ 13122T²⁶⁸⁹|X|`), `card_matchSet_rev`, `rev_mem_midCmp` (reversal),
    `card_cmp_unrestricted_jlab_le` (the cost of a restriction), `refPair` (**all rectangles**: for subsets of
    total area at least `L^(−1/250)n²`, two rectangles, `q₀` and at least `n³L^(−2C−25D)` comparisons in the
    middle range with (11.7), and the label sets of the two first sides comparable within `81T¹³⁴⁴`).
  - `CosetProgressions.lean`, `LongDirections.lean`, `DigitMaps.lean`: **Sections 12.1 and 12.2, first
    part**. `SandersAb`, `SandersGroups` (Theorem 1.1 of Sanders in every abelian group, with a finite
    subgroup `H`; the one hypothesis on Sanders), `sanders_of_sandersGroups` (it gives `Sanders`, the form in
    `ℂ` used since `DoublingProgression.lean`), `exists_cosetProg_of_doubling` (**(5.3) in a group**),
    `card_image_le_of_short` (a coordinate without long directions has at most `|A|(4M_ℓ + 1)^r` values),
    `cov_add`, `cov_neg`, `cov_sub`, `card_image_le_of_cov` (the projected sum bound of Section 11.5),
    `card_parents_mul_children_le_of_cov` (**(12.2)**: parents times children at parent zero at most
    `|F|K^(m+n)|π₊X|`), `Vanish`, `qdigit`, `parentDepth`, `parentDepth_lt`, `exists_not_vanish` (**digits and
    parent depths**), `dirSpace`, `exists_dirSpace_fst_ne_zero`, `exists_dirSpace_snd_ne_zero` (**the spaces
    `V_i`**, both projections nonzero), `exists_attained`, `card_children_ge`, `card_children_twist_ge` (**the
    product is attained at zero parents**, by the Chinese remainder theorem: at least `∏|V_i|` children of
    `Z₀`, and `∏|V_i + s_iV_i|` of `Z₀ + sZ₀`).
  - `LightParents.lean`, `AtomCounts.lean`, `SandersDirections.lean`, `RectangleData.lean`, `AtomBound.lean`,
    `FirstResidues.lean`, `PairClasses.lean`, `JointTestProof.lean`: **Sections 12.1 to 12.3, the rest**, and
    **Proposition 12.1**, the joint test (12.1), from the theorem of Sanders alone. `keepPar`,
    `card_sdiff_keepPar_le`, `card_child_mul_le` (**light parents** omitted, the loss and the child fraction
    from the fiber bound (11.6)), `card_atom_le` (**(12.3)**: comparisons with the same first residues of the
    multipliers on a sublist number at most `C₁n³(L√λ + K₀^(−1/4))`, by (11.3) on both sides),
    `card_par_mul_children_dsum_le`, `card_par_mul_children_twist_le`, `exists_dirSpaces`, `rect_data` (**the
    directions of one rectangle** from Sanders's theorem, the kept sets of every sublist and their child
    fractions, with (12.2) for `2(X − X)` and `2(X − X) + s·2(X − X)`), `motSlope_mul`, `card_watom_le`,
    `watoms_le` (**the atom bound (12.4)** for the family `M`), `resEmb`, `fres`, `sres`,
    `motSlope_eq_ratio`, `card_image_piLab1_eq` (**first residues** as labels at depth 1, and (12.5)),
    `pair_class_le`, `pair_final` (**the end of Section 12.3** for the pair of rectangles: every joint class
    at first residues has at most `nΛ₀^627162/q_J` points, `Λ₀ = L^W`), `JointArith`,
    `eventually_jointArith` (the conditions on `n`), `jointTest_of_sanders` (**`JointTest` from
    `SandersGroups`**, with `C₀(C) = 627162 W`, `W = 2C + 25D + E + 10`, `D = 8(C + 1)`, `E = 5328D + 1`),
    `smallDifferenceSets_of_sanders` (**Proposition 18.1** from `NormalizedSet`, `StevensDeZeeuw`,
    `MurphyEtAl`, `TaoBSG` and `SandersGroups`). The test in large characteristic of Proposition 12.1
    (setting 2 of Section 11.1), which Section 13.1 uses, is not here.
  - `Chain.lean`: `erdos_fishburn_strong_large_k_of_BC`, the strong Erdős-Fishburn conjecture for large
    `k` from `Asm5.Remaining5` (classical literature), `PartI.BernaysTheorem`, `PriceBCore (9/10)` and
    `PriceP3 δ₀`. These 4 statements are what a machine-checked proof on the route of Theorem C still
    has to supply. `erdos_fishburn_strong_large_k_of_assertions` is the same with `PriceP1` as a fifth
    hypothesis; it is proved since 31 December 2026 (`price_P1`). `priceHypothesis_of_BC`,
    `theoremC_of_BC`, `corollaryE_of_BC` (the Price hypothesis, Theorem C and Corollary E for
    `ϑ > c_△/(0.9 c_□)` from the same statements). On the route through Goel's structure theorem:
    `goelHypothesis_of_BC` (Goel's Theorem 6.1 from `PriceBCore (9/10)` and `Prop45 C` for every
    `C ≥ 1`), `theoremD_of_BC` (Theorem D, with `Asm5.Remaining5`), `corollaryE_full_of_BC`
    (Corollary E for every `ϑ > c_△/c_□`, with Bernays's theorem as well). `exists_priceP3_of_prop45`:
    `Prop45 1` gives `PriceP3 δ₀` for some `δ₀ > 0`, so Goel's Proposition 4.5 is the only form of
    Assertion C that is needed.
  - `AssertionBAudit.lean` (beside `GoelAudit.lean`, not part of the library) checks the axioms of all
    of these; its output is `AssertionBAudit.log`.

- `GoelEveryPoint.lean`, `goel_input_52`: Goel's Theorem 5.2 (every point of `P` lies in `K`, with
  denominator times height at most `J √(log 2n)`), proved in full; and the reduction of the projection
  data to the tail bounds of his Theorem 5.6.
- `GoelEveryPoint.lean`, `goel_input_56`: the two single-field dyadic bounds follow by
  definitional equality from `PlanarDistinctDistances.thm_5_6_tail`. The local
  field-membership premise is redundant. The proof of Theorem 5.6, with the Mertens estimates for
  prime ideals it needs, is Dave Goel's. This proves `goel_inputs_b`, and
  `goel_structure_of_inputA` gives Theorem 6.1 assuming only `GoelInputA`.

What is still assumed for the final theorems. Theorem D (`Asm5.theoremD_of_literature`) and
Corollary E, the Erdős-Fishburn statement for large `k`, now follow from

1. `GoelInputA`: Goel's Propositions 3.9 and 4.5, i.e. Price's Assertions B and C with fixed constants.
   The first follows from `PriceBCore (9/10)`, so `theoremD_of_BC` and `corollaryE_full_of_BC`
   (`AssertionB/Chain.lean`) have that and `Prop45 C` for `C ≥ 1` in place of `GoelInputA`.
   Since 2 January 2027 both are proved in Lean 4.35.0 from Price's own Lean library extended to every ratio
   bound ([`../price-library/every-ratio/`](../price-library/every-ratio)): `PriceB (9/10)`, which gives
   the first through `goelInputA_of_priceB`, and Goel's `Prop45 C` for every `C`. `audit_theoremD_every_ratio`
   and `audit_corollaryE_every_ratio` in `GoelAudit.lean` take exactly those two statements as hypotheses, and
   so do `audit_theoremD_full_every_ratio`, `audit_corollaryE_full_every_ratio` and
   `audit_spectrum_every_ratio` there, for all the statements of Theorem D, of Corollary E and of the
   spectrum theorem.
   Later on 2 January 2027 that library, ported to Lean 4.37.1, became a package of this project, and
   `PriceLibrary.goelInputA` proves `GoelInputA` here; so `PriceLibrary.theoremD` and
   `PriceLibrary.corollaryE` assume only item 2. `goel_inputs_a` keeps its `sorry`, because files that
   `PriceLibrary` imports import `GoelBridge.lean`;
2. the classical literature list `Asm5.Remaining5` (see `LITERATURE-CHECK.md`), and for
   Corollary E also `PartI.BernaysTheorem`.

`GoelAudit.lean` states both deductions (`audit_theoremD`, `audit_corollaryE`), and since 2 January 2027 also
their forms with `PriceB (9/10)` and `Prop45 C` for every `C` in place of `GoelInputA`
(`audit_theoremD_every_ratio`, `audit_corollaryE_every_ratio`), and checks their
axioms; its output is `GoelAudit.log`. The list in item 2 holds 28 different classical statements, and each of them
was compared with its source (`LITERATURE-CHECK.md`); until 2 January 2027 it held two more, which are now proved
from the others (see the last section of this file). Until 2 January 2027 it also held the fundamental lemma of
the sieve as printed in Iwaniec–Kowalski (Lemma 6.3), which is false in part of its range, so that the list was
inconsistent; a corrected lemma, proved in Lean, has replaced it (see the last section of this file). The table
below lists the older closed statements with
`sorry`; for its two PAPER rows the later rounds (below) give proofs from the literature list.

Theorems whose proof is `sorry` in the files of Part I, with a tag:

| statement | file | tag |
|---|---|---|
| `goel_inputs_a` | GoelBridge.lean | PRICE/GOEL: Propositions 3.9 and 4.5 of Goel, i.e. Price's Assertions B and C with fixed constants. Since 2 January 2027 both are proved in Lean 4.35.0 from Price's own Lean library extended to every ratio bound, in [`../price-library/every-ratio/`](../price-library/every-ratio): `PriceB (9/10)`, copied word for word, and Goel's `Prop45 C` for every `C`, from which `goelInputA_of_priceB` gives this statement. Since the same day this statement is also proved in this project, as `PriceLibrary.goelInputA`, from that library ported to Lean 4.37.1; the `sorry` stays here because files that `PriceLibrary` imports import this one |
| `price_P2_P3` | Price.lean | PRICE: Assertions B and C of Hexagon 2612.03581v1 as read in Hypothesis `qr:hyp:P`. Assertion A, `price_P1`, was in this row until 31 December 2026 and is now proved. Since 1 January 2027 this statement, copied word for word, is proved in Lean 4.35.0 from Price's own Lean library in [`../price-library/`](../price-library). Since 2 January 2027 it is also proved in this project, as `PriceLibrary.price_P2_P3`, from that library extended to every ratio bound and ported to Lean 4.37.1; the `sorry` stays here because files that `PriceLibrary` imports import this one |
| `paper_dense_subsets_and_gap`, `paper_dense_subsets_general` | Inputs.lean, Price.lean | PAPER: Theorems A and B (Parts II to IV); superseded by `Asm5.inputs_of_literature` |
| `paper_exact_k_construction` | Inputs.lean | PAPER: Lemma `qr:lem:exactk`; superseded by `PartI.exactKConstruction_of_bernays` |

`goel_structure_theorem` (GoelEveryPoint.lean) uses the remaining placeholder `goel_inputs_a`.

`price_P1` is a theorem since 31 December 2026. ChatGPT's Lean project PriceEntropy24 proves Price's
Assertion A, and its theorem `PriceEntropy.normalized_degree` is `PriceP1` in another vocabulary:
`Subfield.closure (Set.range z)` for the field and `segmentLengths` for the distances. On 30 December
the project was replayed here in full on its own toolchain, Lean 4.36.0: all 902 files build, the final
theorems depend on `propext`, `Classical.choice` and `Quot.sound` only, and two independent kernels
accept them
([report](../../requests-for-astra/2026-12-30-reply/replay/REPLAY.md)). The same day Astra sent a port
to Lean 4.37.1, the toolchain of this project, with an extension to sets with at most
`n / (log 2n)^(9/20)` distances, and both replay in full as well
([report](../../requests-for-astra/2026-12-30-reply-2/replay/REPLAY.md)). On 31 December the port and
the extension were published in this repository, in [`../assertion-a/`](../assertion-a), by Alon's
decision, and this project depends on the extension. `AssertionA.lean` makes the change of vocabulary,
which is that of `ReplayA/Bridge.lean` of the first report, and `price_P1` is no longer a `sorry`.

`theoremD`, `erdos_fishburn_strong_large_k` and `theoremC` are the final statements; they depend
on the `sorry`s above and on nothing else. The numerical facts `0 < c_△ < c_□ < 1.066` are proved in
Lean (`Constants.lean`); they are no longer part of the `Gap` input.

## Part II (started 19 December)

`ArithmeticRigidity/PartII/`: the formalization of Part II of the paper, in progress.

- `Reduction.lean`: the Main Theorem of Part II stated for `ℤ[i]` and `ℤ[ω]`; proved: it implies the
  `DenseSubsetBound` instances at `ℚ(i)` and `ℚ(ω)` (`denseSubsetBound_at_Qi_Qω`), the boxes of these
  fields are the lattice discs, and the elementary facts of Section 2. `ds:lem:red`, `ds:lem:HR` stated.
- `NormKneser.lean`, `NormKneserAux.lean`, `Equality.lean`: Section 3, complete: local counts of norms
  modulo `p^K`, the norm Kneser inequality `thm_NK`, `cor_NK`, all equality cases. The archimedean
  inequality is proved from Brunn-Minkowski in the plane (`lem_Linf_of_BM`), which is the one `sorry`.
- `Classical.lean`: the classical theorems used, as `Prop` hypotheses (Landau, Prachar, Delange,
  Hecke-Mertens in ray classes, lattice points in classes). Nothing there is proved.
- `LocalGlobal.lean`: Section 4 for `ℤ[i]`. Proved: CRT identification, local conditions, `lem_units`,
  `lem_Tboundary`, `thm_P_ge`, Theorem P's asymptotic from Landau, and part (a) of the local-global
  theorem in full (`thm_LG_a`, no `sorry`), with two of the six examples. The direct statements of
  (b), (c), (d) and the two corollaries of Theorem P stay `sorry` there; see the next file.
- `LocalGlobalAnalytic.lean`: the analytic parts as deductions from the classical hypotheses:
  `thm_LG_b_of`, `thm_LG_c_of`, `thm_LG_d_of`, `thm_P_lower_of`, `thm_P_ratio_of`. Proved in full:
  (d) from (a), (c) and "non-typical norms have density 0" (`thm_LG_d_of_bc`); (b) from the
  Halberstam-Richert lemma and `SplitPrimesMertens m` (`thm_LG_b_of_mertens`); both corollaries of
  Theorem P from (d). Three `sorry`s: `splitPrimesMertens_of_hecke`, `Modulus.nuClass_coprime`
  (our constant equals Prachar's on classes prime to `m`), `Modulus.LGc_of_coprime` (reduction of a
  general class to a coprime one).
- `FibreSums.lean`, `Fibres.lean`: Sections 5 and 6, statements only (Theorem E, Proposition F, ...).
- `MainProof.lean`, `MainProofAux.lean`: Section 7. `mainTheoremGauss_of_sections` deduces the Main
  Theorem for `ℤ[i]` from Theorem E, Propositions F and N, Lemma T, the fibre properties, the
  reduction lemma and Landau's theorem. Proved: weak compactness (`step0_compact`, by Prokhorov),
  the support and density of the limit, `step0_star`, the smoothing lemmas `step1_Hk_props` and
  `step1_Hk_tendsto`, `step2_muhat`. Two `sorry`s: `step0_le` (a weak limit is at most Haar measure)
  and `step1_transfer`; both need `[Ô : MÔ] = M²` and lattice-point counts in boxes.

State after round five (19 December, 20:20 UTC), which supersedes the per-file notes above where they
differ. `Final.lean` has the headline:

```lean
theorem mainTheoremGauss_final
    (hR : FibreSums.LemmaR) (hF : Fibres.PropositionF)
    (hL : Classical.LandauTheorem) (hP : Classical.PracharTheorem)
    (hH : Classical.HeckeMertensRayClasses)
    (hHRI : HRProof.HalberstamRichertInequality) (hM : HRProof.MertensOneModFour) :
    MainTheoremGauss
```

with `#print axioms` giving only `propext`, `Classical.choice`, `Quot.sound`. So the Main Theorem of
Part II for `ℤ[i]` (constant `c_□`) is machine-checked from: two results of the paper not yet
formalized, Lemma R (`ds:lem:R`, the sieve estimate of Section 5) and Proposition F (`ds:prop:F`,
which rests on Hecke's equidistribution theorem); and five classical statements (Landau; Prachar;
Mertens for ray classes of `ℚ(i)`, lower bound; Mertens for primes `≡ 1 mod 4`, upper bound; the
Halberstam-Richert inequality in the form of Hall-Tenenbaum, *Divisors*, Theorem 01). The classical
statements are transcribed from the paper's quotations and were not compared with the books.

New files of rounds four and five, none with a `sorry`:
- `MainProofCounting.lean`: `[Ô : MÔ] = M²`, box counts, Riemann sums; Section 7 is complete.
- `LocalGlobalHecke.lean`, `LocalDensity.lean`, `GaussDensity.lean`, `LocalDensityScale.lean`: parts
  (b), (c), (d) of the local-global theorem and the corollaries of Theorem P, from the classical
  hypotheses.
- `FibresProofs.lean`: fibre properties (a) to (d); Proposition N and Lemma T modulo bridges.
- `Assembly.lean`: the bridges (`nuHat` against `nuClass`, the adelic norm Kneser inequality from
  the level-wise one) and `mainTheoremGauss_assembled`.
- `FibreSumsProofs.lean`: Section 5 except Lemma R: window lemma, majorant, Cauchy-Schwarz
  inequality, `ds:eq:EV`, Lemma X, and Theorem E from Lemma R.
- `ReductionProofs.lean`: the reduction lemma `ds:lem:red` in full; Lemma `ds:lem:HR` from the
  Halberstam-Richert inequality, Mertens and Landau.
- `BrunnMinkowski.lean`: Brunn-Minkowski for compact sets in the plane, proved from scratch
  (Hadwiger-Ohmann); Mathlib has neither it nor Prekopa-Leindler.

The `sorry`s still present in `Reduction.lean`, `NormKneser.lean`, `LocalGlobal.lean`,
`FibreSums.lean`, `Fibres.lean` are the older direct statements; all of them except `lem_R`,
`prop_F`, four examples of Section 4 and the `ℤ[ω]` main theorem are now proved in the files above
(under the classical hypotheses where those apply). Not started: Section 8 (`ℤ[ω]`), Parts III, IV.

Round six (19 December, 21:00 UTC). `LemmaRProof.lean` (no `sorry`) reduces Lemma R to the
fundamental lemma of the sieve, Mertens' product formula, the decay of the Bessel-type integral, and
two sieve-free exponential-sum steps of the paper (`TypeIBound`, `SmallTypeI`); everything in the
proof that involves the sieve is checked. `PropFProof.lean` (no `sorry`) reduces Proposition F to
Hecke's equidistribution theorem, the prime ideal theorem for `ℚ(i)`, and the deterministic Steps
1, 2, 5, 6 of its proof (`FibreFourier`). `Final.mainTheoremGauss_classical` combines them: the
Main Theorem for `ℤ[i]` from ten classical statements and those three unformalized steps, with
axioms `propext`, `Classical.choice`, `Quot.sound` only. The classical statements are transcribed
from the paper's quotations or written from memory; none was compared with the source books.

Round seven (19 December, 22:30 UTC). The whole project is about 52,000 lines and `lake build`
passes.

- **`ℤ[i]` is complete relative to the literature.** `Final.mainTheoremGauss_of_literature` proves
  `MainTheoremGauss` from ten classical statements and nothing else (axioms `propext`,
  `Classical.choice`, `Quot.sound`). New: `LemmaRTypeI.lean`, `LemmaRCoset.lean` (the two
  exponential-sum estimates of Lemma R), `PropFFourier.lean`, `PropFHaar.lean` (Steps 1, 2, 5, 6 of
  Proposition F, with an explicit Hilbert 90 in `𝒪_p`).
- **Part I** (`PartI/`): `exactKConstruction_of_bernays` (Lemma `qr:lem:exactk`; it needs Bernays's
  theorem as a classical input, so the `sorry` `paper_exact_k_construction` in `Inputs.lean` is
  superseded), the paper's own Steps 1 to 5 of that lemma (`ExactKPaper.lean`), the remaining
  statements of Theorem D (`TheoremDFull.lean`: spectrum, sharpness of `c_□`, both bounds for the
  minimum number of distances) and all of Corollary E (`CorollaryEFull.lean`: (i), (ii), (iii), the
  form on Hypothesis P, sharpness of the proportion), as deductions from Goel's or Price's
  hypothesis, Theorems A and B, Landau and Bernays. Not formalized: the field `K(P)` and its
  identification with the field of Goel's box.
- **`ℤ[ω]`** (`PartII/Eis/`, 16 files, 12,100 lines, no `sorry`): Sections 2 to 6 ported except
  the proofs of Lemma R and Proposition F; see `Eis/Plan.lean`. Section 7 (`MainProofCounting`,
  `MainProof`, `Assembly`, `Final`), Lemma R and Proposition F remain.

Round eight (19 December, 23:30 UTC). **Start with `ArithmeticRigidity/Summary.lean`.**

- `mainTheoremEisenstein_of_literature` and `mainTheoremGauss_of_literature`: the Main Theorem of
  Part II for `ℤ[ω]` (constant `c_△`) and for `ℤ[i]` (constant `c_□`), each from ten classical
  statements (structures `CommonLiterature`, `EisLiterature`, `GaussLiterature`) and nothing else
  (nine since 2 January 2027, when the sieve lemma left the list; see the last section of this file).
  New for `ℤ[ω]`: `Eis/MainProofCounting.lean`, `Eis/MainProof.lean`, `Eis/Assembly.lean`,
  `Eis/Final.lean` (Section 7), `Eis/LemmaR*.lean` (six files), `Eis/PropF*.lean` (three files).
- `inputs_of_literature_and_other_fields`: the inputs of the rigidity theorems of Part I
  (`DenseSubsetBound`, `DenseSubsetBoundGeneral`, `Gap`) follow from the classical statements and
  the one remaining statement of the paper, `OtherFields`: `MS*(K, κ')` for all `κ' < 1.066` and
  all fields other than `ℚ(i)`, `ℚ(ω)`. This is Parts III and IV, which are not formalized;
  `PARTS-III-IV-PLAN.md` has the dependency analysis and an effort estimate (four to seven times
  Part II). `PartIII/Statements.lean` defines the paper's `κ_K` and states the needed theorems;
  `PartIII/Quadratic.lean` proves the reduction for the two quadratic fields.
- `lakefile.toml` sets `allowNonModules = true`: without it Lake logged one warning per import
  path and the build traces grew to 1 GB, which crashed `lake build`.

Each file has an ISSUES block recording modelling choices and points where the paper had to be
made precise.

## Round nine (20 December, 00:30 UTC): Parts III and IV, first packages

| File(s) | Content | State |
|---|---|---|
| `PartIII/ClassNumberForm.lean`, `GapCM.lean`, `EulerE.lean`, `GapCMQuadratic.lean`, `GapCMBridge.lean`, `UnitIndexCM.lean`, `GapCMCyclotomic.lean` | CM gap: `cmGap_of_four` | proved from 4 literature statements (`NonCM.ChevalleyAmbiguous`, `NonCM.XiMonotone`, `NonCM.DedekindZetaTwoLe`, `DedekindRamified`) |
| `PartIII/GapNonCM.lean`, `GapNonCMNumerics.lean`, `GapNonCMSignature.lean`, `GapNonCMUnits.lean` | non-CM gap: `NonCM.nonCMGap_of`, `nonCMGapWeak_of` | literature plus paper steps `RamificationBound`, `PackingRegulator`, `MinkowskiRegulator` as hypotheses |
| `PartIV/TwoSet.lean` and `TwoSet{Basic,Lorentz,PL,Radial,Complex,Sharp}.lean` | Theorem `nc:lem:twoset`, Proposition `nc:prop:geomean` | proved in full |
| `PartIV/Setting.lean`, `SettingAdelic.lean`, `SettingStatements.lean`, `SettingMain.lean`, `SettingGauss.lean` | general K/F setting, section statements, `ncMainAt_of_sections'`, `msstar_of_sections` | skeleton proved; the sections are hypotheses |

No `sorry` in these files. Use `PartII.BM.lem_Linf_proved`, not `PartII.NormKneser.lem_Linf_min`
(the latter still carries the old `sorry`).

## Round ten (20 December, 01:30 UTC): seven packages of Parts III and IV

| Files | Main theorems | Remaining hypotheses |
|---|---|---|
| `PartIII/Reg*.lean`, `GapAll.lean` | `gapOther`, `otherFields`, `inputs_of_literature` | (L) `ChevalleyAmbiguous`, `XiMonotone`, `DedekindZetaTwoLe`, `DedekindRamified`; and `NcMainAt K` for the main theorem |
| `PartIV/Arch*.lean` | `signatureAgrees`, `twoSetLorentzian`, `twoSetComplex`, `thm_NKinf_level`, `ncMainAt_of_sections''` | (P) `NKinfAdelicStep` |
| `PartIV/NKLevel*.lean` | `normKneserLevel_of_wild`, `normKneserLevel_of_two_unramified` | (L) `UnitNormsWild` |
| `PartIV/Geo*.lean` | `balancing`, `boxCount`, `fibreFinite`, `orbitCount`, `step0` | none |
| `PartIV/EQ*.lean` | `lemmaTStep`, `theoremEQ_of_literature`, `hasse_a` | (L) `EQLiterature`; (P) `Step1`, `Step2`, `LocalBridge` |
| `PartIV/Sieve*.lean` | `reductionLemma`, `countingBound`, `theoremE` | (L) `SplitMertens`, `WindowsExist`; (P) `LemmaRBalanced`, `FibreMajorant`, `LemmaX` |
| `PartIV/Fib*.lean` | `fibrePropsB`, `propositionN_final`, `propNStep`, `propositionF_of` | (P) `HaarOneNeZero`, `FibrePropsAFin`, `RegularAE`, `NormSetOpen`, `SigmaLocMap`, `PropFTypical`, `PropFExceptional` |

No `sorry` in these files. Project total 92,345 lines.

## Round eleven (20 December, 02:40 UTC)

New packages in `PartIV/`: `Lim*` (limit theorem, complete), `Wild*` (`NKLevel.normKneserLevel`,
complete), `Loc*` (local theory, complete), `Haar*` (complete), `LemG*`, `LemX*` (complete given
`SplitMertens`), `PF*`, `LemR*`, `EQS*`, `Adl*`, `Asm*`. Start with `PartIV/AsmSummary.lean`.
Remaining for `NcMainAt K`, as of this round: (L) `EQ.EQLiterature`, `Sieve.SplitMertens`,
`Sieve.WindowsExist`, `LemR.VLower`, `LemR.BlockMertens`; (P) `Adl.NormClassCount`,
`LemR.SplitPair`, `LemR.Dichotomy`, `LemR.CaseII`, `EQS.OneCell`, `EQS.IntegralB`,
`PF.WithinPattern`, `PF.PatternCount`, `PF.PatternAverage`. Project total 112,200 lines.

## Round twelve (20 December, 05:50 UTC)

New packages in `PartIV/`: `NCC*`, `Dich*`, `CaseII*`, `Mert*` (all complete: norm Kneser and
Lemma R have no hypotheses left), `Asm2*` (inventory in `Asm2Summary.lean`, to be updated),
`PFC*`, `PFW*`, `EQI*`, `EQO*`. Remaining for `NcMainAt K`: (L) `EQ.EQLiterature`,
`Mert.MertensK`, `Sieve.WindowsExist`, `PFC.ThickChar`, `PFW.HeckeThick`; (P) the fields of
`EQO.Chain`, `EQI.D1Form`, `EQI.PrimeSum`, `PFW.XiAvgStep`, `PFW.Unfold`, `PFW.Approx`,
`PFW.OrbitsOccur`. Project total 127,930 lines.

## Round thirteen (20 December, 06:50 UTC)

New packages in `PartIV/`: `Asm3*` (third assembly), `EQLat*` (namespace `EQL`), `EQE*`, `EQW*`,
`PFU*`, `PFX*`, `PFO*`, `Hecke*`. Status text: `PARTS-III-IV-STATUS.md` (it is the header of
`Asm3Summary.lean`, written before the other packages of the round; the list below is newer).
Remaining for `NcMainAt K` after this round: (L) `EQ.EQLiterature K`,
`Hecke.HeckeMertensWeak K.K`, `PFU.CompactAbelianSeparates`; (P) `EQO.LemChar`,
`EQL.NormIffEta`, `EQW.TildeExists`, `WeakDich`, `ChiSgn`, `SgnNe`, `WeakTrunc`, `TwistTrunc`,
`TailsZ`, `PFX.KapDense`. A fourth assembly that states this in one theorem is not written yet.
Project total 141,120 lines.

## Round fourteen (cut short by the usage limit; integrated 21 December, 02:30 UTC)

New in `PartIV/`: `Asm4*` (fourth assembly: `Asm4.ncMainAt_of_remaining`; the status text
`PARTS-III-IV-STATUS.md` is its header), `KDG*` (density of kappa from `KDG.LocalH90`), and
partial packages `EQX*`, `EQN*`, `EQC*`, `EQT*`, `KDL*` (see JOURNAL, Phase 36).
Remaining for `NcMainAt K`: (L) `EQ.EQLiterature K`, `Hecke.HeckeMertensWeak K.K`,
`PFU.CompactAbelianSeparates`; (P) `EQO.LemChar`, `EQL.NormIffEta` (converse direction),
`EQW.WeakDich`, `EQW.WeakTrunc`, `EQW.TwistTrunc`, `KDG.LocalH90`. `PartIVPaperSteps4` still
lists `tildeExists`, `chiSgn`, `sgnNe`, `tailsZ`, which are now theorems (`EQX.*`), and
`kapDense`, which follows from `KDG.LocalH90`. Project total 144,490 lines.

## Round fifteen (21 December, 03:25 UTC): Part IV has no open step of the paper

New in `PartIV/`: `EQCTriv`, `EQCInf`, `EQCMain`, `EQNIntegral`, `EQNMain`, `EQXDich`, `EQT*`,
`EQV*`, `KDLStruct`, `KDLUnit`, `KDLMain`, `Asm5Main`. Final statements:
`PartIV.Asm5.ncMainAt_of_literature`, `Asm5.inputs_of_literature` (Theorems A and B from
`Asm5.Remaining5`, literature only), `Asm5.theoremC_of_literature`, `Asm5.theoremD_of_literature`;
the other corollaries are in `Asm4Summary.lean` (apply them to `Asm5.remaining4 h`).
Remaining hypotheses are literature only: Part II and gap lists, and for each other field
`EQ.EQLiterature K`, `Hecke.HeckeMertensWeak K.K`, `PFU.CompactAbelianSeparates`; plus
Hypotheses P/G and Bernays' theorem. Project total 151,843 lines.

## Prachar's formula for `ℤ[ω]` proved (21 December 2026)

`PartII/Eis/PracharSqrt.lean`, `PracharEuler.lean`, `PracharSeries.lean`, `PracharAnalytic.lean`,
`PracharDelange.lean`, `PracharFinal.lean` (1,335 lines) prove
`PartII.Eis.pracharTheorem_of_delange : Classical.DelangeTauberianHalf → Eis.Classical.PracharTheorem`:
the density of the Loeschian numbers in every reduced residue class, for all moduli, from Delange's
Tauberian theorem and Mathlib's Dirichlet `L`-functions (continuation, pole of the trivial character,
non-vanishing on `Re s ≥ 1`). `PartIV/Asm6Prachar.lean` gives `EisLiterature6`, the list of classical
statements for `ℤ[ω]` with Delange's theorem in place of Prachar's formula, and
`EisLiterature6.toEisLiterature`. The `ℤ[i]` statement `Classical.PracharTheorem` is still a
hypothesis (checked against Iwaniec 1976); the same proof should carry over. Full build passes
(152,908 lines); axioms `propext`, `Classical.choice`, `Quot.sound`.

## The fundamental lemma of the sieve: false as printed, proved in a corrected form (2 January 2027)

Until 2 January 2027 the list of classical statements (`CommonLiterature` in `Summary.lean`) contained
`LemmaRProof.FundamentalLemma` in the form of Iwaniec and Kowalski, *Analytic Number Theory*, Lemma 6.3. The
comparison of every statement on the list with its source (`LITERATURE-CHECK.md`) found that this form is false.

- **What was false.** The book claims the estimate for all `z ≤ D`, where `D` is the level of the sieve. Near
  `z = D` it fails: for `κ = 1`, a large prime `q`, `z = D = 2q` and a density supported on the primes 2 and `q`,
  the sign conditions force the lower weights `−1` at 2 and at `q`, and the weight at `2q` is 0, so the lower sum
  is close to `−1/2` while `V(z)` tends to 0. `PartII/SieveLemmaAsPrinted.lean` states the printed lemma
  (`FundamentalLemmaAsPrinted`) and proves its negation (`not_fundamentalLemmaAsPrinted`). The sign condition
  of the book also fails at primes `n ≥ D`, which no application needs.
- **What replaced it.** `LemmaRProof.FundamentalLemma` now claims the sign conditions only for `n ∣ P(D)`, and the
  estimate only for `z ≥ 2` with `z^(9k + 10) ≤ D`, where `k = ⌈κ⌉`. `PartII/SieveFundamentalLemma.lean` proves it
  (`LemmaRProof.fundamentalLemma_proof`, about 840 lines, Mathlib only) with the weights of the beta sieve and the
  constant `C = e^(9k + 10)/(1 − e^(19/9)/9)`. The note
  [`../sieve-lemma/sieve-lemma.pdf`](../sieve-lemma/sieve-lemma.pdf) gives the counterexample and the proof in
  words. A published source with a correct range is Koukoulopoulos, *The Distribution of Prime Numbers*,
  Theorem 19.1.
- **What changed downstream.** Lemma R (`FibreSums.LemmaR`, `Eis.FibreSums.LemmaR`, and the weak forms in
  `FibreSumsProofs.lean`) uses the lemma with `κ = 2`, so for `z^28 ≤ D` with `D = Y^(1/10)` and `z ≤ Y^(2γ)`. It
  is now stated for `0 < γ ≤ 1/560` instead of `γ ≤ 1/20` (`LemmaRProof.sieve_range`). The proof of Theorem E
  chooses `γ` small, so its choice `γ = min(1/560, …)` is the only other change, and the statements of Theorem E
  and of every theorem above it are unchanged. Lemma R with `γ ≤ 1/20`, as printed in the paper, is still true
  with a larger constant (Section 4 of the note); this is not formalized.
- **The list.** `CommonLiterature` has 3 fields instead of 4, and `Asm5.Remaining5` has 32 instead of 33. With
  Bernays' theorem and without repeats there are 30 different classical statements, and 29 suffice, because
  Prachar's theorem for `ℤ[ω]` is proved from Delange's theorem (`PartIV/Asm6Prachar.lean`). (Later the same day
  the list itself became shorter; see the next section.) The final theorems
  keep their names; in `Summary.lean` and the inventories of Parts III and IV the sieve lemma is no longer an
  argument.
- **What was rerun.** The whole library was rebuilt (`lake build`), and `AssertionAAudit.lean`,
  `AssertionBAudit.lean` and `GoelAudit.lean` were run again, and their logs in this folder did not change. Every theorem
  depends only on `propext`, `Classical.choice` and `Quot.sound`. The library `PriceLibrary`, added the same
  day, names the list only as a hypothesis. It was rebuilt after this change (`lake build PriceLibrary`), and the
  output of `PriceLibraryAudit.lean` did not change. Both kernels accept its final theorems again; there are now
  140,694 declarations beneath them instead of 140,516, because the proof of the corrected lemma is among them, and
  the statements that nanoda prints did not change (see [`PriceLibrary/README.md`](PriceLibrary/README.md)).

## A shorter list: two statements proved from the others (2 January 2027)

Later on 2 January 2027 the list `Asm5.Remaining5` lost two statements, because the project now proves them from
others on the list. GPT-6.3 Astra, an AI model developed by OpenAI, pointed out the second of them in its reading of
the list ([`../../requests-for-astra/2027-01-02-reply/`](../../requests-for-astra/2027-01-02-reply)).

- **Prachar's theorem for `ℤ[ω]`.** `Eis.pracharTheorem_of_delange` (21 December 2026) proves it from Delange's
  theorem for the exponent 1/2. The new file `PartIV/DelangeHalf.lean` derives that case from the general form
  `EQ.Delange` that the list states (`EQ.delangeTauberianHalf_of_delange`).
- **The separation of points by characters.** The new file `PartIV/CharactersSeparate.lean` proves
  `PFU.CompactAbelianSeparates` from `EQ.CharactersDense` (`PFU.compactAbelianSeparates_of_charactersDense`). By
  Urysohn's lemma there is a continuous function that is 0 at a point `a ≠ 1` and 1 at `1`. A combination of
  characters within 1/3 of it takes different values at `a` and at `1`, so some character does. The field
  `compactAbelian` of `PartIVLiterature4 K` is gone, and `PFU.approx'` now receives this theorem.
- **The new shape of the list.** `Remaining5` (in `PartIV/Asm5Main.lean`) has the fields `common`, `general`
  (`Asm5.GeneralLiterature5`: Delange's theorem and the extension and the density of characters, which mention no
  ring and no field), `gauss`, `eis` (`Asm5.EisLiterature5`, the list for `ℤ[ω]` without Prachar's theorem), `gap`
  and `partIVLit` (`Asm5.FieldLiterature5 K`, the nine statements that mention the field `K`). `Asm5.remaining4`
  still gives `Asm4.Remaining4`, so no proof above it changed, and the final theorems keep their names and their
  statements as Lean prints them. The list has 30 fields instead of 32; with Bernays' theorem and without repeats
  there are 28 different statements instead of 30 (`LITERATURE-CHECK.md`).
- **Not done.** Astra's reading also showed that `Hecke.HeckeMertensWeak` follows on paper from `EQ.HeckeL` and
  `EQ.HeckeZeta`. Its part (i), Mertens' theorem for the prime ideals of `K` with a bounded error, needs more than
  the Tauberian theorems at hand (Delange's theorem and Mathlib's Wiener–Ikehara theorem give asymptotic
  equivalence only), so it stays on the list.
- **What was rerun.** The whole library was rebuilt (`lake build`, 22,558 jobs), and `AssertionAAudit.lean`,
  `AssertionBAudit.lean` and `GoelAudit.lean` were run again; their logs did not change. `PriceLibrary` was
  rebuilt, `PriceLibraryAudit.lean` was run again, and its log did not change. Both kernels accept the final
  theorems again, now with 142,884 declarations beneath them instead of 140,694, because the proofs of the two
  reductions are among them, and so is the proof of Prachar's theorem for `ℤ[ω]` with Mathlib's Dirichlet
  `L`-functions, which the list used to assume. The statements that nanoda prints did not change
  (`PriceLibrary/kernels/`). The packet of the request to Astra
  (`../../requests-for-astra/2027-01-02/`) is kept as it was sent, so its `Check.lean` compiles against this
  project only up to commit `58c2d07`; `../../requests-for-astra/2027-01-02-reply/CheckShorterList.lean` proves
  the same equivalence for the shorter list.
