/-
What remains to be proved for the Erdős–Fishburn conjecture for large `k`, in one theorem.

The library proves the rigidity theorems of the paper from hypotheses. This file collects
the route through Price's manuscript alone (Theorem C of the paper) into theorems whose
hypotheses are named statements, each with the constants that the route needs:

* `Asm5.Remaining5`    : the classical statements from the literature that the proofs of
                         Theorems A and B of the paper use (`PartIV/Asm5Main.lean`);
* `PartI.BernaysTheorem` : Bernays's theorem on the number of integers `a² + ab + b²`;
* `PriceP1`            : Assertion A of Price's manuscript, as printed;
* `PriceBCore (9/10)`  : what the proof of Assertion B produces before its last paragraph,
                         for every fixed constant and with proportion `9/10`
                         (`AssertionB/Box.lean`);
* `PriceP3 δ₀`         : Assertion C at every constant below `1`, for some `δ₀ > 0`
                         (`Price.lean`).

Of these five, `PriceP1` is a theorem of this library since 31 December 2026: it is
`price_P1` of `Price.lean`, which is the Lean proof of Assertion A by ChatGPT (GPT-6.3 Astra),
the package `priceEntropy24` in `arithmetic-rigidity/assertion-a/` of this repository, in the
vocabulary of this library (`AssertionA.lean`). The theorems `…_of_assertions` below keep
`PriceP1` as a hypothesis, and the theorems `…_of_BC` supply it. The other four statements
are not proved in this library. Everything between them and the conclusions is: the
deduction of Theorem C (`PriceDeduction.lean`), Theorems A and B of the paper (Parts II to
IV), the last paragraph of the proof of Assertion B (`priceB_of_core`), and the passage from
Assertion B to Hypothesis (P2) (`priceP2_of_priceB`).

The route through Goel's structure theorem, to Theorem D of the paper (rigidity below `c_□`)
and to Corollary E with the proportion `c_△ / c_□`, needs Assertion C at larger constants, in
the form of Goel's Proposition 4.5 (`Prop45 C`). Goel's Theorem 5.6 is proved in his Lean
project, on which this library depends, and Assertion A is proved at every constant
(`AssertionA.every_constant`). So this route rests on the classical list,
`PriceBCore (9/10)` and `Prop45 C` for every `C ≥ 1`: `theoremD_of_BC`,
`corollaryE_full_of_BC`. The theorem `exists_priceP3_of_prop45` derives (P3), which the first
route uses, from `Prop45 1`. An axiom check of the steps through Goel's theorem is in
`GoelAudit.lean`.
-/
import ArithmeticRigidity.AssertionB.Box
import ArithmeticRigidity.GoelEveryPoint
import ArithmeticRigidity.PartI.CorollaryEFull
import ArithmeticRigidity.PartIV.Asm5Main

open PlanarDistinctDistances (DistBound PriceBoxIn Prop45)

namespace ArithmeticRigidity.AssertionB

/-- Hypothesis P of the paper from the three assertions of Price's manuscript: Assertion A as
printed, the core of Assertion B with proportion `9/10`, and Assertion C at every constant
below `1`. -/
theorem priceHypothesis_of_assertions (h1 : PriceP1) (hB : PriceBCore (9 / 10)) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (h3 : PriceP3 δ₀) : PriceHypothesis :=
  ⟨δ₀, hδ₀, h1, priceP2_of_priceB hδ₀ (priceB_of_core (by norm_num) hB), h3⟩

/-- **Theorem C of the paper** (rigidity below `0.9 c_□`) from the classical list and the
three assertions of Price's manuscript. -/
theorem theoremC_of_assertions (h : Asm5.Remaining5) (h1 : PriceP1)
    (hB : PriceBCore (9 / 10)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (h3 : PriceP3 δ₀) :
    RigidityBelow' (0.9 * cSq) :=
  Asm5.theoremC_of_literature h (priceHypothesis_of_assertions h1 hB hδ₀ h3)

/-- **Corollary E of the paper on Price's manuscript alone**, for every proportion
`ϑ > c_△ / (0.9 c_□) = 0.80446…`: for large `k`, every set with at most `k` distances and
at least `ϑ g_=(k)` points is similar to a subset of the triangular lattice. -/
theorem corollaryE_of_assertions (h : Asm5.Remaining5) (hBer : PartI.BernaysTheorem)
    (h1 : PriceP1) (hB : PriceBCore (9 / 10)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (h3 : PriceP3 δ₀)
    (ϑ : ℝ) (hϑ : cTri / (0.9 * cSq) < ϑ) : PartI.CorollaryEMain ϑ := by
  obtain ⟨-, hAG, hGap⟩ := Asm5.inputs_of_literature h
  exact PartI.corollaryE_price_of_inputs (priceHypothesis_of_assertions h1 hB hδ₀ h3)
    PartIII.kappaMin hAG hGap hBer ϑ hϑ

/-- **The strong conjecture of Erdős and Fishburn for all sufficiently large `k`**, from the
classical list, Bernays's theorem and the three assertions of Price's manuscript: every
planar set with exactly `k` distinct distances and the largest possible number of points is
similar to a subset of the triangular lattice.

The conclusion is that of `erdos_fishburn_strong_large_k` in `ErdosFishburn.lean`. Of the
five hypotheses the third is proved (`price_P1`); see `erdos_fishburn_strong_large_k_of_BC`
for the statement with the four that a machine-checked proof still has to supply. -/
theorem erdos_fishburn_strong_large_k_of_assertions (h : Asm5.Remaining5)
    (hBer : PartI.BernaysTheorem) (h1 : PriceP1) (hB : PriceBCore (9 / 10)) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (h3 : PriceP3 δ₀) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P := by
  have h0 : 0 < cTri := cTri_pos
  have h9 : cTri < 0.9 * cSq := PartI.cTri_lt_nine_tenths_cSq
  obtain ⟨k₀, hk₀⟩ := corollaryE_of_assertions h hBer h1 hB hδ₀ h3 1
    (by rw [div_lt_one (h0.trans h9)]; exact h9)
  refine ⟨k₀, fun k hk P hDP hP => hk₀ k hk P hDP.le fun Q hQ => ?_⟩
  rw [one_mul]
  exact_mod_cast hP Q hQ

/-! ### With Assertion A supplied

`price_P1` is a theorem since 31 December 2026, so the four statements above hold without
their hypothesis `PriceP1`. -/

/-- Hypothesis P of the paper from the core of Assertion B with proportion `9/10` and
Assertion C at every constant below `1`. Assertion A is the theorem `price_P1`. -/
theorem priceHypothesis_of_BC (hB : PriceBCore (9 / 10)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h3 : PriceP3 δ₀) : PriceHypothesis :=
  priceHypothesis_of_assertions price_P1 hB hδ₀ h3

/-- **Theorem C of the paper** (rigidity below `0.9 c_□`) from the classical list, the core
of Assertion B and Assertion C. -/
theorem theoremC_of_BC (h : Asm5.Remaining5) (hB : PriceBCore (9 / 10)) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (h3 : PriceP3 δ₀) : RigidityBelow' (0.9 * cSq) :=
  theoremC_of_assertions h price_P1 hB hδ₀ h3

/-- **Corollary E of the paper on Price's manuscript alone**, for every proportion
`ϑ > c_△ / (0.9 c_□)`, from the classical list, Bernays's theorem, the core of Assertion B
and Assertion C. -/
theorem corollaryE_of_BC (h : Asm5.Remaining5) (hBer : PartI.BernaysTheorem)
    (hB : PriceBCore (9 / 10)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (h3 : PriceP3 δ₀)
    (ϑ : ℝ) (hϑ : cTri / (0.9 * cSq) < ϑ) : PartI.CorollaryEMain ϑ :=
  corollaryE_of_assertions h hBer price_P1 hB hδ₀ h3 ϑ hϑ

/-- **The strong conjecture of Erdős and Fishburn for all sufficiently large `k`**, from the
four statements that are not proved in this library: the classical list, Bernays's theorem,
the core of Assertion B with proportion `9/10`, and Assertion C at every constant below `1`.
These four are what a machine-checked proof of the conjecture for large `k` still has to
supply on this route. -/
theorem erdos_fishburn_strong_large_k_of_BC (h : Asm5.Remaining5)
    (hBer : PartI.BernaysTheorem) (hB : PriceBCore (9 / 10)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀)
    (h3 : PriceP3 δ₀) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P :=
  erdos_fishburn_strong_large_k_of_assertions h hBer price_P1 hB hδ₀ h3

/-! ### The route through Goel's structure theorem -/

/-- A box in the sense of Goel's `PriceBoxIn` is a box in the sense of `Price.lean`: the
converse of `priceBoxIn_of_admitsBoxWithField`. -/
theorem admitsBoxWithField_of_priceBoxIn {S : Finset ℂ} {T : ℝ} {K : IntermediateField ℚ ℂ}
    {γ β : ℂ} (h : PriceBoxIn S T K γ β) : AdmitsBoxWithField S T K := by
  obtain ⟨hfin, hγ, hconj, hdisc, 𝔞, h𝔞, R, hR, hRconj, hprod, hpts⟩ := h
  exact ⟨hfin, hconj, γ, β, hγ, 𝔞, h𝔞, R, ⟨hR, hRconj⟩, hdisc, hprod, hpts⟩

/-- **(P3) from Goel's Proposition 4.5 at the constant `1`.** Both are Assertion C: `Prop45 1`
is its uniform form for the sets with `D(P) ≤ n / √L`, and (P3) asks for it at every constant
below `1`. -/
theorem exists_priceP3_of_prop45 (h : Prop45 1) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ PriceP3 δ₀ := by
  obtain ⟨δ₀, C₀, T₃, hδ₀, -, h⟩ := h
  refine ⟨δ₀, hδ₀, fun θ hθ => ⟨C₀, T₃, fun P T d hF hbox hd hT hTL => ?_⟩⟩
  obtain ⟨K, hK, hb⟩ := hbox
  obtain ⟨γ, β, hG⟩ := priceBoxIn_of_admitsBoxWithField hb
  have hD : DistBound 1 P :=
    (fewDistances_iff_distBound 1 P).1 (PriceDeduction.fewDistances_mono' hθ.le hF)
  obtain ⟨S, hSP, hcard, K', γ', β', hG', hdeg⟩ :=
    h P T K γ β hD hG (by rw [hK]; exact hd) hT hTL
  exact ⟨S, hSP, hcard, _, hdeg, K', rfl, admitsBoxWithField_of_priceBoxIn hG'⟩

/-- **Goel's structure theorem** (Hypothesis G of the paper) from the core of Assertion B with
proportion `9/10` and his Proposition 4.5, which is Assertion C, at every constant `C ≥ 1`. -/
theorem goelHypothesis_of_BC (hB : PriceBCore (9 / 10))
    (hC : ∀ C : ℝ, 1 ≤ C → Prop45 C) : GoelHypothesis :=
  goel_structure_of_inputA
    (goelInputA_of_priceB (by norm_num) (priceB_of_core (by norm_num) hB) hC)

/-- **Theorem D of the paper** (rigidity below `c_□`) from the classical list, the core of
Assertion B with proportion `9/10`, and Assertion C at every constant. -/
theorem theoremD_of_BC (h : Asm5.Remaining5) (hB : PriceBCore (9 / 10))
    (hC : ∀ C : ℝ, 1 ≤ C → Prop45 C) : RigidityBelow cSq :=
  Asm5.theoremD_of_literature h (goelHypothesis_of_BC hB hC)

/-- **Corollary E of the paper**, for every proportion `ϑ > c_△ / c_□ = 0.72401…`: for large
`k`, every set with at most `k` distances and at least `ϑ g_=(k)` points is similar to a subset
of the triangular lattice. From the classical list, Bernays's theorem, the core of Assertion B
with proportion `9/10`, and Assertion C at every constant. -/
theorem corollaryE_full_of_BC (h : Asm5.Remaining5) (hBer : PartI.BernaysTheorem)
    (hB : PriceBCore (9 / 10)) (hC : ∀ C : ℝ, 1 ≤ C → Prop45 C) (ϑ : ℝ)
    (hϑ : cTri / cSq < ϑ) : PartI.CorollaryEMain ϑ :=
  (Asm4.corollaryE_full_of_remaining (Asm5.remaining4 h) (goelHypothesis_of_BC hB hC) hBer).1
    ϑ hϑ

end ArithmeticRigidity.AssertionB
