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

None of these five is proved in this library. Everything between them and the conclusions
is: the deduction of Theorem C (`PriceDeduction.lean`), Theorems A and B of the paper
(Parts II to IV), the last paragraph of the proof of Assertion B (`priceB_of_core`), and
the passage from Assertion B to Hypothesis (P2) (`priceP2_of_priceB`).

`PriceP1` has a formal proof outside this library since 30 December 2026: ChatGPT's Lean
project PriceEntropy24 proves Assertion A, it was rebuilt in full, and a bridge proves
`PriceP1` from it with our definitions copied line for line
(`requests-for-astra/2026-12-30-reply/replay/REPLAY.md` in this repository). That project uses
Lean 4.36.0 and an earlier Mathlib, so it is not a dependency here, and `PriceP1` stays a
hypothesis until one of the two projects is ported.

The route through Goel's structure theorem (Theorem D of the paper) has its own summary in
`GoelAudit.lean`; it needs Assertion C at the constant `10` and is not repeated here.
-/
import ArithmeticRigidity.AssertionB.Box
import ArithmeticRigidity.PartI.CorollaryEFull
import ArithmeticRigidity.PartIV.Asm5Main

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

The conclusion is that of `erdos_fishburn_strong_large_k` in `ErdosFishburn.lean`. The five
hypotheses are what a machine-checked proof of it still has to supply. -/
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

end ArithmeticRigidity.AssertionB
