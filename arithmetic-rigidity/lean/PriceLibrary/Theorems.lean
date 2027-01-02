/-
Theorems C and D, the spectrum theorem and Corollary E of the paper, in one build, from the
classical statements cited from the literature alone.

This project states the paper's deductions from three kinds of input: the classical statements
cited from the literature (the list `Asm5.Remaining5`, and Bernays' theorem for Corollary E),
Hypothesis P (for Theorem C), and Goel's Propositions 3.9 and 4.5 (`GoelInputA`, for Theorem D and
Corollary E). Until now the last two were `sorry`s of this project: `price_P2_P3` in
`ArithmeticRigidity/Price.lean` ((P2) and (P3) of Hypothesis P; (P1) is `price_P1`) and
`goel_inputs_a` in `ArithmeticRigidity/GoelBridge.lean`. Both statements are proved in this
library, from Price's Lean library extended to every ratio bound and ported to Lean 4.37.1
(`../price-library/every-ratio-4.37.1/`):

* `PriceLibrary.price_P2_P3` has the statement of `price_P2_P3` (`BridgeP.lean`);
* `PriceLibrary.goelInputA` has the statement of `goel_inputs_a`, from `PriceLibrary.priceB`
  (`BridgeB.lean`), `PriceCBridge.prop45` (`BridgeC.lean`) and `goelInputA_of_priceB`.

`PriceLibraryAudit.lean` checks that the statements are the same and that the theorems below use
only the three standard axioms. The two `sorry`s stay where they are, because the files that
contain them are imported by files that this library imports.

The theorems below still assume the list `Asm5.Remaining5` (and Bernays' theorem). It holds 28
different classical statements, and each of them was compared with its source (`LITERATURE-CHECK.md`);
until 2 January 2027 it held two more, which are now proved from the others (Prachar's theorem for
`ℤ[ω]` and the separation of points by the characters of a compact abelian group).
Until 2 January 2027 it also held the sieve lemma as printed in Iwaniec–Kowalski (Lemma 6.3,
`FundamentalLemma`), which is false in part of its range; a corrected lemma, proved in
`ArithmeticRigidity/PartII/SieveFundamentalLemma.lean`, has replaced it.
-/
import PriceLibrary.BridgeB
import PriceLibrary.BridgeC
import PriceLibrary.BridgeP
import ArithmeticRigidity.GoelEveryPoint
import ArithmeticRigidity.PartIV.Asm5Main

set_option autoImplicit false

namespace PriceLibrary

open ArithmeticRigidity

/-- **Hypothesis P** of the paper: (P1) is `price_P1` (Astra's Lean proof of Assertion A), and
(P2), (P3) are `price_P2_P3` of this library. -/
theorem price_hypothesis : PriceHypothesis := by
  obtain ⟨δ₀, hδ₀, h2, h3⟩ := price_P2_P3
  exact ⟨δ₀, hδ₀, price_P1, h2, h3⟩

/-- **Goel's Propositions 3.9 and 4.5 for every constant `C ≥ 1`**, the statement of
`goel_inputs_a`: Proposition 3.9 from `PriceB (9/10)`, and Proposition 4.5 from Price's
Assertion C at every ratio bound (`PriceCBridge.prop45`, written by Astra). -/
theorem goelInputA : GoelInputA :=
  goelInputA_of_priceB (by norm_num) priceB fun C _ => PriceCBridge.prop45 C

/-- **Hypothesis G** of the paper, from `goelInputA` and the inputs of Goel's route that this
project proves from Goel's Lean development (`goel_inputs_b`). -/
theorem goelHypothesis : GoelHypothesis :=
  goel_structure_of_inputA goelInputA

/-- **Theorem C** (rigidity below `0.9 c_□`) from the classical statements cited from the
literature. -/
theorem theoremC (h : Asm5.Remaining5) : RigidityBelow' (0.9 * cSq) :=
  Asm5.theoremC_of_literature h price_hypothesis

/-- **Theorem D** (rigidity below `c_□`) from the classical statements cited from the
literature. -/
theorem theoremD (h : Asm5.Remaining5) : RigidityBelow cSq :=
  Asm5.theoremD_of_literature h goelHypothesis

/-- **Theorem D**, all its statements: those about constants (`Asm4.theoremD_full_of_remaining`:
rigidity below `c_□`; `c_□` is sharp; both bounds for `min_{|P| = n} D(P)`; both bounds for
`g(k)`), and the statement on discs of the triangular lattice (`PartI.theoremD_disc_of_inputs` with
`κ = PartIII.kappaMin`). From the classical statements cited from the literature and Bernays'
theorem. -/
theorem theoremD_full (h : Asm5.Remaining5) (hBer : PartI.BernaysTheorem) :
    (RigidityBelow cSq ∧
    (∀ c' : ℝ, cSq < c' → ¬ RigidityBelow c') ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card →
      (cTri - ε) * P.card / Real.sqrt (Real.log P.card) ≤ D P) ∧
    (∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∃ P : Finset ℂ, P.card = n ∧
      (D P : ℝ) ≤ (cTri + ε) * n / Real.sqrt (Real.log n)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (P.card : ℝ) ≤ (1 / cTri + ε) * k * Real.sqrt (Real.log k)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∃ Q : Finset ℂ, D Q = k ∧
      (1 / cTri - ε) * k * Real.sqrt (Real.log k) ≤ Q.card)) ∧
    (∀ c : ℝ, c < cSq → ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
      ∃ (n₀ : ℕ) (C : ℝ), ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
        ∃ a b : ℂ, a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ Qω) ∧ ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
          ∃ R : ℝ, (∀ z ∈ S, a * z + b ∈ PartII.latticeDisc triLattice R) ∧
            ((PartII.latticeDisc triLattice R).ncard : ℝ) ≤ C * P.card) :=
  ⟨Asm4.theoremD_full_of_remaining (Asm5.remaining4 h) goelHypothesis hBer,
    fun _ hc _ hε0 hε => PartI.theoremD_disc_of_inputs goelHypothesis PartIII.kappaMin
      (Asm5.inputs_of_literature h).1 (Asm5.inputs_of_literature h).2.2 hc hε0 hε⟩

/-- **Theorem `qr:thm:spectrum`** for `κ = PartIII.kappaMin` (`Asm4.spectrum_of_remaining`), from
the classical statements cited from the literature. -/
theorem spectrum (h : Asm5.Remaining5) {c : ℝ} (hc0 : 0 < c) :
    ∃ 𝒦 : Set CField, 𝒦.Finite ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (n₀ : ℕ) (M : ℝ),
      ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
        ∃ K ∈ 𝒦, PartIII.kappaMin K ≤ c ∧ ∃ a b : ℂ, a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ K.K) ∧
          ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
            ∀ z ∈ S, a * z + b ∈ intBox K.K (M * (P.card : ℝ) ^ (1 / (K.degree : ℝ))) :=
  Asm4.spectrum_of_remaining (Asm5.remaining4 h) goelHypothesis hc0

/-- **Corollary E**, all its statements (`Asm4.corollaryE_full_of_remaining`), from the classical
statements cited from the literature and Bernays' theorem. -/
theorem corollaryE (h : Asm5.Remaining5) (hBer : PartI.BernaysTheorem) :
    (∀ ϑ : ℝ, cTri / cSq < ϑ → PartI.CorollaryEMain ϑ) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P) ∧
    (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P = k ∧
        ∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) ∧
      (∃ P : Finset ℂ, (P : Set ℂ) ⊆ triLattice ∧ D P ≤ k ∧
        ∀ Q : Finset ℂ, D Q ≤ k → Q.card ≤ P.card)) ∧
    (∀ ϑ : ℝ, ϑ < cTri / cSq → ¬ PartI.CorollaryEMain ϑ) :=
  Asm4.corollaryE_full_of_remaining (Asm5.remaining4 h) goelHypothesis hBer

/-- **The strong conjecture of Erdős and Fishburn for all sufficiently large `k`** (the second
statement of Corollary E): every planar set with exactly `k` distinct distances and the largest
possible number of points is similar to a subset of the triangular lattice. From the classical
statements cited from the literature and Bernays' theorem. -/
theorem erdos_fishburn_strong_large_k (h : Asm5.Remaining5) (hBer : PartI.BernaysTheorem) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P :=
  (corollaryE h hBer).2.1

end PriceLibrary

#print axioms PriceLibrary.price_hypothesis
#print axioms PriceLibrary.goelInputA
#print axioms PriceLibrary.theoremC
#print axioms PriceLibrary.theoremD
#print axioms PriceLibrary.theoremD_full
#print axioms PriceLibrary.spectrum
#print axioms PriceLibrary.corollaryE
#print axioms PriceLibrary.erdos_fishburn_strong_large_k
