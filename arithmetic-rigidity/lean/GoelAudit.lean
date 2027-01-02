import ArithmeticRigidity
import Mathlib.Util.PrintSorries

/- What rests on D. Goel's Lean proof of his Theorem 5.6, and what is still assumed after it.
Not part of the library. Run `lake env lean GoelAudit.lean` after `lake build`; the output is
`GoelAudit.log`. `standard_only` fails on any axiom other than `propext`, `Classical.choice`,
`Quot.sound`, in particular on `sorryAx`. Adapted from an audit file written by ChatGPT. -/

open Lean Elab Command

elab "standard_only " n:ident : command => do
  let decl ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on unexpected axiom {ax}"
  logInfo m!"PASS {decl} {axioms}"

namespace ArithmeticRigidity

/-- Theorem D (rigidity below `c_□`) from Goel's Propositions 3.9 and 4.5 and the classical
literature list `Asm5.Remaining5`. -/
theorem audit_theoremD (h : Asm5.Remaining5) (ha : GoelInputA) : RigidityBelow cSq :=
  Asm5.theoremD_of_literature h (goel_structure_of_inputA ha)

/-- Corollary E, first statement (Erdős-Fishburn for large `k`, with the proportion), from the
same inputs and Bernays' theorem. -/
theorem audit_corollaryE (h : Asm5.Remaining5) (ha : GoelInputA) (hB : PartI.BernaysTheorem) :
    ∀ ϑ : ℝ, cTri / cSq < ϑ → PartI.CorollaryEMain ϑ :=
  (Asm4.corollaryE_full_of_remaining (Asm5.remaining4 h) (goel_structure_of_inputA ha) hB).1

/-- Theorem D from the literature list and the two statements that
`arithmetic-rigidity/price-library/every-ratio/` proves in Lean 4.35.0 from Price's Lean library
extended to every ratio bound: `PriceKBridge.priceB` and `PriceCBridge.prop45`. -/
theorem audit_theoremD_every_ratio (h : Asm5.Remaining5) (hB : PriceB (9 / 10))
    (hC : ∀ C : ℝ, PlanarDistinctDistances.Prop45 C) : RigidityBelow cSq :=
  audit_theoremD h (goelInputA_of_priceB (by norm_num) hB fun C _ => hC C)

/-- Corollary E, first statement, from the same two statements, the literature list and Bernays'
theorem. -/
theorem audit_corollaryE_every_ratio (h : Asm5.Remaining5) (hB : PriceB (9 / 10))
    (hC : ∀ C : ℝ, PlanarDistinctDistances.Prop45 C) (hBe : PartI.BernaysTheorem) :
    ∀ ϑ : ℝ, cTri / cSq < ϑ → PartI.CorollaryEMain ϑ :=
  audit_corollaryE h (goelInputA_of_priceB (by norm_num) hB fun C _ => hC C) hBe

/-- Theorem D, all its statements (`Asm4.theoremD_full_of_remaining`: rigidity below `c_□`; `c_□` is
sharp; both bounds for `min_{|P| = n} D(P)`; both bounds for `g(k)`), and the statement on discs of the
triangular lattice (`PartI.theoremD_disc_of_inputs` with `κ = PartIII.kappaMin`), from the same two
statements, the literature list and Bernays' theorem. -/
theorem audit_theoremD_full_every_ratio (h : Asm5.Remaining5) (hB : PriceB (9 / 10))
    (hC : ∀ C : ℝ, PlanarDistinctDistances.Prop45 C) (hBe : PartI.BernaysTheorem) :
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
  have hG := goel_structure_of_inputA (goelInputA_of_priceB (by norm_num) hB fun C _ => hC C)
  ⟨Asm4.theoremD_full_of_remaining (Asm5.remaining4 h) hG hBe,
    fun _ hc _ hε0 hε => PartI.theoremD_disc_of_inputs hG PartIII.kappaMin
      (Asm5.inputs_of_literature h).1 (Asm5.inputs_of_literature h).2.2 hc hε0 hε⟩

/-- Corollary E, all its statements (`Asm4.corollaryE_full_of_remaining`), from the same two
statements, the literature list and Bernays' theorem. -/
theorem audit_corollaryE_full_every_ratio (h : Asm5.Remaining5) (hB : PriceB (9 / 10))
    (hC : ∀ C : ℝ, PlanarDistinctDistances.Prop45 C) (hBe : PartI.BernaysTheorem) :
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
  Asm4.corollaryE_full_of_remaining (Asm5.remaining4 h)
    (goel_structure_of_inputA (goelInputA_of_priceB (by norm_num) hB fun C _ => hC C)) hBe

/-- Theorem `qr:thm:spectrum` for `κ = PartIII.kappaMin` (`Asm4.spectrum_of_remaining`), from the
same two statements and the literature list; Bernays' theorem is not needed. -/
theorem audit_spectrum_every_ratio (h : Asm5.Remaining5) (hB : PriceB (9 / 10))
    (hC : ∀ C : ℝ, PlanarDistinctDistances.Prop45 C) {c : ℝ} (hc0 : 0 < c) :
    ∃ 𝒦 : Set CField, 𝒦.Finite ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 → ∃ (n₀ : ℕ) (M : ℝ),
      ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
        ∃ K ∈ 𝒦, PartIII.kappaMin K ≤ c ∧ ∃ a b : ℂ, a ≠ 0 ∧ (∀ z ∈ P, a * z + b ∈ K.K) ∧
          ∃ S ⊆ P, (1 - ε) * P.card ≤ S.card ∧
            ∀ z ∈ S, a * z + b ∈ intBox K.K (M * (P.card : ℝ) ^ (1 / (K.degree : ℝ))) :=
  Asm4.spectrum_of_remaining (Asm5.remaining4 h)
    (goel_structure_of_inputA (goelInputA_of_priceB (by norm_num) hB fun C _ => hC C)) hc0

end ArithmeticRigidity

open ArithmeticRigidity

standard_only PlanarDistinctDistances.mertens_split_primes_quad
standard_only PlanarDistinctDistances.thm_5_6_tail
standard_only goel_input_52
standard_only goel_input_56
standard_only goel_inputs_b
standard_only goelHypothesis_of_inputs
standard_only goel_structure_of_inputA
standard_only theoremD_of_inputs
standard_only corollaryE_of_inputs
standard_only audit_theoremD
standard_only audit_corollaryE
standard_only audit_theoremD_every_ratio
standard_only audit_corollaryE_every_ratio
standard_only audit_theoremD_full_every_ratio
standard_only audit_corollaryE_full_every_ratio
standard_only audit_spectrum_every_ratio

-- The statement proved, and the statement of Goel's it comes from.
#print GoelInput56
#check @PlanarDistinctDistances.thm_5_6_tail
#check @audit_theoremD
#check @audit_corollaryE
#check @audit_theoremD_every_ratio
#check @audit_corollaryE_every_ratio
#check @audit_theoremD_full_every_ratio
#check @audit_corollaryE_full_every_ratio
#check @audit_spectrum_every_ratio

-- The closed forms, which still contain `sorry`: the inputs that remain in this chain.
#print axioms goel_structure_theorem
#print sorries goel_structure_theorem
#print sorries theoremD
#print sorries erdos_fishburn_strong_large_k
