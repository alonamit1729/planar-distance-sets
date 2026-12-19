/-
Theorem D of the paper: rigidity on Goel's structure theorem.
-/
import ArithmeticRigidity.Inputs
import ArithmeticRigidity.Geometry

namespace ArithmeticRigidity

/-- The conclusion of Theorem D for a constant `c`. -/
def RigidityBelow (c₀ : ℝ) : Prop :=
  ∀ c : ℝ, c < c₀ → ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
    SimilarToSubsetOfTriLattice P

/-- Theorem D (deduction): Goel's structure theorem, the dense-subset bound and the gap
imply that every large planar set with `D(P) ≤ c n / √(log 2n)`, `c < c_□`, is similar to a
subset of the triangular lattice. -/
theorem theoremD_of_inputs (hG : GoelHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBound κ) (hB : Gap κ) : RigidityBelow cSq := by
  sorry

/-- Theorem D. Depends on `goel_structure_theorem` (GOEL) and
`paper_dense_subsets_and_gap` (PAPER). -/
theorem theoremD : RigidityBelow cSq := by
  obtain ⟨κ, hA, hB⟩ := paper_dense_subsets_and_gap
  exact theoremD_of_inputs goel_structure_theorem κ hA hB

end ArithmeticRigidity
