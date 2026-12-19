/-
Corollary E of the paper: the conjectures of Erdős and Fishburn for large `k`.
-/
import ArithmeticRigidity.Main

namespace ArithmeticRigidity

/-- Corollary E (deduction). `P` has at most `k` distances and at least `ϑ` times as many
points as every set with exactly `k` distances, where `ϑ > c_△ / c_□`. -/
theorem corollaryE_of_inputs (hD : RigidityBelow cSq) (hQ : ExactKConstruction)
    (hc : 0 < cTri ∧ cTri < cSq) (ϑ : ℝ) (hϑ : cTri / cSq < ϑ) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P ≤ k →
      (∀ Q : Finset ℂ, D Q = k → ϑ * Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P := by
  sorry

/-- The strong conjecture of Erdős and Fishburn for all sufficiently large `k`: every planar
set with exactly `k` distinct distances and the largest possible number of points is similar
to a subset of the triangular lattice. Depends on GOEL and PAPER inputs. -/
theorem erdos_fishburn_strong_large_k :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P := by
  sorry

end ArithmeticRigidity
