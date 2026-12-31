module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite symmetric entropy maximization with row capacities

The variables in the dual are logarithmic. Zero entries of the reference
matrix are forbidden to the primal. All sums use ordered pairs.
-/

@[expose] public section

open Real Finset

namespace InformationTheory

variable {ι : Type*} [Fintype ι]

/-- Symmetric diagonal scaling of the reference kernel with weights p. -/
noncomputable def scaledPair (p : ι → ℝ) (k : ι → ι → ℝ) (x : ι → ℝ) (i j : ι) : ℝ :=
  exp (x i + x j) * (k i j * p i * p j)

/-- A bounded scaling whose row constraints and complementary slackness hold. -/
structure CappedScaling (D : ℝ) (p : ι → ℝ) (k : ι → ι → ℝ) (x : ι → ℝ) : Prop where
  lower : ∀ i, -D ≤ x i
  upper : ∀ i, x i ≤ D
  row : ∀ i, ∑ j, scaledPair p k x i j ≤ p i
  tight : ∀ i, x i < D → ∑ j, scaledPair p k x i j = p i

/-- A symmetric partial coupling obeying capacities and supported on the
positive entries of the reference. -/
structure PartialPair (p : ι → ℝ) (k γ : ι → ι → ℝ) : Prop where
  nonneg : ∀ i j, 0 ≤ γ i j
  symm : ∀ i j, γ i j = γ j i
  row : ∀ i, ∑ j, γ i j ≤ p i
  support : ∀ i j, 0 < γ i j → 0 < k i j * p i * p j

/-- Entropy objective with a penalty for unused mass, for normalized p. -/
noncomputable def pairValue (D : ℝ) (p : ι → ℝ) (k γ : ι → ι → ℝ) : ℝ :=
  (∑ i, ∑ j, γ i j * log (k i j * p i * p j / γ i j)) +
    (∑ i, ∑ j, γ i j) - 1 - 2 * D * (1 - ∑ i, ∑ j, γ i j)

/-- Dual cost in logarithmic coordinates. -/
noncomputable def scalingCost (p : ι → ℝ) (k : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i, ∑ j, scaledPair p k x i j) - 1 - 2 * ∑ i, p i * x i

end InformationTheory
