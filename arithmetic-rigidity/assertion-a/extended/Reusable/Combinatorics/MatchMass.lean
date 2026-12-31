module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod

/-!
# Weighted cells of a finite correspondence
-/

public section
noncomputable section
open Finset Real

namespace MatchMass

variable {α I J : Type*} [DecidableEq I] [DecidableEq J]

/-- Multiplicity of a cell in a labeled sample. -/
@[expose] def mult (D : Finset α) (c : α → I × J) (p : I × J) : ℕ :=
  (D.filter fun a => c a = p).card

/-- Product measure of a relation. -/
@[expose] def mass (U : Finset (I × J)) (μ : I → ℝ) (ν : J → ℝ) : ℝ :=
  ∑ p ∈ U, μ p.1 * ν p.2

/-- Quadratic cost of cells containing at least two observations. -/
@[expose] def energy (D : Finset α) (c : α → I × J) (μ : I → ℝ) (ν : J → ℝ) : ℝ :=
  ∑ p ∈ D.image c with 2 ≤ mult D c p, (mult D c p : ℝ)^2 / √(μ p.1 * ν p.2)

/-- Repeated cell with comparable coordinate weights. -/
@[expose] def Good (D : Finset α) (c : α → I × J) (μ : I → ℝ) (ν : J → ℝ) (T : ℝ) (p : I × J) : Prop :=
  2 ≤ mult D c p ∧ μ p.1 ≤ T * ν p.2 ∧ ν p.2 ≤ T * μ p.1

instance (D : Finset α) (c : α → I × J) (μ : I → ℝ) (ν : J → ℝ) (T : ℝ) (p : I × J) :
    Decidable (Good D c μ ν T p) := by unfold Good; infer_instance

/-- Regular observations additionally have first weight controlled by the product mass. -/
@[expose] def Regular (D : Finset α) (c : α → I × J) (μ : I → ℝ) (ν : J → ℝ) (T : ℝ) (a : α) : Prop :=
  Good D c μ ν T (c a) ∧ μ (c a).1 ≤ T^2 * mass (D.image c) μ ν

instance (D : Finset α) (c : α → I × J) (μ : I → ℝ) (ν : J → ℝ) (T : ℝ) (a : α) :
    Decidable (Regular D c μ ν T a) := by unfold Regular; infer_instance

end MatchMass
end
