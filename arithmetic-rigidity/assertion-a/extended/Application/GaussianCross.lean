module

public import Application.GaussianMarginal
import Reusable.Analysis.GaussianCrossEntropy

/-!
# Gaussian cross scores on a block

An observed pair of columns can be scored against unrelated Gaussian
centers, including in orthogonal endpoint coordinates. These statements
are for equal noise scales and do not require the new centers to be among
the observations.
-/

public section

open MeasureTheory Real

namespace PriceEntropy

variable {K : Type*} [RCLike K] {σ : ℝ}
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- Absolute convergence of the cross score for a pair of translated
Gaussians with arbitrary centers in the two-column coordinates. -/
theorem integrable_gaussianColumns_log (hs : 0 < σ) (z b : Y) :
    Integrable (fun y => gaussianColumns σ z y * log (gaussianColumns σ b y)) := by
  have hi (x : V) : Integrable (gaussianColumn σ x) :=
    integrable_of_integral_eq_one (integral_gaussianColumn hs x)
  have hl (x a : V) : Integrable (fun t => gaussianColumn σ x t * log (gaussianColumn σ a t)) :=
    (integral_radialGaussian_mul_log_shift x a hs).1
  refine (((hl z.1 b.1).mul_prod (hi z.2)).add
    ((hi z.1).mul_prod (hl z.2 b.2))).congr (ae_of_all _ ?_)
  intro y
  simp only [Pi.add_apply, gaussianColumns]
  rw [log_mul (gaussianColumn_pos hs _ _).ne' (gaussianColumn_pos hs _ _).ne', mul_add]
  exact congrArg₂ (· + ·) (mul_right_comm _ _ _) (mul_assoc _ _ _).symm

/-- Orthogonal endpoint coordinates preserve integrability of the
cross score, even for separately specified endpoint centers. -/
theorem integrable_gaussianColumns_endpoints_log (hs : 0 < σ) {X C : EndPt}
    (ho : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) (z : Y) (a b : V) :
    Integrable (fun y =>
      gaussianColumns σ z y * log (gaussianColumn σ a (X y) * gaussianColumn σ b (C y))) := by
  simp_rw [gaussianColumns_endpoints ho σ z]
  exact (volume_preserving_prod_of_norm_sq ho).integrable_comp_of_integrable
    (integrable_gaussianColumns_log hs (X z,C z) (a,b))

end PriceEntropy
