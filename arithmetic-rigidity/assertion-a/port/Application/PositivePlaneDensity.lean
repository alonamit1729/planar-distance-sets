module

public import Application.ProjectiveJacobian
import Application.AngularSingleton
import Reusable.MeasureTheory.DiagonalBoundary

/-!
# A matrix-independent conull support for the density in (3.11)

The vanishing diagonal of the Hopf chord kernel is null for the reference
product measure. Off that diagonal both projective Jacobians are strictly
positive for every determinant-one factor, with no lower bound on stretch
required uniformly in the factor.
-/

public section

open MeasureTheory Metric Matrix EuclideanGeometry
open scoped RealInnerProductSpace

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "σ" => (uniformDirections K : Measure Z)

/-- The only zeros of the uniform pair density lie on the diagonal. -/
theorem directionPairDensity_pos {p : Z × Z} (hp : p.1 ≠ p.2) :
    0 < directionPairDensity p := by
  have hne : p.1.val ≠ p.2.val := fun h => hp (Subtype.ext h)
  have hlt := (inner_lt_one_iff_real_of_norm_eq_one (mem_sphere_zero_iff_norm.mp p.1.prop)
    (mem_sphere_zero_iff_norm.mp p.2.prop)).mpr hne
  have hch : 0 < (1 - ⟪p.1.val, p.2.val⟫) / 2 := div_pos (sub_pos.mpr hlt) zero_lt_two
  exact mul_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos) (pow_pos hch _)

/-- Strict positivity holds simultaneously for all determinant-one
factors at each pair of distinct directions. -/
theorem planeDensity_pos {B : Mat} (hB : B.det = 1) {p : Z × Z} (hp : p.1 ≠ p.2) :
    0 < planeDensity B p := by
  have hJ (z : Z) : 0 < projectiveJac B z := by
    exact inv_pos.mpr (pow_pos (column_stretch_pos (hB.trans_ne one_ne_zero)
      (mem_sphere_zero_iff_norm.mp (hopfSection K z).prop)) _)
  exact mul_pos (mul_pos (directionPairDensity_pos hp) (pow_pos (hJ p.1) _))
    (pow_pos (hJ p.2) _)

variable (K)

/-- The diagonal is null for two independent uniform projective directions. -/
theorem ae_distinct_pair : ∀ᵐ p ∂((σ).prod σ), p.1 ≠ p.2 := by
  have := nullSingletonClass_uniformDirections K
  exact measure_eq_zero_iff_ae_notMem.mp (Measure.prod_diagonal_eq_zero σ σ)

end PriceEntropy
