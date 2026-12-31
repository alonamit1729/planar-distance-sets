module

public import Application.OffsetPartner
public import Mathlib.Analysis.Matrix.MeasurableSpace
import Reusable.MeasureTheory.QuadraticDifference
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Polynomial dependence of scalar matrix evaluations in §3.5

Once the offset factorization holds at almost every vector, the real
quadratic evaluation in any typical direction is a polynomial of degree
at most two in the point. Neither positivity nor local integrability of
the matrix field is used.
-/

public section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000

open MeasureTheory Matrix RCLike
open scoped ComplexOrder

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "M" => Matrix (Fin 2) (Fin 2) K

private noncomputable def offsetAddHom (u : V) : (Y) →+ V :=
  AddMonoidHom.mk' (offset u) (by
    intro y z
    ext i
    fin_cases i <;> simp [offset] <;> ring)

private theorem offset_sum_direction (u v : V) (y : Y) :
    offset (u + v) y = offset u y + offset v y := by
  ext i
  fin_cases i <;> simp [offset] <;> ring

private theorem offset_sub_direction (u v : V) (y : Y) :
    offset (u - v) y = offset u y - offset v y := by
  ext i
  fin_cases i <;> simp [offset] <;> ring

private theorem re_form_parallelogram (A : M) (u v : V) :
    re (star (u + v).ofLp ⬝ᵥ (A *ᵥ (u + v).ofLp)) +
    re (star (u - v).ofLp ⬝ᵥ (A *ᵥ (u - v).ofLp)) =
    2 * (re (star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)) + re (star v.ofLp ⬝ᵥ (A *ᵥ v.ofLp))) := by
  simp only [WithLp.ofLp_add, WithLp.ofLp_sub, star_add, star_sub, mulVec_add,
    mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub, map_add, map_sub]
  ring

/-- For almost every direction the evaluation of a measurable matrix field
factoring through the corresponding scalar row has a quadratic representative.
Both the affine terms and the symmetric real bilinear term are retained. -/
theorem ae_quadratic_offset_form {B : (Y) → M} (hm : Measurable B)
    (h : ∀ᵐ u ∂(volume : Measure V), ∃ f : V → ℝ, ∀ᵐ y ∂(volume : Measure Y),
      re (star u.ofLp ⬝ᵥ (B y *ᵥ u.ofLp)) = f (offset u y)) :
    ∀ᵐ u ∂(volume : Measure V), ∃ (D : (Y) →ₗ[ℝ] (Y) →ₗ[ℝ] ℝ) (l : (Y) →ₗ[ℝ] ℝ) (b : ℝ),
      (∀ x z, D x z = D z x) ∧ ∀ᵐ y ∂(volume : Measure Y),
        re (star u.ofLp ⬝ᵥ (B y *ᵥ u.ofLp)) = b + l y + D y y := by
  let F (u : V) (y : Y) := re (star u.ofLp ⬝ᵥ (B y *ᵥ u.ofLp))
  filter_upwards [h, ae_offset_partner h] with u hu huv
  obtain ⟨a,ha⟩ := hu
  obtain ⟨v,⟨c,hc⟩,⟨p,hp⟩,⟨q,hq⟩,hs⟩ := huv
  have hform : Continuous (fun A : M => re (star u.ofLp ⬝ᵥ (A *ᵥ u.ofLp))) :=
    RCLike.continuous_re.comp (continuous_const.dotProduct
      (continuous_id.matrix_mulVec continuous_const))
  have : Measure.IsAddHaarMeasure (volume : Measure Y) :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure V)
  refine ae_quadratic_of_parallelogram_factors (μ := (volume : Measure Y))
    (offsetAddHom u) (offsetAddHom v) hs (a := F u) (c := F v) (p := F (u + v))
    (q := F (u - v)) (hform.measurable.comp hm) (ae_of_all _ fun y =>
      re_form_parallelogram (B y) u v) (A := a) (C := c) (P := p) (Q := q) ha hc ?_ ?_
  · filter_upwards [hp] with y hy
    rw [offset_sum_direction] at hy
    exact hy
  · filter_upwards [hq] with y hy
    rw [offset_sub_direction] at hy
    exact hy

end PriceEntropy
