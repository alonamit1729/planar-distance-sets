module

public import Reusable.MeasureTheory.SphereIsometry
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# First and second moments of normalized spherical volume

Opposite points cancel in the first moment. For the second moment,
reflect a vector onto each coordinate axis and sum using Parseval.
-/

public section

open MeasureTheory Metric
open scoped RealInnerProductSpace

namespace MeasureTheory.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

local notation "S" => sphere (0 : E) 1

/-- Orthogonal changes of variables preserve integrals on the unit sphere. -/
theorem integral_unitSphereProbability_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (e : E ≃ₗᵢ[ℝ] E) (f : S → F) :
    (∫ z, f (e.unitSphereMap z) ∂unitSphereProbability E) =
      ∫ z, f z ∂unitSphereProbability E := by
  have hp : MeasurePreserving e.unitSphereMap (unitSphereProbability E)
      (unitSphereProbability E) := e.measurePreserving_unitSphereMap.smul_measure _
  exact hp.integral_comp e.isometry_unitSphereMap.isClosedEmbedding.measurableEmbedding f

/-- Linear observations of a uniform direction have mean zero. -/
theorem integral_inner_unitSphereProbability (x : E) :
    (∫ z : S, ⟪x, z.val⟫ ∂unitSphereProbability E) = 0 := by
  have h := integral_unitSphereProbability_comp (LinearIsometryEquiv.neg ℝ)
    (fun z : S => ⟪x, z.val⟫)
  change (∫ z : S, ⟪x, -z.val⟫ ∂unitSphereProbability E) = _ at h
  simp_rw [inner_neg_right, integral_neg] at h
  exact eq_zero_of_neg_eq h

/-- The second moment of a linear observation of a uniform direction is the
squared norm of its representing vector divided by the real dimension. -/
theorem integral_inner_sq_unitSphereProbability (x : E) :
    (∫ z : S, ⟪x, z.val⟫ ^ 2 ∂unitSphereProbability E) =
      ‖x‖ ^ 2 / (Module.finrank ℝ E : ℝ) := by
  by_cases hx : x = 0
  · simp [hx]
  let : Nontrivial E := nontrivial_of_ne x 0 hx
  let b := stdOrthonormalBasis ℝ E
  let f (i : Fin (Module.finrank ℝ E)) (z : S) := ⟪‖x‖ • b i, z.val⟫ ^ 2
  have he (i) : (∫ z, f i z ∂unitSphereProbability E) =
      ∫ z : S, ⟪x, z.val⟫ ^ 2 ∂unitSphereProbability E := by
    let e := (ℝ ∙ (x - ‖x‖ • b i))ᗮ.reflection
    have hex : e x = ‖x‖ • b i := Submodule.reflection_sub (by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _), b.norm_eq_one, mul_one])
    rw [← integral_unitSphereProbability_comp e (f i)]
    apply integral_congr_ae
    filter_upwards with z
    change ⟪‖x‖ • b i, e z.val⟫ ^ 2 = _
    rw [← hex, e.inner_map_map]
  have hs (z : S) : (∑ i, f i z) = ‖x‖ ^ 2 := by
    simp only [f, real_inner_smul_left, mul_pow, ← Finset.mul_sum, b.sum_sq_inner_right,
      mem_sphere_zero_iff_norm.mp z.property, one_pow, mul_one]
  have hf (i) : Integrable (f i) (unitSphereProbability E) := by
    have hc : Continuous (f i) := (continuous_const.inner continuous_subtype_val).pow 2
    exact hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have h := integral_finsetSum Finset.univ (fun i _ => hf i)
  simp only [hs, he, integral_const, probReal_univ, one_smul, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  rw [eq_div_iff (Nat.cast_ne_zero.mpr Module.finrank_pos.ne'), mul_comm]
  exact h.symm

end MeasureTheory.Measure
