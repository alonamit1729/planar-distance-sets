module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# Product measures from centered tests

The second factor of a product can be prescribed by testing only functions
of zero mean under that factor. The first factor is recovered as the actual
first marginal of the joint measure.
-/

public section

open BoundedContinuousFunction

namespace MeasureTheory.Measure

/-- A finite joint measure is the product of its first marginal and a fixed
probability if every bounded continuous test in the first variable integrates
to zero against each centered bounded continuous test in the second. No
hypothesis on the second marginal of the joint measure is required. -/
theorem eq_map_fst_prod_of_integral_centered {T Z : Type*}
    [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] [HasOuterApproxClosed T]
    [TopologicalSpace Z] [MeasurableSpace Z] [BorelSpace Z] [HasOuterApproxClosed Z]
    {ξ : Measure (T × Z)} [IsFiniteMeasure ξ] {σ : Measure Z} [IsProbabilityMeasure σ]
    (h : ∀ (f : T →ᵇ ℝ) (g : Z →ᵇ ℝ), (∫ z, g z ∂σ) = 0 →
      (∫ p, f p.1 * g p.2 ∂ξ) = 0) :
    ξ = (ξ.map Prod.fst).prod σ := by
  refine _root_.Measure.eq_prod_of_integral_mul_boundedContinuousFunction fun f g => ?_
  let m := ∫ z, g z ∂σ
  have hm : (∫ z, (g - const Z m) z ∂σ) = 0 := by
    simp only [sub_apply, const_apply]
    rw [integral_sub (g.integrable σ) (integrable_const _), integral_const, probReal_univ,
      one_smul, sub_self]
  have hf : Integrable (fun p => f p.1) ξ :=
    (f.integrable (ξ.map Prod.fst)).comp_measurable measurable_fst
  have hfg : Integrable (fun p => f p.1 * g p.2) ξ :=
    hf.mul_bdd (g.continuous.measurable.comp measurable_snd).aestronglyMeasurable
      (ae_of_all ξ fun p => g.norm_coe_le_norm p.2)
  have hzero := h f (g - const Z m) hm
  simp only [sub_apply, const_apply, mul_sub] at hzero
  rw [integral_sub hfg (hf.mul_const m), integral_mul_const] at hzero
  rw [integral_map measurable_fst.aemeasurable f.continuous.aestronglyMeasurable]
  exact sub_eq_zero.mp hzero

end MeasureTheory.Measure
