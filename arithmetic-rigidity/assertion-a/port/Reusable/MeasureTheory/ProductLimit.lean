module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd

/-!
# Independence of projected weak limits

Two weak limits may live on different enlarged state spaces. Approximate
factorization of projected tests identifies a product after projection,
including when the joint mass is only asymptotically correct.
-/

public section

open Filter Topology BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

private theorem scale_le_one {A : Type*} [TopologicalSpace A] (f : A →ᵇ ℝ) (x : A) :
    |((‖f‖ + 1)⁻¹ • f) x| ≤ 1 := by
  have hp : 0 < ‖f‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg f) one_pos
  rw [smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hp),
    inv_mul_le_iff₀ hp, mul_one, ← Real.norm_eq_abs]
  exact (f.norm_coe_le_norm _).trans (le_add_of_nonneg_right zero_le_one)

/-- Suppose that two finite measures converge weakly, and two continuous
coordinates of the first asymptotically have the mixed moments of independent
samples of the respective coordinates of the second. The limiting joint
projection is the product of those marginals. It suffices to test against
individual continuous factors bounded in absolute value by one. -/
theorem map_eq_prod_map_of_tendsto_test {J Ω Γ A B : Type*}
    [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
    [TopologicalSpace Γ] [MeasurableSpace Γ] [OpensMeasurableSpace Γ]
    [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A] [HasOuterApproxClosed A]
    [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [HasOuterApproxClosed B]
    {l : Filter J} [l.NeBot]
    {ρ : J → FiniteMeasure Ω} {μ : J → FiniteMeasure Γ}
    {ξ : FiniteMeasure Ω} {ν : FiniteMeasure Γ}
    (hρ : Tendsto ρ l (𝓝 ξ)) (hμ : Tendsto μ l (𝓝 ν))
    {U : Ω → A} {V : Ω → B} {T : Γ → A} {S : Γ → B}
    (hU : Continuous U) (hV : Continuous V) (hT : Continuous T) (hS : Continuous S)
    (ht : ∀ (f : A →ᵇ ℝ) (g : B →ᵇ ℝ), (∀ x, |f x| ≤ 1) → (∀ x, |g x| ≤ 1) →
      Tendsto (fun n => (∫ x, f (U x) * g (V x) ∂(ρ n : Measure Ω)) -
        (∫ y, f (T y) ∂(μ n : Measure Γ)) * (∫ y, g (S y) ∂(μ n : Measure Γ))) l (𝓝 0)) :
    (ξ : Measure Ω).map (fun x => (U x, V x)) =
      ((ν : Measure Γ).map T).prod ((ν : Measure Γ).map S) := by
  have eq (f : A →ᵇ ℝ) (g : B →ᵇ ℝ) (hf : ∀ x, |f x| ≤ 1) (hg : ∀ x, |g x| ≤ 1) :
      (∫ x, f (U x) * g (V x) ∂(ξ : Measure Ω)) =
      (∫ y, f (T y) ∂(ν : Measure Γ)) * (∫ y, g (S y) ∂(ν : Measure Γ)) := by
    have hp := tendsto_iff_forall_integral_tendsto.mp hρ
      (f.compContinuous ⟨U,hU⟩ * g.compContinuous ⟨V,hV⟩)
    have h₁ := tendsto_iff_forall_integral_tendsto.mp hμ (f.compContinuous ⟨T,hT⟩)
    have h₂ := tendsto_iff_forall_integral_tendsto.mp hμ (g.compContinuous ⟨S,hS⟩)
    exact sub_eq_zero.mp (tendsto_nhds_unique (hp.sub (h₁.mul h₂)) (ht f g hf hg))
  refine _root_.Measure.eq_prod_of_integral_mul_boundedContinuousFunction fun f g => ?_
  have hfg : Measurable (fun p : A × B => f p.1 * g p.2) :=
    (f.continuous.measurable.comp measurable_fst).mul
      (g.continuous.measurable.comp measurable_snd)
  rw [integral_map (hU.measurable.prodMk hV.measurable).aemeasurable hfg.aestronglyMeasurable,
    integral_map hT.measurable.aemeasurable f.continuous.aestronglyMeasurable,
    integral_map hS.measurable.aemeasurable g.continuous.aestronglyMeasurable]
  have h := eq _ _ (scale_le_one f) (scale_le_one g)
  have hf := (inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg f) one_pos)).ne'
  have hg := (inv_pos.mpr (add_pos_of_nonneg_of_pos (norm_nonneg g) one_pos)).ne'
  simp only [smul_apply, smul_eq_mul, mul_mul_mul_comm (‖f‖ + 1)⁻¹ _ (‖g‖ + 1)⁻¹ _,
    integral_const_mul] at h
  exact mul_left_cancel₀ (mul_ne_zero hf hg) h

end MeasureTheory.FiniteMeasure
