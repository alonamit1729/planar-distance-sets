module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Centered tests of conditional finite measures

When the law of the conditioning variable varies, convergence in outer
probability to a fixed law is still enough to make all bounded mixed
moments with centered continuous tests vanish.
-/

public section

open Filter Topology

namespace MeasureTheory.FiniteMeasure

variable {J Ω Z : Type*} [MeasurableSpace Ω] [TopologicalSpace Z]
  [MeasurableSpace Z] [OpensMeasurableSpace Z] {l : Filter J}

/-- A bounded multiplier depending on all the conditioning information
is permitted. Only the mass is bounded, with no density bound or common
support hypothesis. The probability of a bad set is its outer measure.
The estimate holds even with the convention for undefined integrals. -/
theorem tendsto_integral_mul_of_centered {μ : J → ProbabilityMeasure Ω}
    {ν : J → Ω → FiniteMeasure Z} {σ : FiniteMeasure Z}
    (hm : ∀ i y, (ν i y : Measure Z).real Set.univ ≤ 1)
    (hc : ∀ U ∈ 𝓝 σ, Tendsto (fun i => (μ i : Measure Ω).real {y | ν i y ∉ U}) l (𝓝 0))
    {g : BoundedContinuousFunction Z ℝ} (hg : (∫ z, g z ∂(σ : Measure Z)) = 0)
    {f : J → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) (hf : ∀ i y, ‖f i y‖ ≤ C) :
    Tendsto (fun i => ∫ y, f i y * (∫ z, g z ∂(ν i y : Measure Z))
      ∂(μ i : Measure Ω)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := ε / 2 / (C + 1)
  have hr : 0 < r := by unfold r; positivity
  have hr' : C * r ≤ ε / 2 := by
    have h : (C + 1) * r = ε / 2 := mul_div_cancel₀ _ (by positivity)
    linarith only [h,hr]
  let U := {ρ : FiniteMeasure Z | ‖∫ z, g z ∂(ρ : Measure Z)‖ < r}
  have hU : U ∈ 𝓝 σ :=
    (continuous_integral_boundedContinuousFunction g).norm.continuousAt.eventually_lt_const
      (by simpa only [hg,norm_zero] using hr)
  let M := C * ‖g‖
  have ht : Tendsto (fun i => (μ i : Measure Ω).real {y | ν i y ∉ U} * M) l (𝓝 0) := by
    simpa only [zero_mul] using (hc U hU).mul_const M
  filter_upwards [ht.eventually_lt_const (half_pos hε)] with i hi
  let m := (μ i : Measure Ω)
  let s := toMeasurable m {y | ν i y ∉ U}
  have hs : MeasurableSet s := measurableSet_toMeasurable _ _
  have hM : m.real s * M < ε / 2 := by
    unfold Measure.real s
    rw [measure_toMeasurable]
    exact hi
  have h₁ : Integrable (fun _ : Ω => ε/2) m := integrable_const _
  have h₂ : Integrable (s.indicator (fun _ : Ω => M)) m :=
    (integrable_const _).indicator hs
  rw [dist_zero_right]
  apply lt_of_le_of_lt (norm_integral_le_of_norm_le (h₁.add h₂) ?_)
  · rw [integral_add' h₁ h₂, integral_const, probReal_univ, one_smul,
      integral_indicator_const _ hs, smul_eq_mul]
    linarith only [hM]
  refine ae_of_all _ fun y => ?_
  rw [Pi.add_apply, norm_mul]
  apply (mul_le_mul_of_nonneg_right (hf i y) (norm_nonneg _)).trans
  by_cases hy : y ∈ s
  · rw [Set.indicator_of_mem hy]
    have hb : ‖∫ z, g z ∂(ν i y : Measure Z)‖ ≤ ‖g‖ :=
      (norm_integral_le_of_norm_le_const (ae_of_all _ g.norm_coe_le_norm)).trans
        (mul_le_of_le_one_right (norm_nonneg _) (hm i y))
    exact (mul_le_mul_of_nonneg_left hb hC).trans (le_add_of_nonneg_left (half_pos hε).le)
  · rw [Set.indicator_of_notMem hy, add_zero]
    have hu : ν i y ∈ U := by
      by_contra hh
      exact hy (subset_toMeasurable m {y | ν i y ∉ U} (show ν i y ∉ U from hh))
    exact (mul_le_mul_of_nonneg_left (le_of_lt hu) hC).trans hr'

end MeasureTheory.FiniteMeasure
