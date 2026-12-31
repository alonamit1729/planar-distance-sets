module

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Dominated convergence for squared marginal integrals

A row-wise majorant with square-integrable marginal suffices. Its total
mass can be infinite. Pointwise convergence is needed only almost everywhere
in almost every row.
-/

public section

open Filter Topology

namespace MeasureTheory

/-- Dominated convergence for the integral of the squared norm of a marginal.
This uses mixed integrability, first in degree one and then in degree two. -/
theorem tendsto_integral_sq_norm_marginal
    {S T E : Type*} [MeasurableSpace S] [MeasurableSpace T]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure S} {ν : Measure T} [SFinite ν]
    {F : ℕ → S × T → E} {f : S × T → E} (g : S × T → ℝ)
    (hm : ∀ n, StronglyMeasurable (F n))
    (hi : ∀ᵐ s ∂μ, Integrable (fun t => g (s,t)) ν)
    (hs : Integrable (fun s => (∫ t, g (s,t) ∂ν)^2) μ)
    (hb : ∀ n, ∀ᵐ s ∂μ, ∀ᵐ t ∂ν, ‖F n (s,t)‖ ≤ g (s,t))
    (hl : ∀ᵐ s ∂μ, ∀ᵐ t ∂ν, Tendsto (fun n => F n (s,t)) atTop (𝓝 (f (s,t)))) :
    Tendsto (fun n => ∫ s, ‖∫ t, F n (s,t) ∂ν‖ ^ 2 ∂μ) atTop
      (𝓝 (∫ s, ‖∫ t, f (s,t) ∂ν‖ ^ 2 ∂μ)) := by
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    ((hm n).integral_prod_right'.norm.pow 2).aestronglyMeasurable) hs ?_ ?_
  · intro n
    filter_upwards [hi, hb n] with s hi' hb'
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_of_norm_le hi' hb') _
  · filter_upwards [hi, ae_all_iff.mpr hb, hl] with s hi' hb' hl'
    exact (tendsto_integral_of_dominated_convergence _ (fun n =>
      ((hm n).comp_measurable measurable_prodMk_left).aestronglyMeasurable)
        hi' hb' hl').norm.pow 2

end MeasureTheory
