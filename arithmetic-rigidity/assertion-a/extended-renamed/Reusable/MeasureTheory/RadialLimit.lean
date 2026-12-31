module

public import Reusable.MeasureTheory.ContinuousMappingAE
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Recovering weak convergence from radial rescaling

The rescaling used here is linear in the norm in the denominator.
If the transformed limit gives zero mass to the unit sphere, then
the original laws converge under the same filter. A sequential argument
on the space of probability measures allows arbitrary filters, including
ultrafilters.
-/

public section

open Filter Topology

namespace MeasureTheory.ProbabilityMeasure

/-- The pushforward operation is continuous at a probability that ignores
the discontinuities of a measurable map. Here first countability applies
to the space of source laws, rather than to a chosen indexing filter. -/
theorem continuousAt_map_of_ae_continuousAt
    {X Y : Type*} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    [FirstCountableTopology (ProbabilityMeasure X)]
    [MeasurableSpace Y] [TopologicalSpace Y] [OpensMeasurableSpace Y]
    {g : X → Y} {ν : ProbabilityMeasure X} (hg : Measurable g)
    (hc : ∀ᵐ x ∂(ν : Measure X), ContinuousAt g x) :
    ContinuousAt (fun μ : ProbabilityMeasure X => μ.map g) ν :=
  tendsto_iff_seq_tendsto.mpr fun _ h => tendsto_map_of_ae_continuousAt h hg hc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse radial formula holds on the image, including at the origin. -/
private theorem inv_radial_apply (y : E) :
    (1 - ‖(1 + ‖y‖)⁻¹ • y‖)⁻¹ • ((1 + ‖y‖)⁻¹ • y) = y := by
  have h : 0 < 1 + ‖y‖ := add_pos_of_pos_of_nonneg one_pos (norm_nonneg y)
  have h1 : 1 - (1 + ‖y‖)⁻¹ * ‖y‖ = (1 + ‖y‖)⁻¹ := by
    field_simp
    ring
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h.le),
    h1, inv_inv, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- Recover the original laws from weak convergence under radial scaling
when the boundary has zero probability. The sphere need only be null
for the limiting law. -/
theorem tendsto_of_tendsto_map_radial
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {J : Type*} {l : Filter J} {μ : J → ProbabilityMeasure E}
    {ν : ProbabilityMeasure E}
    (ht : Tendsto (fun n => (μ n).map (fun y => (1 + ‖y‖)⁻¹ • y)) l (𝓝 ν))
    (h : ∀ᵐ y ∂(ν : Measure E), ‖y‖ ≠ 1) :
    Tendsto μ l (𝓝 (ν.map (fun y => (1 - ‖y‖)⁻¹ • y))) := by
  have hf : Measurable (fun y : E => (1 + ‖y‖)⁻¹ • y) :=
    (measurable_const.add measurable_norm).inv.smul measurable_id
  have hg : Measurable (fun y : E => (1 - ‖y‖)⁻¹ • y) :=
    (measurable_const.sub measurable_norm).inv.smul measurable_id
  have hc : ∀ᵐ y ∂(ν : Measure E), ContinuousAt (fun z : E => (1 - ‖z‖)⁻¹ • z) y := by
    filter_upwards [h] with y hy
    exact ((continuousAt_const.sub continuousAt_id.norm).inv₀
      (sub_ne_zero.mpr hy.symm)).smul continuousAt_id
  refine ((continuousAt_map_of_ae_continuousAt hg hc).tendsto.comp ht).congr' ?_
  refine Eventually.of_forall fun n => ?_
  apply ProbabilityMeasure.toMeasure_injective
  simp only [Function.comp_apply, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hg hf, Function.comp_def, inv_radial_apply, Measure.map_id']

end MeasureTheory.ProbabilityMeasure
