module

public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Weighted marginal of a kernel product with an independent parameter

Integrate out the kernel coordinate in a joint density, retaining the
independent parameter and the base coordinate in this order.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]

/-- Integrating a density over the kernel coordinate is jointly measurable
in the extra parameter and the base point. -/
theorem measurable_weighted_marginal (κ : Kernel X Y) [IsSFiniteKernel κ]
    {w : (X × Y) × T → ENNReal} (hw : Measurable w) :
    Measurable (fun p : T × X => ∫⁻ y, w ((p.2, y), p.1) ∂κ p.2) := by
  exact Measurable.lintegral_kernel_prod_right
    (κ := κ.comap (Prod.snd : T × X → X) measurable_snd)
    (f := fun p y => w ((p.2, y), p.1))
    (hw.comp ((measurable_fst.snd.prodMk measurable_snd).prodMk measurable_fst.fst))

/-- Project a weighted kernel product with an independent factor onto the
factor and base. The density may be infinite and need not integrate to one. -/
theorem map_weighted_marginal (ν : Measure X) [SFinite ν]
    (κ : Kernel X Y) [IsSFiniteKernel κ] (σ : Measure T) [SFinite σ]
    {w : (X × Y) × T → ENNReal} (hw : Measurable w) :
    (((ν ⊗ₘ κ).prod σ).withDensity w).map (fun p => (p.2, p.1.1)) =
      (σ.prod ν).withDensity (fun p => ∫⁻ y, w ((p.2, y), p.1) ∂κ p.2) := by
  have hm : Measurable fun p : (X × Y) × T => (p.2, p.1.1) :=
    measurable_snd.prodMk measurable_fst.fst
  refine Measure.ext fun s hs => ?_
  rw [map_apply hm hs, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs,
    lintegral_prod_symm _ (hw.indicator (hm hs)).aemeasurable,
    lintegral_prod _ ((measurable_weighted_marginal κ hw).indicator hs).aemeasurable]
  refine lintegral_congr fun t => ?_
  refine (lintegral_compProd (μ := ν) (κ := κ)
    ((hw.indicator (hm hs)).comp (measurable_prodMk_right (y := t)))).trans ?_
  refine lintegral_congr fun x => ?_
  by_cases h : (t, x) ∈ s <;> simp [Set.indicator, h]

end MeasureTheory.Measure
