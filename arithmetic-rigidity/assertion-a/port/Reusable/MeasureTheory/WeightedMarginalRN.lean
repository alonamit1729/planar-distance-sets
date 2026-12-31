module

public import Reusable.MeasureTheory.WeightedMarginal
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Density of a weighted marginal after changing base measure

Identify the density with respect to a dominating base measure. The
exceptional set in the independent parameter may depend on the base point.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

variable {X Y T : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace T]

/-- A density representing the weighted marginal agrees almost everywhere
with the conditional integral times the Radon–Nikodym derivative on the base.
No integrability or positivity condition on the weights is required. -/
theorem ae_of_weighted_marginal (ν τ : Measure X) [SigmaFinite ν] [SigmaFinite τ]
    (κ : Kernel X Y) [IsSFiniteKernel κ] (σ : Measure T) [SigmaFinite σ] (hν : ν ≪ τ)
    {w : (X × Y) × T → ENNReal} (hw : Measurable w) {g : T × X → ENNReal} (hg : Measurable g)
    (he : (σ.prod τ).withDensity g =
      (((ν ⊗ₘ κ).prod σ).withDensity w).map (fun p => (p.2, p.1.1))) :
    ∀ᵐ x ∂τ, ∀ᵐ t ∂σ, g (t, x) = ν.rnDeriv τ x * ∫⁻ y, w ((x, y), t) ∂κ x := by
  have hd : Measurable (fun p : T × X => ν.rnDeriv τ p.2) :=
    (measurable_rnDeriv ν τ).comp measurable_snd
  have hm := measurable_weighted_marginal κ hw
  have hprod : (σ.prod τ).withDensity (fun p => ν.rnDeriv τ p.2) = σ.prod ν := by
    rw [← prod_withDensity_right (measurable_rnDeriv ν τ), withDensity_rnDeriv_eq ν τ hν]
  rw [map_weighted_marginal ν κ σ hw, ← hprod, ← withDensity_mul _ hd hm] at he
  have hae := (withDensity_eq_iff_of_sigmaFinite hg.aemeasurable (hd.mul hm).aemeasurable).mp he
  exact ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae hae)

end MeasureTheory.Measure
