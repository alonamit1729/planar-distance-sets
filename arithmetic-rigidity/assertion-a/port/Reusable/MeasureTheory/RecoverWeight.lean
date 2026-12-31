module

public import Reusable.MeasureTheory.FiberDensityMap

/-!
# Recovering a marginal from a reweighted statistic

The statistic need not determine the sample. It suffices to reconstruct
the requested marginal and the weight almost everywhere.
-/

public section
namespace MeasureTheory.Measure

/-- Undo a positive finite weight after observing a statistic from which
the weight's argument can be reconstructed. -/
theorem map_recover_withDensity_inv {X Y Z : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z] {μ : Measure X}
    {f : X → Z} {r : Z → Y} {g : X → Y} {k : Y → ENNReal}
    (hf : Measurable f) (hr : Measurable r) (hg : Measurable g) (hk : Measurable k)
    (he : ∀ᵐ x ∂μ, r (f x) = g x)
    (hp : ∀ᵐ x ∂μ, k (g x) ≠ 0 ∧ k (g x) ≠ ⊤) :
    (((μ.withDensity (k ∘ g)).map f).map r).withDensity k⁻¹ = μ.map g := by
  have hm : r ∘ f =ᵐ[μ.withDensity (k ∘ g)] g :=
    (withDensity_absolutelyContinuous _ _).ae_le he
  rw [map_map hr hf, map_congr hm, ← map_withDensity_comp _ hg hk.inv,
    ← withDensity_mul _ (hk.comp hg) (hk.inv.comp hg)]
  have e : (k ∘ g) * (k⁻¹ ∘ g) =ᵐ[μ] 1 :=
    hp.mono fun _ hx => ENNReal.mul_inv_cancel hx.1 hx.2
  rw [withDensity_congr_ae e, withDensity_one]

end MeasureTheory.Measure
