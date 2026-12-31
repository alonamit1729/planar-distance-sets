module

public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Transport of densities through a family of measurable maps

One may first change variables separately at each base point and then
integrate over the base. No quotient kernel or disintegration is needed.
-/

public section

open Set

namespace MeasureTheory.Measure

variable {T X Y : Type*} [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]

/-- Weighting the source by a pullback is the same as weighting the image.
This also works for a many-to-one map. -/
theorem map_withDensity_comp (μ : Measure X) {f : X → Y} {d : Y → ENNReal}
    (hf : Measurable f) (hd : Measurable d) :
    (μ.withDensity (d ∘ f)).map f = (μ.map f).withDensity d := by
  ext s hs
  rw [map_apply hf hs, withDensity_apply _ (hf hs), withDensity_apply _ hs,
    setLIntegral_map hs hd hf]
  rfl

/-- Push forward the second coordinate using a family of transformations.
If the fiber laws have given densities for almost all parameters, these
are also the density of the joint image relative to the product reference. -/
theorem map_prod_of_fiber_density {μ : Measure T} {ν : Measure X} {ρ : Measure Y}
    [SFinite ν] [SFinite ρ] {F : T × X → Y} {d : T × Y → ENNReal}
    (hf : Measurable F) (hd : Measurable d)
    (h : ∀ᵐ t ∂μ, ν.map (fun x => F (t,x)) = ρ.withDensity (fun y => d (t,y))) :
    (μ.prod ν).map (fun p => (p.1,F p)) = (μ.prod ρ).withDensity d := by
  ext s hs
  have hm := measurable_fst.prodMk hf
  rw [map_apply hm hs, prod_apply (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator hs, lintegral_prod _ (hd.indicator hs).aemeasurable]
  refine lintegral_congr_ae (h.mono fun t ht => ?_)
  have hs' : MeasurableSet (Prod.mk t ⁻¹' s) := measurable_prodMk_left hs
  have hg : Measurable (fun x => F (t,x)) := hf.comp measurable_prodMk_left
  have he := congrArg (fun m : Measure Y => m (Prod.mk t ⁻¹' s)) ht
  change ν.map (fun x => F (t,x)) (Prod.mk t ⁻¹' s) = (ρ.withDensity (fun y => d (t,y))) (Prod.mk t ⁻¹' s) at he
  rw [map_apply hg hs', withDensity_apply _ hs', ← lintegral_indicator hs'] at he
  exact he

end MeasureTheory.Measure
