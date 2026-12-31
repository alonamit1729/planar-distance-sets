module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lifting absolute continuity from fibers to a joint pushforward

The output measure on each fiber may be infinite. No countable
generation or disintegration hypothesis is needed in this direction.
-/

public section

namespace MeasureTheory.Measure

/-- Absolute continuity of the fiber maps almost everywhere implies
absolute continuity of the joint laws when the base is retained. -/
theorem joint_absolutelyContinuous_of_ae_map {T X Y Z : Type*}
    [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    {μ : Measure T} {ν : Measure X} {ρ : Measure Y} [SFinite ρ]
    {f : T × X → Z} {g : T × Y → Z} (hf : Measurable f) (hg : Measurable g)
    (h : ∀ᵐ t ∂μ, ν.map (fun x => f (t,x)) ≪ ρ.map (fun y => g (t,y))) :
    (μ.prod ν).map (fun p => (p.1, f p)) ≪ (μ.prod ρ).map (fun p => (p.1, g p)) := by
  refine AbsolutelyContinuous.mk fun s hs hzero => ?_
  rw [map_apply (measurable_fst.prodMk hg) hs] at hzero
  rw [map_apply (measurable_fst.prodMk hf) hs]
  apply measure_prod_null_of_ae_null ((measurable_fst.prodMk hf) hs)
  filter_upwards [h, measure_ae_null_of_prod_null hzero] with t ht ht'
  have hg' : Measurable (fun y => g (t,y)) := hg.comp measurable_prodMk_left
  have hf' : Measurable (fun x => f (t,x)) := hf.comp measurable_prodMk_left
  have he : ρ.map (fun y => g (t,y)) (Prod.mk t ⁻¹' s) = 0 := by
    rw [map_apply hg' (measurable_prodMk_left hs)]
    exact ht'
  have hv := ht he
  rw [map_apply hf' (measurable_prodMk_left hs)] at hv
  exact hv

end MeasureTheory.Measure
