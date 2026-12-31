module

public import Reusable.MeasureTheory.TaggedPair
import Reusable.MeasureTheory.FiberAbsoluteContinuity

/-!
# Equivalence to the product of two projections for almost every pair of tags
-/

public section

namespace MeasureTheory.Measure

/-- If two tagged observations from a common sample are equivalent in law
to a product, their joint fiber law is equivalent to the product of the
actual marginal pushforwards for almost every pair of tags. Neither a
regular conditional distribution nor any positivity bound is assumed. -/
theorem ae_tagged_pair_equiv {T X Z : Type*} [MeasurableSpace T] [MeasurableSpace X]
    [MeasurableSpace Z] [MeasurableSpace.CountablyGenerated Z]
    {μ : Measure T} {ν : Measure X} {γ : Measure (T × Z)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    {f : T × X → Z} (hf : Measurable f)
    (h₁ : ((μ.prod μ).prod ν).map (fun p =>
      ((p.1.1,f (p.1.1,p.2)),(p.1.2,f (p.1.2,p.2)))) ≪ γ.prod γ)
    (h₂ : γ.prod γ ≪ ((μ.prod μ).prod ν).map (fun p =>
      ((p.1.1,f (p.1.1,p.2)),(p.1.2,f (p.1.2,p.2))))) :
    ∀ᵐ p ∂μ.prod μ,
      let A := ν.map (fun x => (f (p.1,x), f (p.2,x)))
      let B := (ν.map (fun x => f (p.1,x))).prod (ν.map (fun x => f (p.2,x)))
      A ≪ B ∧ B ≪ A := by
  obtain ⟨h,k⟩ := tagged_pair_ac hf h₁ h₂
  have hF : Measurable (fun p : (T × T) × X => (f (p.1.1,p.2),f (p.1.2,p.2))) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  have hG : Measurable (fun p : (T × T) × X × X => (f (p.1.1,p.2.1),f (p.1.2,p.2.2))) :=
    (hf.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
      (hf.comp (measurable_fst.snd.prodMk measurable_snd.snd))
  filter_upwards [ae_map_absolutelyContinuous_of_joint hF hG h,
    ae_map_absolutelyContinuous_of_joint hG hF k] with p hp hq
  have hm (t : T) : Measurable (fun x => f (t,x)) := hf.comp measurable_prodMk_left
  dsimp only
  rw [map_prod_map ν ν (hm p.1) (hm p.2)]
  exact ⟨hp,hq⟩

end MeasureTheory.Measure
