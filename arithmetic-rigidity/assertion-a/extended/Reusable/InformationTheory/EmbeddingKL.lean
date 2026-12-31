module

public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy under measurable embeddings
-/

public section

open MeasureTheory InformationTheory

/-- A common measurable embedding preserves relative entropy of finite
measures, including when the divergence is infinite. No standard Borel
assumptions or measurable extensions of the inverse are needed. -/
theorem MeasurableEmbedding.klDiv_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : α → β} (hf : MeasurableEmbedding f) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map f) (ν.map f) = klDiv μ ν := by
  by_cases h : μ ≪ ν
  · rw [klDiv_eq_lintegral_klFun_of_ac (hf.absolutelyContinuous_map h),
      klDiv_eq_lintegral_klFun_of_ac h, hf.lintegral_map]
    apply lintegral_congr_ae
    filter_upwards [hf.rnDeriv_map μ ν] with x hx
    exact congrArg (fun r : ENNReal => ENNReal.ofReal (klFun r.toReal)) hx
  · rw [klDiv_of_not_ac h]
    apply klDiv_of_not_ac
    intro hm
    apply h
    intro s hs
    have hn : ν.map f (f '' s) = 0 := by rw [hf.map_apply, hf.injective.preimage_image, hs]
    have hz := hm hn
    rwa [hf.map_apply, hf.injective.preimage_image] at hz
