module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Replacing a common input by independent inputs in a pair law

A pair of observations includes their independent tags. When the law
is mutually absolutely continuous with a product of two copies of a
reference probability, the null sets are unchanged if the common
input is replaced by two independent inputs. The tags are retained.
-/

public section

namespace MeasureTheory.Measure

/-- Interchanging the two middle coordinates of a product of two
product measures preserves the four factors in their new order. -/
theorem measurePreserving_swap_middle {A B C D : Type*}
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun p : (A × B) × C × D => ((p.1.1,p.2.1),p.1.2,p.2.2))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h₁ := measurePreserving_prodAssoc a b (c.prod d)
  have h₂ := (measurePreserving_prodAssoc b c d).symm _
  have h₃ := (measurePreserving_swap (μ := b) (ν := c)).prod (MeasurePreserving.id d)
  have h₄ := measurePreserving_prodAssoc c b d
  have h₅ := (measurePreserving_prodAssoc a c (b.prod d)).symm _
  exact h₅.comp (((MeasurePreserving.id a).prod (h₄.comp (h₃.comp h₂))).comp h₁)

/-- Suppose independently sampled tags and a common input give a law of
two tagged outputs equivalent to a product of identical probabilities.
Then keeping the two tags and resampling the input independently on each
side gives a law equivalent to the original one. No continuity of the
observation map or regularity of the underlying spaces is needed. -/
theorem tagged_pair_ac {T X Z : Type*} [MeasurableSpace T] [MeasurableSpace X]
    [MeasurableSpace Z] {μ : Measure T} {ν : Measure X} {γ : Measure (T × Z)}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure γ]
    {f : T × X → Z} (hf : Measurable f)
    (h₁ : ((μ.prod μ).prod ν).map (fun p =>
      ((p.1.1,f (p.1.1,p.2)),(p.1.2,f (p.1.2,p.2)))) ≪ γ.prod γ)
    (h₂ : γ.prod γ ≪ ((μ.prod μ).prod ν).map (fun p =>
      ((p.1.1,f (p.1.1,p.2)),(p.1.2,f (p.1.2,p.2))))) :
    let A := ((μ.prod μ).prod ν).map (fun p => (p.1, f (p.1.1,p.2), f (p.1.2,p.2)))
    let B := ((μ.prod μ).prod (ν.prod ν)).map
      (fun p => (p.1,f (p.1.1,p.2.1),f (p.1.2,p.2.2)))
    A ≪ B ∧ B ≪ A := by
  let g (p : T × X) := (p.1,f p)
  let F (p : (T × T) × X) := (g (p.1.1,p.2), g (p.1.2,p.2))
  let s (p : (T × Z) × T × Z) := ((p.1.1,p.2.1),p.1.2,p.2.2)
  have hg : Measurable g := measurable_fst.prodMk hf
  have hF : Measurable F :=
    (hg.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (hg.comp (measurable_fst.snd.prodMk measurable_snd))
  have hs : Measurable s := (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
    (measurable_fst.snd.prodMk measurable_snd.snd)
  change ((μ.prod μ).prod ν).map F ≪ γ.prod γ at h₁
  change γ.prod γ ≪ ((μ.prod μ).prod ν).map F at h₂
  -- Project to one tag and its observation.
  have hm : (((μ.prod μ).prod ν).map F).map Prod.fst = (μ.prod ν).map g := by
    have hp := (measurePreserving_fst (μ := μ) (ν := μ)).prod (MeasurePreserving.id ν)
    rw [map_map measurable_fst hF]
    exact (map_map hg hp.measurable).symm.trans (congrArg (map g) hp.map_eq)
  have e₁ := h₁.map measurable_fst
  have e₂ := h₂.map measurable_fst
  rw [hm, map_fst_prod, measure_univ, one_smul] at e₁ e₂
  -- Tensor the marginal comparisons, then place both tags first.
  have h := (h₁.trans (e₂.prod e₂)).map hs
  have h' := ((e₁.prod e₁).trans h₂).map hs
  have hB : (((μ.prod ν).map g).prod ((μ.prod ν).map g)).map s =
      ((μ.prod μ).prod (ν.prod ν)).map
        (fun p => (p.1,f (p.1.1,p.2.1),f (p.1.2,p.2.2))) := by
    have hp := measurePreserving_swap_middle μ ν μ ν
    rw [map_prod_map _ _ hg hg, map_map hs (hg.prodMap hg), ← hp.map_eq]
    exact (map_map (measurable_fst.prodMk
      ((hf.comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
        (hf.comp (measurable_fst.snd.prodMk measurable_snd.snd)))) hp.measurable).symm
  rw [hB, map_map hs hF] at h h'
  exact ⟨h,h'⟩

end MeasureTheory.Measure
