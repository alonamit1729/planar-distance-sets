module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.Composition.Prod
import Reusable.MeasureTheory.FiberAbsoluteContinuity

/-!
# Measure classes under a family of shears

If applying a shear to a product measure gives a measure equivalent to
another product, its fibers are mutually absolutely continuous almost
everywhere. Comparing two fibers of the same shear produces a translation.
The absolute continuity test for that translation is jointly measurable,
so the order of the two almost-everywhere assertions can be reversed.
-/

public section

open ProbabilityTheory

namespace MeasureTheory.Measure

/-- Measurability of absolute continuity of a parametrized image measure
with respect to a fixed measure. -/
theorem measurableSet_map_fiber_absolutelyContinuous {T X Y : Type*}
    [MeasurableSpace T] [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace.CountableOrCountablyGenerated T Y] {f : T × X → Y}
    (hf : Measurable f) (ν : Measure X) (ρ : Measure Y) [IsFiniteMeasure ν]
    [IsFiniteMeasure ρ] :
    MeasurableSet {t : T | ν.map (fun x => f (t,x)) ≪ ρ} := by
  have h := Kernel.measurableSet_absolutelyContinuous
    ((Kernel.id ×ₖ Kernel.const T ν).map f) (Kernel.const T ρ)
  simp only [Kernel.map_apply _ hf, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, dirac_prod, map_map hf measurable_prodMk_left] at h
  exact h

variable {K V : Type*} [Field K] [MeasurableSpace K] [AddCommGroup V] [Module K V]
  [MeasurableSpace V] [MeasurableSpace.CountablyGenerated V]
  [MeasurableAdd₂ V] [MeasurableSub₂ V] [MeasurableSMul₂ K V]
  {μ ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

private theorem shear_fixed {s t : K} (ht : t ≠ 0) {η : Measure V} [IsProbabilityMeasure η]
    (h₁ : (μ.prod ν).map (fun p => (p.1, s • p.1 + t • p.2)) ≪ μ.prod η)
    (h₂ : μ.prod η ≪ (μ.prod ν).map (fun p => (p.1, s • p.1 + t • p.2))) :
    ∀ᵐ p ∂μ.prod μ, ν.map (fun x => (s / t) • (p.1 - p.2) + x) ≪ ν := by
  have hf : Measurable (fun p : V × V => s • p.1 + t • p.2) :=
    (measurable_const.smul measurable_fst).add (measurable_const.smul measurable_snd)
  have hg : Measurable (fun p : V × V => p.2) := measurable_snd
  have e : (μ.prod η).map (fun p => (p.1,p.2)) = μ.prod η := map_id'
  rw [← e] at h₁ h₂
  have ha := ae_map_absolutelyContinuous_of_joint hf hg h₁
  have hb := ae_map_absolutelyContinuous_of_joint hg hf h₂
  have hL := (measurePreserving_fst (μ := μ) (ν := μ)).quasiMeasurePreserving.ae ha
  have hR := (measurePreserving_snd (μ := μ) (ν := μ)).quasiMeasurePreserving.ae hb
  filter_upwards [hL,hR] with p hl hr
  let g (v : V) := t⁻¹ • (v - s • p.2)
  have hm : Measurable g := measurable_const.smul (measurable_id.sub measurable_const)
  have hc := (hl.trans hr).map hm
  have hM (a : V) : Measurable (fun x : V => s • a + t • x) :=
    measurable_const.add (measurable_const.smul measurable_id)
  have e₁ : g ∘ (fun x : V => s • p.1 + t • x) =
      (fun x => (s / t) • (p.1 - p.2) + x) := by
    funext x
    simp only [Function.comp_apply, g, add_sub_right_comm, smul_add, inv_smul_smul₀ ht,
      ← smul_sub, smul_smul, div_eq_mul_inv, mul_comm t⁻¹ s]
  have e₂ : g ∘ (fun x : V => s • p.2 + t • x) = id := by
    funext x
    simp only [Function.comp_apply, g, add_sub_cancel_left, inv_smul_smul₀ ht, id_eq]
  rw [map_map hm (hM p.1), map_map hm (hM p.2), e₁, e₂, map_id] at hc
  exact hc

/-- Almost every difference of two first coordinates gives a translation
preserving absolute continuity of the second law for almost every shear
parameter. The auxiliary product factor may depend nonmeasurably on the
parameter. -/
theorem ae_ac_smul_sub_of_shear [MeasurableDiv₂ K] {W : Type*} [MeasurableSpace W]
    {σ : Measure W} [SFinite σ] {s t : W → K} (hs : Measurable s) (ht : Measurable t)
    (h : ∀ᵐ w ∂σ, t w ≠ 0 ∧ ∃ η : Measure V, IsProbabilityMeasure η ∧
      (μ.prod ν).map (fun p => (p.1,s w • p.1 + t w • p.2)) ≪ μ.prod η ∧
      μ.prod η ≪ (μ.prod ν).map (fun p => (p.1,s w • p.1 + t w • p.2))) :
    ∀ᵐ p ∂μ.prod μ, ∀ᵐ w ∂σ, ν.map (fun x => (s w / t w) • (p.1 - p.2) + x) ≪ ν := by
  have hm : Measurable (fun p : (W × V × V) × V =>
      (s p.1.1 / t p.1.1) • (p.1.2.1 - p.1.2.2) + p.2) :=
    (((hs.div ht).comp measurable_fst.fst).smul
      (measurable_fst.snd.fst.sub measurable_fst.snd.snd)).add measurable_snd
  apply (ae_ae_comm (p := fun w (p : V × V) =>
      ν.map (fun x => (s w / t w) • (p.1 - p.2) + x) ≪ ν)
    (measurableSet_map_fiber_absolutelyContinuous hm ν ν)).mp
  filter_upwards [h] with w hw
  obtain ⟨hn,η,hη,h₁,h₂⟩ := hw
  exact shear_fixed hn h₁ h₂

end MeasureTheory.Measure
