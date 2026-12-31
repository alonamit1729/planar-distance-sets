module

public import Application.EndpointInformation
public import Reusable.InformationTheory.TestKL

/-!
# Endpoint independence tests after a common affine normalization

The product comparison in the finite-list inequality can use arbitrary
normalized reference densities. If its cost tends to zero, the transformed
endpoint law must still approach the product of its own marginals. The
bound is uniform in the affine changes and in all bounded measurable tests.
-/

public section

open MeasureTheory Real InformationTheory

namespace PriceEntropy

variable {K ι : Type*} [RCLike K] [Fintype ι]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- Comparison with the product of the true marginal laws of the
transformed linear endpoints. The references in `I` need not be the
original marginals. No condition number enters the bound. -/
theorem BlockReference.affine_endpoint_test {M : ℝ} {u : ι → V} {X C : EndPt}
    {a : ι → V → ℝ} {b c : V → ℝ} (h : BlockReference M u X C a b c)
    {f : Y → ℝ} (hf : Integrable f) (hf₀ : ∀ y, 0 < f y) (hf1 : (∫ y, f y) = 1)
    (hI : Integrable (fun y => f y * log (f y / (b (X y) * c (C y)))))
    {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0) (T : Y) :
    let P := volume.withDensity (fun y => ENNReal.ofReal (f y))
    let ν := P.map (affineColumns A R T)
    let e := columnsLinearEquiv hA hR
    let X' := X.comp e.symm.toLinearMap
    let C' := C.comp e.symm.toLinearMap
    let I := ∫ y, f y * log (f y / (b (X y) * c (C y)))
    Function.Bijective (X'.prod C') ∧ 0 ≤ I ∧
    ∀ H : Y → ℝ, Measurable H → (∀ z, |H z| ≤ 1) →
      |(∫ z, H (X' z,C' z) ∂ν) - ∫ z, H z ∂(ν.map X').prod (ν.map C')| ≤ 3 * √(2 * I) := by
  intro P ν e X' C' I
  obtain ⟨hi,hk⟩ := h.endpoint_klDiv hf hf₀ hf1 hI
  refine ⟨(affine_endpoint_transport hA hR T h.orthogonal).1,hi,?_⟩
  intro H hm hb
  let B := volume.withDensity (fun s => ENNReal.ofReal (b s))
  let D := volume.withDensity (fun s => ENNReal.ofReal (c s))
  let F := fun y => (X y, C y)
  let J := P.map F
  let d := Homeomorph.addRight (X' T)
  let g := Homeomorph.addRight (C' T)
  let r := Prod.map d g
  have hr : Measurable r := d.measurable.prodMap g.measurable
  have hx' : Measurable X' := X'.continuous_of_finiteDimensional.measurable
  have hc' : Measurable C' := C'.continuous_of_finiteDimensional.measurable
  have hF : Measurable F := X.continuous_of_finiteDimensional.measurable.prodMk
    C.continuous_of_finiteDimensional.measurable
  have : IsProbabilityMeasure P := hf.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ fun y => (hf₀ y).le) hf1
  have : IsProbabilityMeasure B := h.first_int.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ fun x => (h.first_pos x).le) h.first_mass
  have : IsProbabilityMeasure D := h.second_int.isProbabilityMeasure_withDensity_ofReal
    (ae_of_all _ fun x => (h.second_pos x).le) h.second_mass
  have : IsProbabilityMeasure J := ⟨by simp [J, Measure.map_apply hF]⟩
  obtain ⟨ex,ec,ep⟩ := affine_endpoint_laws hA hR T X C P
  have ejx : J.map Prod.fst = P.map X := Measure.map_map measurable_fst hF
  have ejc : J.map Prod.snd = P.map C := Measure.map_map measurable_snd hF
  have eh : (∫ z, H (X' z,C' z) ∂ν) = ∫ z, (H ∘ r) z ∂J := by
    rw [← integral_map (hx'.prodMk hc').aemeasurable hm.aestronglyMeasurable,
      ep, integral_map hr.aemeasurable hm.aestronglyMeasurable]
    rfl
  change klDiv J (B.prod D) = ENNReal.ofReal I at hk
  have hk' : klDiv J (B.prod D) ≠ ⊤ := hk.trans_ne ENNReal.ofReal_ne_top
  have ht' := abs_integral_sub_prod_marginals_le hk' (hm.comp hr) (fun z => hb (r z))
  rw [hk, ENNReal.toReal_ofReal hi] at ht'
  rw [eh, ex, ec, ← ejx, ← ejc, Measure.map_prod_map _ _ d.measurable g.measurable,
    integral_map hr.aemeasurable hm.aestronglyMeasurable]
  exact ht'

end PriceEntropy
