module

public import Reusable.Probability.ContinuousDensity
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Independent coordinates of a law with a continuous Haar density

The reference measure can have arbitrary normalization. A change of coordinates only
rescales one of the two reference measures in the rectangle identity.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal

namespace ProbabilityTheory

variable {V E F : Type*}
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  [MeasurableSpace V] [BorelSpace V]
  [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
  [MeasurableSpace E] [BorelSpace E] [LocallyCompactSpace E] [SecondCountableTopology E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
  [MeasurableSpace F] [BorelSpace F] [LocallyCompactSpace F] [SecondCountableTopology F]

/-- Independent coordinates of a continuous density with respect to additive Haar measure
force the pointwise rectangle identity in the new coordinates. -/
theorem IndepFun.addHaar_density_rectangle (e : V ≃L[ℝ] E × F)
    {μ P : Measure V} [μ.IsAddHaarMeasure] [IsFiniteMeasure P]
    {f : V → ℝ} (hf : Continuous f) (hn : ∀ z, 0 ≤ f z)
    (hd : P = μ.withDensity fun z => ENNReal.ofReal (f z))
    (hind : IndepFun (fun z => (e z).1) (fun z => (e z).2) P)
    (x x' : E) (y y' : F) :
    f (e.symm (x, y)) * f (e.symm (x', y')) =
    f (e.symm (x, y')) * f (e.symm (x', y)) := by
  let ρ : Measure E := addHaar
  let ν : Measure F := addHaar
  let c := addHaarScalarFactor (μ.map e) (ρ.prod ν)
  have hc : 0 < c := addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  let ρ' := c • ρ
  have : ρ'.IsAddHaarMeasure := IsAddHaarMeasure.nnreal_smul ρ hc.ne'
  have he : μ.map e = ρ'.prod ν := by
    rw [show ρ' = c • ρ from rfl, prod_smul_left]
    exact isAddLeftInvariant_eq_smul _ _
  have hmeas := e.continuous.measurable
  have hg := hf.comp e.symm.continuous
  have hm : Measurable (fun z => ENNReal.ofReal (f (e.symm z))) := hg.measurable.ennreal_ofReal
  have hmap : P.map e = (ρ'.prod ν).withDensity
      (fun z => ENNReal.ofReal (f (e.symm z))) := by
    rw [← he, hd]
    ext s hs
    rw [map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs,
      setLIntegral_map hs hm hmeas]
    simp only [e.symm_apply_apply]
  have : HasPDF (fun z => ((e z).1, (e z).2)) P (ρ'.prod ν) := by
    change HasPDF (⇑e) P (ρ'.prod ν)
    refine ⟨hmeas.aemeasurable, inferInstance, ?_⟩
    rw [hmap]
    exact withDensity_absolutelyContinuous _ _
  exact hind.density_rectangle (μ := ρ') (ν := ν) hg (fun z => hn (e.symm z))
    ((pdf.eq_of_map_eq_withDensity _ hm.aemeasurable).mp hmap) x x' y y'

end ProbabilityTheory
