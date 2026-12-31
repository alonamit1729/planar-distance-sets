module

public import Reusable.MeasureTheory.ConcentratedCoupling

/-!
# Identification by normalized radial integrals

If a family of kernels concentrates off the diagonal and has constant
mass one under a probability measure, that measure equals any probability
law whose isometries act transitively. Fubini transfers normalization from
the unknown measure to the homogeneous reference.
-/

public section

namespace MeasureTheory.Measure

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
  {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Identification by a concentrating family of normalized radial profiles.
There is no prescribed volume growth or dimension for the space. -/
theorem eq_of_radial_mass_one
    (hi : ∀ x y : X, ∃ e : X → X, Isometry e ∧ MeasurePreserving e ν ν ∧ e x = y)
    (h : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∃ k : ℝ → ℝ, Continuous k ∧ (∀ r, 0 ≤ k r) ∧
      (∀ y, (∫ x, k (dist x y) ∂μ) = 1) ∧ (∀ r, δ ≤ r → k r ≤ ε)) : μ = ν := by
  apply ext_of_concentrated_couplings
  intro δ ε hδ hε
  obtain ⟨k,hk,hn,hm,ht⟩ := h δ ε hδ hε
  let F := fun z : X × X => k (dist z.1 z.2)
  have hc : Continuous F := hk.comp continuous_dist
  refine ⟨F,hc,fun _ => hn _,?_,hm,fun _ _ => ht _⟩
  intro x
  have ht' (y : X) : (∫ z, F (x,z) ∂ν) = ∫ z, F (y,z) ∂ν := by
    obtain ⟨e,he,hp,rfl⟩ := hi x y
    have hf : Continuous (fun z => F (e x,z)) := hc.comp (continuous_const.prodMk continuous_id)
    have hm' : Integrable (fun z => F (e x,z)) (ν.map e) := by
      rw [hp.map_eq]
      exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have heq := integral_map hp.aemeasurable hm'.aestronglyMeasurable
    rw [hp.map_eq] at heq
    simpa only [F,he.dist_eq] using heq.symm
  have hF : Integrable F (μ.prod ν) := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    _ = ∫ _ : X, (∫ z, F (x,z) ∂ν) ∂μ := by simp
    _ = ∫ y, (∫ z, F (y,z) ∂ν) ∂μ := integral_congr_ae (ae_of_all _ ht')
    _ = ∫ y, (∫ z, F (z,y) ∂μ) ∂ν := (integral_prod F hF).symm.trans (integral_prod_symm F hF)
    _ = 1 := by simp only [F,hm,integral_const,probReal_univ,one_smul]

end MeasureTheory.Measure
