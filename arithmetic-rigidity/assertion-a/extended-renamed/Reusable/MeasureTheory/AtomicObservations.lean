module

public import Reusable.MeasureTheory.RecordedAtoms

/-!
# Finite mixtures of observations

Apply the two-coordinate recording formula to a single observation in
its range. The result also assigns full mass to every measurable set
containing the range, without a measurability assumption on the range.
-/

@[expose] public section

open BoundedContinuousFunction Set

namespace MeasureTheory.FiniteMeasure

variable {Ω ι X : Type*} [MeasurableSpace Ω] [Fintype ι]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- A subprobability measure which records a finite family of weighted
observations, with an explicit test formula and a support property. -/
structure Observes (ξ : FiniteMeasure X) (μ : ProbabilityMeasure Ω)
    (w : Ω → ι → ℝ) (x : Ω → ι → X) : Prop where
  bound : ξ.mass ≤ 1
  integral : ∀ g : X →ᵇ ℝ, (∫ z, g z ∂(ξ : Measure X)) =
    ∫ y, ∑ i, w y i * g (x y i) ∂(μ : Measure Ω)
  support : ∀ s : Set X, MeasurableSet s → (∀ y i, x y i ∈ s) →
    ∀ᵐ z ∂(ξ : Measure X), z ∈ s

/-- Existence of a finite observation law with both the test formula
and support conclusion. All atoms can have weight zero. -/
theorem exists_observes (μ : ProbabilityMeasure Ω) {w : Ω → ι → ℝ}
    {x : Ω → ι → X} (hx : ∀ i, Measurable fun y => x y i)
    (hw : ∀ i, Measurable fun y => w y i) (hp : ∀ y i, 0 ≤ w y i)
    (h1 : ∀ y, ∑ i, w y i ≤ 1) :
    ∃ ξ : FiniteMeasure X, ξ.Observes μ w x := by
  let s := range (fun p : Ω × ι => x p.1 p.2)
  let z := fun y i => (⟨x y i, (show x y i ∈ s from ⟨(y,i),rfl⟩)⟩ : s)
  obtain ⟨η,hη⟩ := exists_recorded_atoms μ (z := z) (w := w)
    (measurable_const (a := ())) (fun i => (hx i).subtype_mk) hw hp h1
  let p := fun t : Unit × s => t.2.val
  have hpm : Measurable p := measurable_subtype_coe.comp measurable_snd
  let ξ := η.map p
  have he (g : X →ᵇ ℝ) : (∫ u, g u ∂(ξ : Measure X)) =
      ∫ y, ∑ i, w y i * g (x y i) ∂(μ : Measure Ω) := by
    unfold ξ
    rw [toMeasure_map, integral_map hpm.aemeasurable g.continuous.aestronglyMeasurable]
    have h := hη (const _ 1) (g.compContinuous ⟨Subtype.val,continuous_subtype_val⟩)
    simp only [const_apply, one_mul, compContinuous_apply] at h
    exact h
  refine ⟨ξ,?_,he,?_⟩
  · have h := he (const X 1)
    simp only [const_apply, mul_one, integral_const, smul_eq_mul,
      measureReal_eq_coe_coeFn] at h
    apply NNReal.coe_le_coe.mp
    rw [mass, h, NNReal.coe_one]
    have hi := integral_mono_of_nonneg (μ := (μ : Measure Ω))
      (ae_of_all _ fun y => Finset.sum_nonneg (fun i _ => hp y i))
      (integrable_const (1 : ℝ)) (ae_of_all _ h1)
    simpa only [integral_const, probReal_univ, one_smul] using hi
  · intro t ht h
    apply (ae_map_iff hpm.aemeasurable ht).mpr
    refine ae_of_all _ fun u => ?_
    obtain ⟨⟨y,i⟩,hy⟩ := u.2.2
    change u.2.val ∈ t
    rw [← hy]
    exact h y i

end MeasureTheory.FiniteMeasure
