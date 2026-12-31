module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity
import Reusable.MeasureTheory.FiberDensityMap
import Mathlib.Tactic.Linarith

/-!
# Nonperiodicity of a positive finite density

A nonzero translation carries a suitable half-space strictly into
itself. The intervening open strip has positive measure.
-/

public section

open Set Filter

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A finite measure positive on nonempty open sets cannot be invariant
under any nonzero translation. -/
theorem eq_zero_of_measurePreserving_add_right {ν : Measure E} [IsFiniteMeasure ν]
    [ν.IsOpenPosMeasure] {r : E} (h : MeasurePreserving (· + r) ν ν) : r = 0 := by
  by_contra hr
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℝ hr
  have hm := f.continuous_of_finiteDimensional
  let U := {x : E | 1 / 2 < f x}
  let D := {x : E | -(1 / 2) < f x} ∩ {x | f x < 1 / 2}
  have hu : MeasurableSet U := (isOpen_lt continuous_const hm).measurableSet
  have hd : IsOpen D := (isOpen_lt continuous_const hm).inter (isOpen_lt hm continuous_const)
  have hd' : 0 < ν D := hd.measure_pos ν ⟨0, by simp [D]⟩
  have hs : U ⊆ (· + r) ⁻¹' U := by
    intro x hx
    change 1 / 2 < f (x + r)
    rw [map_add, hf]
    exact lt_trans hx (lt_add_one _)
  have he : ν (((· + r) ⁻¹' U) \ U) = 0 := by
    rw [measure_sdiff hs hu.nullMeasurableSet (measure_ne_top ν _),
      h.measure_preimage hu.nullMeasurableSet, tsub_self]
  apply hd'.ne'
  refine measure_mono_null ?_ he
  rintro x ⟨hx, hx'⟩
  change f x < 1 / 2 at hx'
  refine ⟨?_, not_lt_of_ge hx'.le⟩
  change 1 / 2 < f (x + r)
  rw [map_add, hf]
  change -(1 / 2) < f x at hx
  linarith

/-- Any strictly positive continuous density of a finite measure relative to
additive Haar measure differs from each of its nontrivial translations. -/
theorem exists_ne_add_of_finite_density {μ ν : Measure E} [μ.IsAddHaarMeasure]
    [IsFiniteMeasure ν] {p : E → ℝ} (hc : Continuous p) (hp : ∀ z, 0 < p z)
    (hd : ν = μ.withDensity fun z => ENNReal.ofReal (p z)) (r : E) (hr : r ≠ 0) :
    ∃ x, p (x + r) ≠ p x := by
  by_contra! h
  have : ν.IsOpenPosMeasure := by
    rw [hd]
    exact (withDensity_absolutelyContinuous' hc.measurable.ennreal_ofReal.aemeasurable
      (Eventually.of_forall fun z => (ENNReal.ofReal_pos.mpr (hp z)).ne')).isOpenPosMeasure
  have ht := measurePreserving_add_right μ r
  apply hr
  apply eq_zero_of_measurePreserving_add_right (ν := ν)
  refine ⟨ht.measurable, ?_⟩
  have he := Measure.map_withDensity_comp μ ht.measurable hc.measurable.ennreal_ofReal
  rw [ht.map_eq] at he
  simp only [Function.comp_def, h] at he
  rw [hd]
  exact he

end MeasureTheory
