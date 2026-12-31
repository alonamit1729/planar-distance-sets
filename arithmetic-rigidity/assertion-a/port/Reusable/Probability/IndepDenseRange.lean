module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Dense range of independent continuous maps
-/

public section

open MeasureTheory Set Function

namespace ProbabilityTheory

/-- Continuous independent maps with dense ranges have dense joint range under
a measure that assigns positive mass to each nonempty open set. -/
theorem IndepFun.denseRange_prodMk {Ω E F : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {P : Measure Ω} [P.IsOpenPosMeasure] {X : Ω → E} {Y : Ω → F}
    (hind : IndepFun X Y P) (hx : Continuous X) (hy : Continuous Y)
    (dx : DenseRange X) (dy : DenseRange Y) : DenseRange fun z => (X z, Y z) := by
  rintro ⟨x, y⟩
  apply mem_closure_iff.mpr
  intro s hs hxy
  obtain ⟨u, v, hu, hv, hxu, hyv, hsub⟩ := isOpen_prod_iff.mp hs x y hxy
  obtain ⟨_, hz, a, rfl⟩ := mem_closure_iff.mp (dx x) u hu hxu
  obtain ⟨_, hw, b, rfl⟩ := mem_closure_iff.mp (dy y) v hv hyv
  have hpos : P (X ⁻¹' u ∩ Y ⁻¹' v) ≠ 0 := by
    rw [hind.measure_inter_preimage_eq_mul u v hu.measurableSet hv.measurableSet]
    exact mul_ne_zero ((hu.preimage hx).measure_ne_zero P ⟨a, hz⟩)
      ((hv.preimage hy).measure_ne_zero P ⟨b, hw⟩)
  obtain ⟨z, h⟩ := nonempty_of_measure_ne_zero hpos
  exact ⟨(X z, Y z), hsub ⟨h.1, h.2⟩, z, rfl⟩

end ProbabilityTheory
