module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# An event detected by two independent observations

Independence makes the probabilities of the two observations of an
event multiply. If the observations agree almost surely, the event or
its complement has measure zero. This formulation works directly with
the joint pushforward and does not require a measurable event on the
original space.
-/

public section

open Set

namespace MeasureTheory

/-- Two independent observations cannot both detect the same
nontrivial event, even allowing null exceptional sets. Only the joint
map must be measurable. -/
theorem ae_of_map_prod_event {Ω X Y : Type*} [MeasurableSpace Ω]
    [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure Ω} {μ : Measure X} {ν : Measure Y} [SFinite ν]
    {u : Ω → X} {v : Ω → Y}
    (hm : Measurable fun x => (u x, v x))
    (hlaw : P.map (fun x => (u x, v x)) = μ.prod ν)
    {A : Set X} {B : Set Y} (ha : MeasurableSet A) (hb : MeasurableSet B)
    {s : Set Ω} (hs : P s ≠ 0)
    (hu : ∀ᵐ x ∂P, x ∈ s ↔ u x ∈ A)
    (hv : ∀ᵐ x ∂P, x ∈ s ↔ v x ∈ B) :
    ∀ᵐ x ∂P, x ∈ s := by
  have hp : μ A ≠ 0 := by
    intro hz
    have hn : P ((fun x => (u x, v x)) ⁻¹' (A ×ˢ univ)) = 0 := by
      rw [← Measure.map_apply hm (ha.prod MeasurableSet.univ), hlaw, Measure.prod_prod,
        hz, zero_mul]
    apply hs
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hu, measure_eq_zero_iff_ae_notMem.mp hn] with x h e
    exact fun hx => e ⟨h.mp hx, trivial⟩
  have hzero : μ A * ν Bᶜ = 0 := by
    rw [← Measure.prod_prod, ← hlaw, Measure.map_apply hm (ha.prod hb.compl)]
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [hu,hv] with x h k
    exact fun hx => hx.2 (k.mp (h.mpr hx.1))
  have hn : P ((fun x => (u x, v x)) ⁻¹' (univ ×ˢ Bᶜ)) = 0 := by
    rw [← Measure.map_apply hm (MeasurableSet.univ.prod hb.compl),
      hlaw, Measure.prod_prod, (mul_eq_zero.mp hzero).resolve_left hp, mul_zero]
  filter_upwards [hv,measure_eq_zero_iff_ae_notMem.mp hn] with x h e
  exact h.mpr (by_contra fun hx => e ⟨trivial, hx⟩)

end MeasureTheory
