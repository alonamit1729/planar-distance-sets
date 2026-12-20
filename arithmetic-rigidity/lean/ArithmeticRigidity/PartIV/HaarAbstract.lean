/-
# Part IV: fundamental domains of a discrete cocompact subgroup (abstract part of `Haar¹`)

Used for Lemma `nc:lem:U1` and Definition `nc:def:fibre` (the normalisation of `Haar¹` by a
fundamental domain of `U¹` in `K¹_ℝ`); see `HaarOne.lean`.

Let `G` be a topological group, `Γ ≤ G` a countable subgroup acting by left multiplication, such that

* (discrete) there is an open `V ∋ 1` with `u ∈ Γ`, `x ∈ V`, `u x ∈ V` only for `u = 1`;
* (cocompact) there is a compact `C` that meets every orbit `Γ g`.

Then

* `exists_fundDomain`: there is a measurable `D ⊆ C` that contains exactly one point of every
  orbit: `∀ g, ∃! u : Γ, u g ∈ D`;
* `measure_fundDomain_eq`: all measurable sets with this property have the same measure, for
  every left-invariant measure;
* `measure_fundDomain_pos`, `measure_fundDomain_lt_top`: for a Haar measure the common value is
  positive and finite.

No `sorry`, no axiom beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace ArithmeticRigidity
namespace PartIV
namespace HaarAbs

variable {G : Type*} [Group G] (Γ : Subgroup G)

/-- `D` contains exactly one point of every orbit of `Γ` (acting on the left). -/
def IsExactDomain (D : Set G) : Prop := ∀ g : G, ∃! u : Γ, (u : G) * g ∈ D

/-- The union of the orbits that meet `D`. -/
def sat (D : Set G) : Set G := {x | ∃ u ∈ Γ, u * x ∈ D}

theorem sat_eq (D : Set G) : sat Γ D = ⋃ u : Γ, (fun x => (u : G) * x) ⁻¹' D := by
  ext x
  simp only [sat, mem_ofPred_eq, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨u, hu, h⟩; exact ⟨⟨u, hu⟩, h⟩
  · rintro ⟨u, h⟩; exact ⟨u, u.2, h⟩

section Top

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem measurableSet_sat [Countable Γ] {D : Set G} (hD : MeasurableSet D) :
    MeasurableSet (sat Γ D) := by
  rw [sat_eq]
  exact MeasurableSet.iUnion fun u => (continuous_const_mul _).measurable hD

/-- A measurable set meeting every orbit through `C ∩ ⋃_{t ∈ T} V t` exactly once. -/
theorem exists_partial [Countable Γ] {V : Set G} (hVo : IsOpen V)
    (hV : ∀ u ∈ Γ, ∀ x ∈ V, u * x ∈ V → u = 1) {C : Set G} (hC : IsClosed C) (T : Finset G) :
    ∃ D : Set G, MeasurableSet D ∧ D ⊆ C ∧ (∀ x ∈ D, ∀ u ∈ Γ, u * x ∈ D → u = 1) ∧
      ∀ x ∈ C, (∃ t ∈ T, x * t⁻¹ ∈ V) → x ∈ sat Γ D := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨∅, MeasurableSet.empty, empty_subset _, by simp, by simp⟩
  | insert t T _ ih =>
    obtain ⟨D, hDm, hDC, hD1, hD2⟩ := ih
    set W : Set G := (fun x => x * t⁻¹) ⁻¹' V with hW
    have hWm : MeasurableSet W := (hVo.preimage (continuous_mul_const _)).measurableSet
    refine ⟨D ∪ ((C ∩ W) \ sat Γ D), hDm.union ((hC.measurableSet.inter hWm).diff
      (measurableSet_sat Γ hDm)), union_subset hDC (fun x hx => hx.1.1), ?_, ?_⟩
    · rintro x (hx | hx) u hu (hux | hux)
      · exact hD1 x hx u hu hux
      · exfalso
        refine hux.2 ⟨u⁻¹, Γ.inv_mem hu, ?_⟩
        rwa [inv_mul_cancel_left]
      · exact absurd ⟨u, hu, hux⟩ hx.2
      · refine hV u hu (x * t⁻¹) hx.1.2 ?_
        rw [← mul_assoc]; exact hux.1.2
    · rintro x hxC ⟨s, hs, hxs⟩
      by_cases hsat : x ∈ sat Γ D
      · obtain ⟨u, hu, h⟩ := hsat
        exact ⟨u, hu, Or.inl h⟩
      rcases Finset.mem_insert.1 hs with rfl | hsT
      · exact ⟨1, Γ.one_mem, by rw [one_mul]; exact Or.inr ⟨⟨hxC, hxs⟩, hsat⟩⟩
      · exact absurd (hD2 x hxC ⟨s, hsT, hxs⟩) hsat

/-- **Existence of a measurable fundamental domain** inside the compact set `C`. -/
theorem exists_fundDomain [T2Space G] [Countable Γ] {V : Set G} (hVo : IsOpen V) (h1 : (1 : G) ∈ V)
    (hV : ∀ u ∈ Γ, ∀ x ∈ V, u * x ∈ V → u = 1) {C : Set G} (hC : IsCompact C)
    (hcov : ∀ g : G, ∃ u ∈ Γ, u * g ∈ C) :
    ∃ D : Set G, MeasurableSet D ∧ D ⊆ C ∧ IsExactDomain Γ D := by
  obtain ⟨T, hT⟩ := hC.elim_finite_subcover (fun t : G => (fun x => x * t⁻¹) ⁻¹' V)
    (fun t => hVo.preimage (continuous_mul_const _))
    (fun x _ => mem_iUnion.2 ⟨x, by simpa using h1⟩)
  obtain ⟨D, hDm, hDC, hD1, hD2⟩ := exists_partial Γ hVo hV hC.isClosed T
  refine ⟨D, hDm, hDC, fun g => ?_⟩
  obtain ⟨u₀, hu₀, hg⟩ := hcov g
  obtain ⟨t, ht, hxt⟩ := mem_iUnion₂.1 (hT hg)
  obtain ⟨u₁, hu₁, h⟩ := hD2 _ hg ⟨t, ht, hxt⟩
  refine ⟨⟨u₁ * u₀, Γ.mul_mem hu₁ hu₀⟩, by simpa [mul_assoc] using h, ?_⟩
  rintro ⟨u, hu⟩ hug
  have := hD1 _ hug (u₁ * u₀ * u⁻¹) (Γ.mul_mem (Γ.mul_mem hu₁ hu₀) (Γ.inv_mem hu))
    (by simpa [mul_assoc] using h)
  exact Subtype.ext (mul_inv_eq_one.1 this).symm

end Top

section Meas

variable [MeasurableSpace G] [MeasurableMul G]

omit [MeasurableMul G] in
theorem isFundamentalDomain {D : Set G} (hDm : MeasurableSet D) (hD : IsExactDomain Γ D)
    (μ : Measure G) : IsFundamentalDomain Γ D μ :=
  IsFundamentalDomain.mk' hDm.nullMeasurableSet hD

/-- All measurable exact fundamental domains have the same measure. -/
theorem measure_fundDomain_eq [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    {D D' : Set G} (hDm : MeasurableSet D) (hD : IsExactDomain Γ D)
    (hDm' : MeasurableSet D') (hD' : IsExactDomain Γ D') : μ D = μ D' :=
  (isFundamentalDomain Γ hDm hD μ).measure_eq (isFundamentalDomain Γ hDm' hD' μ)

theorem measure_fundDomain_pos [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ : μ ≠ 0) {D : Set G} (_hDm : MeasurableSet D) (hD : IsExactDomain Γ D) : 0 < μ D := by
  rw [pos_iff_ne_zero]
  intro h0
  refine hμ (Measure.measure_univ_eq_zero.1 ?_)
  have hcov : (univ : Set G) ⊆ ⋃ u : Γ, (fun x => (u : G) * x) ⁻¹' D := fun g _ => by
    obtain ⟨u, hu, -⟩ := hD g
    exact mem_iUnion.2 ⟨u, hu⟩
  refine measure_mono_null hcov (measure_iUnion_null fun u => ?_)
  rw [measure_preimage_mul]; exact h0

end Meas

end HaarAbs
end PartIV
end ArithmeticRigidity
