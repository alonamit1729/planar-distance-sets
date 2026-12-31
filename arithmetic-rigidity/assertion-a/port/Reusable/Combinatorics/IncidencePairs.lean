module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting ordered pairs of incidences

An object recorded uniquely by a label and two elements of the corresponding
incidence set can be counted fibrewise. The record need only be injective on
the objects being counted. Diagonal pairs need not actually occur.
-/

public section

open Finset

namespace Finset

variable {Ω G Y : Type*} [DecidableEq G] [DecidableEq Y] {s : Finset Ω}
  {π : Ω → G} {a b : Ω → Y} {M : G → Finset Y}

omit [DecidableEq Y] in
/-- A fixed label contributes at most the product of the two incidence counts. -/
theorem card_filter_le_of_incident_pair {g : G} {L R : Finset Y}
    (hi : Set.InjOn (fun i => (π i, a i, b i)) s)
    (h : ∀ i ∈ s, π i = g → a i ∈ L ∧ b i ∈ R) :
    (s.filter fun i => π i = g).card ≤ L.card * R.card := by
  rw [← card_product]
  refine card_le_card_of_injOn (fun i => (a i, b i)) ?_ ?_
  · intro i hmem
    obtain ⟨hu, hv⟩ := mem_filter.mp hmem
    exact mem_product.mpr (h i hu hv)
  · intro i h₁ j h₂ he
    obtain ⟨hi₁, hi₂⟩ := mem_filter.mp h₁
    obtain ⟨hj₁, hj₂⟩ := mem_filter.mp h₂
    exact hi hi₁ hj₁ (Prod.ext (hi₂.trans hj₂.symm) he)

/-- The preimage of a set under the first incidence of a pair is bounded by
a sum of multiplicity times restricted multiplicity. -/
theorem card_preimage_le_sum_incident_pairs [Fintype G]
    (hi : Set.InjOn (fun i => (π i, a i, b i)) s)
    (h : ∀ i ∈ s, a i ∈ M (π i) ∧ b i ∈ M (π i)) (E : Finset Y) :
    (s.filter fun i => a i ∈ E).card ≤ ∑ g, (M g).card * (M g ∩ E).card := by
  have ht : Set.MapsTo π (s.filter fun i => a i ∈ E) (univ : Finset G) :=
    fun _ _ => mem_univ _
  rw [card_eq_sum_card_fiberwise ht]
  refine sum_le_sum fun g _ => ?_
  rw [Nat.mul_comm]
  apply card_filter_le_of_incident_pair (hi.mono (filter_subset _ _))
  intro i hmem hg
  obtain ⟨hs, he⟩ := mem_filter.mp hmem
  subst g
  exact ⟨mem_inter.mpr ⟨(h i hs).1, he⟩, (h i hs).2⟩

end Finset
