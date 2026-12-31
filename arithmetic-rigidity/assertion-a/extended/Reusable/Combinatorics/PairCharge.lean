module

public import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Counting points covered by pairs from bounded classes

Two objects in the same class have at most one common point. Count such
points twice, once at each object of a witnessing pair. A point common to
many objects may have several witnessing pairs.
-/

public section

namespace Finset

/-- If each point is incident to two distinct objects of a single class,
each class has at most `h` objects and two distinct objects of a class
share at most one point, there are at most `(h - 1) / 2` points per object
on average. No restriction is needed on intersections across classes. -/
theorem card_mul_two_le_of_incident_pair_class {α β ι : Type*}
    (s : Finset α) (t : Finset β) (r : α → β → Prop) (label : β → ι) {h : ℕ}
    (hpair : ∀ a ∈ s, ∃ b ∈ t, ∃ c ∈ t, b ≠ c ∧ label b = label c ∧ r a b ∧ r a c)
    (hcap : ∀ u ⊆ t, (∀ b ∈ u, ∀ c ∈ u, label b = label c) → u.card ≤ h)
    (huniq : ∀ b ∈ t, ∀ c ∈ t, b ≠ c → label b = label c →
      ∀ a ∈ s, ∀ a' ∈ s, r a b → r a c → r a' b → r a' c → a = a') :
    s.card * 2 ≤ t.card * (h - 1) := by
  classical
  let good (a : α) (b : β) := r a b ∧ ∃ c ∈ t, b ≠ c ∧ label b = label c ∧ r a c
  apply card_mul_le_card_mul good
  · intro a ha
    obtain ⟨b,hb,c,hc,hne,he,hr,hr'⟩ := hpair a ha
    exact one_lt_card.mpr ⟨b, (mem_bipartiteAbove good).mpr ⟨hb,hr,c,hc,hne,he,hr'⟩,
      c, (mem_bipartiteAbove good).mpr ⟨hc,hr',b,hb,hne.symm,he.symm,hr⟩, hne⟩
  intro b hb
  let u := t.filter fun c => label b = label c
  have hu : u.card ≤ h := hcap u (filter_subset _ _) fun c hc d hd =>
    (mem_filter.mp hc).2.symm.trans (mem_filter.mp hd).2
  have hbu : b ∈ u := mem_filter.mpr ⟨hb,rfl⟩
  let joint (c : β) := s.filter fun a => r a b ∧ r a c
  have hsub : s.bipartiteBelow good b ⊆ (u.erase b).biUnion joint := by
    intro a ha
    obtain ⟨hs,hr,c,hc,hne,he,hr'⟩ := (mem_bipartiteBelow good).mp ha
    exact mem_biUnion.mpr ⟨c, mem_erase.mpr ⟨hne.symm,mem_filter.mpr ⟨hc,he⟩⟩,
      mem_filter.mpr ⟨hs,hr,hr'⟩⟩
  calc
    _ ≤ ∑ c ∈ u.erase b, (joint c).card := (card_le_card hsub).trans card_biUnion_le
    _ ≤ ∑ _c ∈ u.erase b, 1 := by
      refine sum_le_sum fun c hc => card_le_one.mpr fun a ha a' ha' => ?_
      obtain ⟨hne,hc⟩ := mem_erase.mp hc
      obtain ⟨ht,he⟩ := mem_filter.mp hc
      obtain ⟨hs,hr,hr'⟩ := mem_filter.mp ha
      obtain ⟨hs',hq,hq'⟩ := mem_filter.mp ha'
      exact huniq b hb c ht hne.symm he a hs a' hs' hr hr' hq hq'
    _ = u.card - 1 := by simp [card_erase_of_mem hbu]
    _ ≤ h - 1 := Nat.sub_le_sub_right hu 1

end Finset
