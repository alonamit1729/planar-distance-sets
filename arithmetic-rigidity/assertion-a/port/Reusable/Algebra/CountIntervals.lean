module

public import Mathlib.Algebra.Polynomial.Roots

/-!
# Counting intervals separated by roots

Count samples of a polynomial away from the zero set, provided no two
samples lie in the same interval avoiding the roots. No compatibility
between the order and ring operations is needed.
-/

public section

open Finset
namespace Polynomial

/-- A nonzero polynomial of degree `d` separates at most `d+1` indexed
samples into distinct root-free intervals. Nonvanishing on the sample
suffices even for the zero polynomial, in which case the sample is empty. -/
theorem card_le_natDegree_add_one_of_root_separation
    {R ι : Type*} [CommRing R] [IsDomain R] [LinearOrder R]
    (p : R[X]) (s : Finset ι) (t : ι → R)
    (hn : ∀ i ∈ s, p.eval (t i) ≠ 0)
    (hsep : ∀ i ∈ s, ∀ j ∈ s, t i ≤ t j →
      (∀ x ∈ Set.Icc (t i) (t j), p.eval x ≠ 0) → i = j) :
    s.card ≤ p.natDegree + 1 := by
  let left (i : ι) := p.roots.toFinset.filter fun x => x < t i
  have he : ∀ i ∈ s, ∀ j ∈ s, t i ≤ t j → (left i).card = (left j).card → i = j := by
    intro i hi j hj hij h
    have hsub : left i ⊆ left j := by
      intro x hx
      obtain ⟨hm, hl⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨hm,hl.trans_le hij⟩
    have hleft := eq_of_subset_of_card_le hsub h.ge
    apply hsep i hi j hj hij
    intro x hx hx0
    have hp : p ≠ 0 := by
      intro hz
      exact hn i hi (by rw [hz, eval_zero])
    have hx' : x < t j := lt_of_le_of_ne hx.2 (by
      intro heq
      exact hn j hj (heq ▸ hx0))
    have hmem : x ∈ left j :=
      mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr hx0),hx'⟩
    rw [← hleft] at hmem
    exact (not_lt.mpr hx.1) (mem_filter.mp hmem).2
  calc
    s.card ≤ (range (p.natDegree + 1)).card := by
      apply card_le_card_of_injOn (fun i => (left i).card)
      · intro i _
        exact mem_range.mpr (Nat.lt_succ_of_le ((card_filter_le _ _).trans
          (p.roots.toFinset_card_le.trans (card_roots' p))))
      · intro i hi j hj h
        rcases le_total (t i) (t j) with h'|h'
        · exact he i hi j hj h' h
        · exact (he j hj i hi h' h.symm).symm
    _ = _ := card_range _

end Polynomial
