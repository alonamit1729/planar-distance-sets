module

public import Mathlib.Data.Finset.Card

/-! # Edge size in a linear hypergraph with minimum degree two -/

public section

namespace Finset

/-- In a linear hypergraph where every vertex lies on at least two edges,
each edge contains fewer vertices than the number of edges. Choosing a second
edge through each of its vertices gives an injection into the other edges. -/
theorem card_lt_card_of_linear_cover {ι κ : Type*} [DecidableEq ι]
    (L : Finset κ) (S : κ → Finset ι)
    (hpair : ∀ i j, i ≠ j → ∀ l ∈ L.filter (fun t => i ∈ S t),
      ∀ k ∈ L.filter (fun t => i ∈ S t), j ∈ S l → j ∈ S k → l = k)
    (hcov : ∀ i, 1 < (L.filter fun l => i ∈ S l).card)
    {l : κ} (hl : l ∈ L) : (S l).card < L.card := by
  classical
  choose f hf hn using fun i => exists_mem_ne (hcov i) l
  refine lt_of_le_of_lt (card_le_card_of_injOn f ?_ ?_) (card_erase_lt_of_mem hl)
  · exact fun i _ => mem_erase.mpr ⟨hn i, (mem_filter.mp (hf i)).1⟩
  · intro i hi j hj hij
    by_contra hne
    exact hn i (hpair i j hne (f i) (hf i) l (mem_filter.mpr ⟨hl, hi⟩)
      (hij.symm ▸ (mem_filter.mp (hf j)).2) hj)

end Finset
