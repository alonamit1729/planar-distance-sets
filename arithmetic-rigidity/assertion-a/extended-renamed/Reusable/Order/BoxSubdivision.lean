module

public import Mathlib.Order.Interval.Set.Union
public import Mathlib.Data.Set.Prod

/-!
# Subdivision of half-open boxes

Each axis can have its own ordered coordinate space, number of cuts
and monotone list of endpoints. Repeated endpoints give empty pieces.
-/

public section

open scoped Function

namespace Set

/-- Products of consecutive half-open intervals of monotone sequences
form a pairwise disjoint cover of the product of the parent intervals.
Neither the index set nor any of the intervals need be nonempty. -/
theorem pi_Ico_subdivision {ι : Type*} {α : ι → Type*} [∀ i, LinearOrder (α i)]
    {a : ∀ i, ℕ → α i} (ha : ∀ i, Monotone (a i)) (n : ι → ℕ) :
    let s := fun k : ∀ i, Fin (n i) =>
      univ.pi fun i => Ico (a i (k i).val) (a i ((k i).val + 1))
    Pairwise (Disjoint on s) ∧ (⋃ k, s k) = univ.pi fun i => Ico (a i 0) (a i (n i)) := by
  intro s
  refine ⟨?_, Subset.antisymm (iUnion_subset fun k x hx i _ => ?_) ?_⟩
  · intro k l hkl
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hkl
    refine disjoint_left.mpr fun z hz hz' => ?_
    specialize hz i (mem_univ _)
    specialize hz' i (mem_univ _)
    rcases Nat.lt_or_gt_of_ne (mt Fin.ext hi) with h | h
    · exact hz.2.not_ge (((ha i) (Nat.succ_le_of_lt h)).trans hz'.1)
    · exact hz'.2.not_ge (((ha i) (Nat.succ_le_of_lt h)).trans hz.1)
  · obtain ⟨hl,hu⟩ := hx i (mem_univ _)
    exact ⟨((ha i) (Nat.zero_le _)).trans hl, hu.trans_le (ha i (k i).isLt)⟩
  · intro x hx
    have h (i) : ∃ k : Fin (n i), x i ∈ Ico (a i k.val) (a i (k.val + 1)) := by
      obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp (Ico_subset_biUnion_Ico (n i) (a i) (hx i (mem_univ _)))
      exact ⟨⟨j, Finset.mem_range.mp hj⟩,hj'⟩
    exact mem_iUnion.mpr ⟨fun i => (h i).choose,fun i _ => (h i).choose_spec⟩

end Set
