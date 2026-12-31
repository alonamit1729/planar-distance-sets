module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Reusable.Combinatorics.DyadicParent

/-!
# Selecting large fibers with a fixed deletion budget

The reference label set may include labels that never occur in the sample.
-/

public section
namespace Finset

/-- With at most `b` deletions, every remaining fiber has size at least
`b / X.card`. The product formulation also covers an empty label set. -/
theorem exists_subset_fiber_lower_bound {Y Λ : Type*} [DecidableEq Λ]
    (S : Finset Y) (l : Y → Λ) (X : Finset Λ) (hs : S.image l ⊆ X)
    {b : ℝ} (hb : 0 ≤ b) :
    ∃ P ⊆ S, (S.card:ℝ)-P.card ≤ b ∧
      ∀ i ∈ P.image l, b ≤ ((P.filter fun y => l y = i).card:ℝ)*X.card := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅,Subset.refl _,by simpa using hb,by simp⟩
  have hX : 0 < (X.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ((hS.image l).mono hs))
  have hτ := div_nonneg hb hX.le
  obtain ⟨P,hP,hloss,hlarge⟩ := exists_subset_large_fibers S l hτ
  refine ⟨P,hP,?_,?_⟩
  · rw [← Nat.cast_sub (card_le_card hP), ← card_sdiff_of_subset hP]
    exact hloss.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs)) hτ).trans_eq
      (mul_div_cancel₀ _ hX.ne'))
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (div_le_iff₀ hX).mp (hlarge x hx)

end Finset
