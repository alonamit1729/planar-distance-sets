module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Ring

/-! # Label count from a mass lower bound and an occupancy cap -/

public section
namespace Finset

/-- If a population is bounded by `J` times the sample size, and each
label has at most `K` times the reference occupancy, the sample meets
at least a fraction `1/(J*K)` of all labels. -/
theorem card_image_le_of_occupancy {Y A 𝕜 : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [DecidableEq A] (E T : Finset Y)
    (f : Y → A) {n K J : 𝕜} (hn : 0 < n) (hJ : 0 ≤ J)
    (hs : T ⊆ E) (ht : n ≤ J*T.card)
    (hpop : ∀ i ∈ E.image f, ((E.filter fun y => f y = i).card:𝕜)*(E.image f).card ≤ n*K) :
    ((E.image f).card:𝕜) ≤ J*K*(T.image f).card := by
  let X := E.image f
  let W := T.image f
  have hm : (T.card : 𝕜) * X.card ≤ W.card * (n*K) := by
    rw [card_eq_sum_card_image f T, Nat.cast_sum, sum_mul]
    refine (sum_le_sum (g := fun _ => n*K) fun i hi => ?_).trans_eq
      (by rw [sum_const,nsmul_eq_mul])
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card
      (filter_subset_filter _ hs))) (Nat.cast_nonneg _)).trans (hpop i (image_mono f hs hi))
  apply le_of_mul_le_mul_left _ hn
  calc
    _ ≤ J * T.card * (X.card : 𝕜) :=
      mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)
    _ ≤ J * (W.card * (n*K)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hm hJ
    _ = _ := by ring

end Finset
