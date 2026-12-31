module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Positivity

/-! # Weighted Cauchy--Schwarz with a lower truncation on the fiber counts -/
public section
namespace Finset
set_option maxHeartbeats 500000

/-- A weighted bound on the square of the size of a set. Only fibers of
size at least `H` need to be counted in the second moment. The total weight
budget is required only on the labels actually hit by this set. -/
theorem card_sq_le_truncated_fibers {Y ι K : Type*} [DecidableEq Y] [DecidableEq ι]
    [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (S E : Finset Y) (f : Y → ι) (w : ι → K) {H n R W : K}
    (hn : 0 < n) (hR : 0 < R) (hw : ∀ i, n/R ≤ w i)
    (hs : ∑ i ∈ ((S ∩ E).image f), w i ≤ W) (hH : 0 ≤ H) :
    let l := fun i => ((S ∩ (E.filter fun p => f p = i)).card : K)
    ((S ∩ E).card:K)^2 ≤ W * ((∑ i ∈ E.image f, (if H ≤ l i then l i ^ 2 else 0) / w i)
      + R * H / n * S.card) := by
  intro l
  let U := (S ∩ E).image f
  have hp (i) := (div_pos hn hR).trans_le (hw i)
  let a (i) := (if H ≤ l i then l i ^ 2 else 0) / w i
  have ha (i) : 0 ≤ a i := by
    have := hp i
    unfold a
    split <;> positivity
  have htot : (∑ i ∈ U, l i) = ((S ∩ E).card:K) := by
    have h (i) : S ∩ (E.filter fun p => f p = i) = (S ∩ E).filter fun p => f p = i := by
      ext
      simp [and_assoc]
    simp only [l,h,← Nat.cast_sum]
    exact congrArg Nat.cast (card_eq_sum_card_fiberwise
      (show Set.MapsTo f (↑(S ∩ E) : Set Y) U from fun _ hx => mem_image_of_mem _ hx)).symm
  have ht : 0 ≤ W := le_trans (sum_nonneg fun i _ => (hp i).le) hs
  have hnn : 0 ≤ ∑ i ∈ E.image f, a i := sum_nonneg fun i _ => ha i
  change _ ≤ W * ((∑ i ∈ E.image f, a i) + R*H/n * S.card)
  rcases U.eq_empty_or_nonempty with he|hu
  · rw [he,sum_empty] at htot
    rw [← htot, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg ht (add_nonneg hnn (mul_nonneg (div_nonneg (mul_nonneg hR.le hH) hn.le) (Nat.cast_nonneg _)))
  have hpos := sum_pos (s:=U) (fun i _ => hp i) hu
  have hb := (div_le_iff₀ hpos).mp (sq_sum_div_le_sum_sq_div U l (fun i _ => hp i))
  rw [htot,mul_comm] at hb
  refine hb.trans (mul_le_mul hs ?_ (sum_nonneg fun i _ =>
    div_nonneg (sq_nonneg _) (hp i).le) ht)
  calc
    _ ≤ ∑ i ∈ U, (a i + R*H/n * l i) := by
      refine sum_le_sum fun i _ => ?_
      have hl : 0 ≤ l i := Nat.cast_nonneg _
      by_cases h : H ≤ l i
      · unfold a
        rw [ite_eq_left h]
        exact le_add_of_nonneg_right (by positivity)
      refine le_add_of_nonneg_of_le (ha i) ?_
      rw [sq, mul_div_right_comm]
      apply mul_le_mul_of_nonneg_right _ hl
      refine (div_le_div₀ hH (le_of_not_ge h) (div_pos hn hR) (hw i)).trans_eq ?_
      rw [div_div_eq_mul_div,mul_comm H R]
    _ ≤ _ := by
      rw [sum_add_distrib,← mul_sum,htot]
      exact add_le_add (sum_le_sum_of_subset_of_nonneg (image_mono f inter_subset_right)
        (fun i _ _ => ha i)) (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by positivity))

end Finset
