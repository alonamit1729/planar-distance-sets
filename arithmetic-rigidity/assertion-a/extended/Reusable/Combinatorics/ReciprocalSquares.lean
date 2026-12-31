module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A reciprocal-square tail for integer values with bounded multiplicities -/

public section

namespace Finset

private theorem sum_recip_squares_distinct (s : Finset ℕ) {B : ℝ} (hb : 1 ≤ B)
    (hm : ∀ n ∈ s, B + 1 ≤ (n : ℝ)) :
    ∑ n ∈ s, ((1 : ℝ) / n)^2 ≤ 1 / B := by
  induction s using Finset.strongInductionOn generalizing B with
  | _ s ih =>
    have hB := zero_lt_one.trans_le hb
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]
      exact div_nonneg zero_le_one hB.le
    obtain ⟨n, hn, hmin⟩ := s.exists_min_image id hs
    have hl := hm n hn
    have hn₁ : 1 ≤ (n : ℝ) := by linarith only [hl, hb]
    have hn₀ := zero_lt_one.trans_le hn₁
    have hrec : ∑ m ∈ s.erase n, ((1 : ℝ) / m)^2 ≤ 1 / (n : ℝ) := by
      refine ih _ (erase_ssubset hn) hn₁ ?_
      intro m hm
      obtain ⟨hne, hms⟩ := mem_erase.mp hm
      have h : n + 1 ≤ m := lt_of_le_of_ne (hmin m hms) hne.symm
      exact_mod_cast h
    rw [← add_sum_erase _ _ hn]
    refine (add_le_add_right hrec _).trans ?_
    field_simp
    linarith only [hl, mul_le_mul_of_nonneg_right hl hn₀.le]

/-- For a map to the natural numbers with fibers of size at most `d`, the
sum of reciprocal squares over any subfamily of values at least `B + 1` is
at most `d / B`. The threshold can be a real number. -/
theorem sum_recip_squares_le {X : Type*} [Fintype X] (s : Finset X) (m : X → ℕ)
    {d : ℕ} (hd : ∀ n : ℕ, (univ.filter fun x => m x = n).card ≤ d)
    {B : ℝ} (hb : 1 ≤ B) (hm : ∀ x ∈ s, B + 1 ≤ (m x : ℝ)) :
    ∑ x ∈ s, ((1 : ℝ) / m x)^2 ≤ (d : ℝ) / B := by
  have hmap : ∀ x ∈ s, m x ∈ s.image m := fun _ hx => mem_image_of_mem _ hx
  have hmin (n) (hn : n ∈ s.image m) : B + 1 ≤ (n : ℝ) := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hn
    exact hm x hx
  rw [← sum_fiberwise_of_maps_to hmap (fun x => ((1 : ℝ) / m x)^2)]
  calc
    _ ≤ ∑ n ∈ s.image m, (d : ℝ) * ((1 : ℝ) / n)^2 := by
      refine sum_le_sum fun n _ => ?_
      calc
        _ = ∑ _x ∈ s.filter (fun x => m x = n), ((1 : ℝ) / n)^2 :=
          sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2]
        _ ≤ _ := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
            ((card_le_card (filter_subset_filter _ (subset_univ s))).trans (hd n))) (sq_nonneg _)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (sum_recip_squares_distinct _ hb hmin)
        (Nat.cast_nonneg d)).trans_eq (by rw [← mul_div_assoc, mul_one])

end Finset
