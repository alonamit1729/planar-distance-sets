module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First moments of finite families with an inverse-square tail

Summation at the actual levels gives constant two, with no upper cutoff or
dyadic discretization. Weights may be nonuniform or zero.
-/

public section

namespace Finset

variable {ι R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] {s : Finset ι} {w x : ι → R} {C t : R}

/-- Under a weighted inverse-square tail bound above a positive threshold,
the weighted sum of excesses over that threshold is at most `C / t`. -/
theorem sum_mul_sub_le_of_inv_sq_tail (hw : ∀ i ∈ s, 0 ≤ w i)
    (hC : 0 ≤ C) (ht : 0 < t)
    (htail : ∀ r > t, (∑ i ∈ s with r ≤ x i, w i) ≤ C / r^2) :
    ∑ i ∈ s, w i * (x i - t) ≤ C / t := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]; positivity
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image x hs
    have hrec (v : R) (hv : t ≤ v) :=
      ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hw j (mem_of_mem_erase hj)) (ht.trans_le hv)
        (fun r hr => le_trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (erase_subset i s))
          (fun j hj _ => hw j (mem_filter.mp hj).1)) (htail r (hv.trans_lt hr)))
    rcases le_or_gt (x i) t with h | h
    · rw [← sum_erase_add _ _ hi]
      exact add_le_of_le_of_nonpos (hrec t le_rfl)
        (mul_nonpos_of_nonneg_of_nonpos (hw i hi) (sub_nonpos.mpr h))
    have hx := ht.trans h
    have htail' := htail (x i) h
    rw [filter_true_of_mem hmin] at htail'
    have hrest : (∑ j ∈ s, w j * (x j - x i)) ≤ C / x i := by
      rw [← sum_erase_add _ _ hi, sub_self, mul_zero, add_zero]
      exact hrec (x i) h.le
    calc
      _ = (∑ j ∈ s, w j * (x j - x i)) + (∑ j ∈ s, w j) * (x i - t) := by
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => by ring
      _ ≤ C / x i + (C / (x i)^2) * (x i - t) :=
        add_le_add hrest (mul_le_mul_of_nonneg_right htail' (sub_nonneg.mpr h.le))
      _ ≤ C / t := by
        field_simp
        nlinarith only [mul_nonneg hC (sq_nonneg (x i - t))]

/-- A finite family supported above `t > 0` with a weighted inverse-square
tail has total first moment at most `2 C / t`. -/
theorem sum_mul_le_of_inv_sq_tail (hw : ∀ i ∈ s, 0 ≤ w i)
    (ht : 0 < t) (hx : ∀ i ∈ s, t ≤ x i)
    (htail : ∀ r ≥ t, (∑ i ∈ s with r ≤ x i, w i) ≤ C / r^2) :
    ∑ i ∈ s, w i * x i ≤ 2 * C / t := by
  have h := htail t le_rfl
  rw [filter_true_of_mem hx] at h
  have hC : 0 ≤ C := by
    simpa using (le_div_iff₀ (sq_pos_of_pos ht)).mp ((sum_nonneg hw).trans h)
  have h₁ := sum_mul_sub_le_of_inv_sq_tail hw hC ht (fun r hr => htail r hr.le)
  have h₂ := mul_le_mul_of_nonneg_right h ht.le
  rw [show C / t^2 * t = C / t by field_simp] at h₂
  simp only [mul_sub, sum_sub_distrib, ← sum_mul] at h₁
  rw [mul_div_assoc]
  linarith only [h₁,h₂]

end Finset
