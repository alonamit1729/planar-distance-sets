module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting exceptional empirical means on a finite product

An elementary exponential tail estimate for uniform sampling with replacement,
using the product-of-sums identity and the quadratic bound on the exponential.
-/

public section

open Finset Real

namespace Fintype

private theorem empirical_exp_sum_le {α : Type*} [Fintype α]
    (f : α → ℝ) (hf : ∀ a, |f a| ≤ 1) (hz : ∑ a, f a = 0)
    (s : ℕ) {t : ℝ} (ht : |t| ≤ 1) :
    ∑ a : Fin s → α, exp (t * ∑ i, f (a i)) ≤
      exp (s * (2 * t ^ 2)) * Fintype.card (Fin s → α) := by
  have hone (a : α) : exp (t * f a) ≤ exp (2 * t ^ 2) + t * f a := by
    have hb : |t * f a| ≤ |t| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hf a)
    have h := (le_abs_self _).trans (abs_exp_sub_one_sub_id_le (hb.trans ht))
    linarith only [h, sq_le_sq.mpr hb, sq_nonneg t, add_one_le_exp (2 * t ^ 2)]
  have hsum : ∑ a, exp (t * f a) ≤ exp (2 * t ^ 2) * Fintype.card α := by
    refine (sum_le_sum (fun a _ => hone a)).trans_eq ?_
    rw [sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, add_zero, sum_const,
      card_univ, nsmul_eq_mul, mul_comm]
  have hp := pow_le_pow_left₀ (Finset.sum_nonneg fun a _ => (exp_pos (t * f a)).le) hsum s
  rw [mul_pow, ← exp_nat_mul] at hp
  have heq := Fintype.prod_sum (ι := Fin s) (κ := fun _ => α)
    (fun _ a => exp (t * f a))
  rw [prod_const, card_univ, Fintype.card_fin] at heq
  simp_rw [Finset.mul_sum, exp_sum]
  rw [← heq, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  exact hp

/-- Count assignments with large absolute empirical mean. Each coordinate
samples a centered real function with values in the unit interval in absolute
value. All functions from the sample indices to the population are counted,
including those that repeat entries. -/
theorem card_large_empirical_mean_le {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) (hf : ∀ a, |f a| ≤ 1) (hz : ∑ a, f a = 0)
    {s : ℕ} (hs : 0 < s) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ((Finset.univ.filter (fun a : Fin s → α => ε < |(∑ i, f (a i)) / (s : ℝ)|)).card : ℝ) ≤
      2 * Real.exp (-((s : ℝ) * ε^2 / 8)) * Fintype.card (Fin s → α) := by
  let B := univ.filter (fun a : Fin s → α => ε < |(∑ i, f (a i)) / (s : ℝ)|)
  let t := ε / 4
  let u := ε * s * t
  let X (a : Fin s → α) := ∑ i, f (a i)
  have ht : 0 < t := by unfold t; positivity
  have ht' : |t| ≤ 1 := by rw [abs_of_pos ht]; unfold t; linarith
  have hs' : 0 < (s : ℝ) := by positivity
  have hB (a) (ha : a ∈ B) : exp u ≤ exp (t * X a) + exp (-t * X a) := by
    have h : ε < |X a / s| := (mem_filter.mp ha).2
    rw [abs_div, abs_of_pos hs'] at h
    have h' : u ≤ |X a| * t :=
      mul_le_mul_of_nonneg_right ((lt_div_iff₀ hs').mp h).le ht.le
    rcases le_total 0 (X a) with hp | hn
    · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
      rwa [abs_of_nonneg hp, mul_comm] at h'
    · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
      rw [abs_of_nonpos hn] at h'
      exact h'.trans_eq (by ring)
  apply le_of_mul_le_mul_right _ (exp_pos u)
  calc
    _ = ∑ _a ∈ B, exp u := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ B, (exp (t * X a) + exp (-t * X a)) := sum_le_sum hB
    _ ≤ ∑ a, (exp (t * X a) + exp (-t * X a)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ =>
        add_nonneg (exp_pos _).le (exp_pos _).le)
    _ = (∑ a, exp (t * X a)) + ∑ a, exp (-t * X a) := sum_add_distrib
    _ ≤ _ := (add_le_add (empirical_exp_sum_le f hf hz s ht')
        (empirical_exp_sum_le f hf hz s (show |-t| ≤ 1 by rwa [abs_neg]))).trans_eq (by
      rw [neg_sq]
      have hid : (s : ℝ) * (2 * t ^ 2) = u + -((s : ℝ) * ε^2 / 8) := by
        unfold u t
        ring
      rw [hid, exp_add]
      ring)

end Fintype

