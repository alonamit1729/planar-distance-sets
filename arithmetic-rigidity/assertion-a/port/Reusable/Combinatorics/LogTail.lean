module
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Finite second moments under inverse-square tails -/
public section
open Real
namespace Finset

variable {ι : Type*} {s : Finset ι} {x : ι → ℝ} {C t u : ℝ}

/-- Sum at the actual levels using a logarithmic potential. The
contribution at the threshold is counted without rounding. -/
theorem sum_sq_le_of_inv_sq_tail (hC : 0 ≤ C) (ht : 0 < t) (htu : t ≤ u)
    (hx : ∀ i ∈ s, t ≤ x i ∧ x i ≤ u)
    (htail : ∀ r : ℝ, t ≤ r → ((s.filter fun i => r ≤ x i).card : ℝ) ≤ C/r^2) :
    ∑ i ∈ s, x i ^ 2 ≤ C * (1 + 2 * log (u/t)) := by
  classical
  have hu := ht.trans_le htu
  suffices hs : ∑ i ∈ s, (x i ^ 2 - t^2) ≤ 2 * C * log (u/t) by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hs
    have h := htail t le_rfl
    rw [filter_true_of_mem (fun i hi => (hx i hi).1), le_div_iff₀ (sq_pos_of_pos ht)] at h
    linarith only [hs,h]
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]
      exact mul_nonneg (by positivity) (log_nonneg ((one_le_div ht).mpr htu))
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image x hs
    obtain ⟨hl,hr⟩ := hx i hi
    have hp := ht.trans_le hl
    have hmass := htail (x i) hl
    rw [filter_true_of_mem hmin] at hmass
    have hrec : ∑ j ∈ s, (x j ^ 2 - x i ^ 2) ≤ 2 * C * log (u/x i) := by
      rw [← sum_erase_add _ _ hi, sub_self, add_zero]
      exact ih (s.erase i) (erase_ssubset hi) hp hr
        (fun j hj => ⟨hmin j (mem_of_mem_erase hj),(hx j (mem_of_mem_erase hj)).2⟩)
        (fun r h => (Nat.cast_le.mpr (card_le_card
          (filter_subset_filter _ (erase_subset i s)))).trans (htail r (hl.trans h)))
    have hlog := log_le_sub_one_of_pos (show 0 < (t / x i)^2 by positivity)
    rw [log_pow, log_div ht.ne' hp.ne', Nat.cast_ofNat] at hlog
    have hadd : (s.card : ℝ) * (x i^2 - t^2) ≤ 2 * C * (log (x i) - log t) := by
      refine (mul_le_mul_of_nonneg_right hmass
        (sub_nonneg.mpr (pow_le_pow_left₀ ht.le hl 2))).trans ?_
      rw [show C / x i ^ 2 * (x i ^ 2 - t ^ 2) = C * (1 - (t / x i)^2) by
        field_simp]
      linarith only [mul_le_mul_of_nonneg_left hlog hC]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, log_div hu.ne' hp.ne'] at hrec
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, log_div hu.ne' ht.ne']
    linarith only [hrec,hadd]

end Finset
