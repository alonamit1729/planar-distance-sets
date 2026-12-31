module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Logarithmically weighted second moments under inverse-square tails

Finite summation at the observed values avoids any discretization of the logarithmic
weights. Weighted AM–GM gives the supporting-line estimate for the concave potential
`u ↦ u ^ (1 - a)` in the logarithmic variable.
-/

public section

open Real
namespace Finset

variable {ι : Type*} {n D a t x : ℝ}

private lemma logRichTail_increment {m : ℝ} (ht : 2 ≤ t) (htx : t ≤ x)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a < 1) (hm : 0 ≤ m) (hmass : m ≤ D / x ^ 2) :
    (1 - a) * (m * (x ^ 2 / log (2*x) ^ a - t ^ 2 / log (2*t) ^ a)) ≤
      2 * D * (log (2*x) ^ (1 - a) - log (2*t) ^ (1 - a)) := by
  have ht' : 0 < t := by linarith only [ht]
  have hx' := ht'.trans_le htx
  have hu : 0 < log (2*t) := log_pos (by linarith only [ht])
  have huv : log (2*t) ≤ log (2*x) :=
    log_le_log (by positivity) (mul_le_mul_of_nonneg_left htx (by norm_num))
  have hv := hu.trans_le huv
  have hb := sub_pos.mpr ha'
  have hvp := rpow_pos_of_pos hv a
  have hsq : m * (x ^ 2 - t ^ 2) ≤ 2 * D * (log (2*x) - log (2*t)) := by
    refine (mul_le_mul_of_nonneg_right hmass
      (sub_nonneg.mpr (pow_le_pow_left₀ ht'.le htx 2))).trans ?_
    have hlog := log_le_sub_one_of_pos (show 0 < (t / x)^2 by positivity)
    rw [log_pow, log_div ht'.ne' hx'.ne', Nat.cast_ofNat] at hlog
    rw [show D / x ^ 2 * (x ^ 2 - t ^ 2) = D * (1 - (t / x)^2) by field_simp,
      log_mul (by norm_num) hx'.ne', log_mul (by norm_num) ht'.ne']
    linarith only [mul_le_mul_of_nonneg_left hlog hD]
  have hconc : (1 - a) * (log (2*x) - log (2*t)) / log (2*x) ^ a ≤
      log (2*x) ^ (1 - a) - log (2*t) ^ (1 - a) := by
    have hmean := geom_mean_le_arith_mean2_weighted hb.le ha hu.le hv.le (sub_add_cancel 1 a)
    rw [div_le_iff₀ hvp, sub_mul _ _ (log (2*x) ^ a), ← Real.rpow_add hv, sub_add_cancel, Real.rpow_one]
    linarith only [hmean]
  calc
    _ ≤ (1 - a) * (m * ((x ^ 2 - t ^ 2) / log (2*x) ^ a)) := by
      rw [sub_div]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (sub_le_sub_left (div_le_div_of_nonneg_left (sq_nonneg t)
          (rpow_pos_of_pos hu a) (rpow_le_rpow hu.le huv ha)) _) hm) hb.le
    _ ≤ (1 - a) * (2 * D * (log (2*x) - log (2*t)) / log (2*x) ^ a) := by
      rw [← mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsq hvp.le) hb.le
    _ = 2 * D * ((1 - a) * (log (2*x) - log (2*t)) / log (2*x) ^ a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hconc (by positivity)

private lemma logRichTail_excess (s : Finset ι) (k : ι → ℝ)
    (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a < 1) (ht : 2 ≤ t) (htn : t ≤ n)
    (hk : ∀ i ∈ s, t ≤ k i ∧ k i ≤ n)
    (htail : ∀ r : ℝ, t ≤ r → ((s.filter fun i => r ≤ k i).card : ℝ) ≤ D / r ^ 2) :
    (1 - a) * (∑ i ∈ s, (k i ^ 2 / log (2*k i) ^ a - t ^ 2 / log (2*t) ^ a)) ≤
      2 * D * (log (2*n) ^ (1 - a) - log (2*t) ^ (1 - a)) := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty, mul_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (rpow_le_rpow
        (log_nonneg (by linarith only [ht]))
        (log_le_log (by linarith only [ht]) (mul_le_mul_of_nonneg_left htn (by norm_num)))
        (sub_nonneg.mpr ha'.le)))
    obtain ⟨i,hi,hmin⟩ := s.exists_min_image k hs
    obtain ⟨hl,hr⟩ := hk i hi
    have hmass := htail (k i) hl
    rw [filter_true_of_mem hmin] at hmass
    have hadd := logRichTail_increment ht hl hD ha ha' (by positivity) hmass
    have hrec : (1 - a) *
        (∑ j ∈ s, (k j ^ 2 / log (2*k j) ^ a - k i ^ 2 / log (2*k i) ^ a)) ≤
          2 * D * (log (2*n) ^ (1 - a) - log (2*k i) ^ (1 - a)) := by
      rw [← sum_erase_add _ _ hi, sub_self, add_zero]
      exact ih (s.erase i) (erase_ssubset hi) (ht.trans hl) hr
        (fun j hj => ⟨hmin j (mem_of_mem_erase hj), (hk j (mem_of_mem_erase hj)).2⟩)
        (fun r h => (Nat.cast_le.mpr (card_le_card
          (filter_subset_filter _ (erase_subset i s)))).trans (htail r (hl.trans h)))
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hrec ⊢
    linarith only [hrec,hadd]

/-- An inverse-square upper tail controls the weighted second moment, uniformly in the
size of the support. The exponent can approach one from below at the stated cost. -/
theorem sum_sq_log_rpow_le_of_inv_sq_tail (s : Finset ι) (k : ι → ℝ)
    {n D a : ℝ} (hn : 2 ≤ n) (hD : 0 ≤ D) (ha : 0 ≤ a) (ha' : a < 1)
    (hk : ∀ i ∈ s, 2 ≤ k i ∧ k i ≤ n)
    (htail : ∀ t : ℝ, 2 ≤ t → ((s.filter fun i => t ≤ k i).card : ℝ) ≤ D / t ^ 2) :
    (∑ i ∈ s, k i ^ 2 * (log (2*n) / log (2*k i)) ^ a) ≤
      (2 / (1 - a)) * D * log (2*n) := by
  have hb := sub_pos.mpr ha'
  have htop : 0 < log (2*n) := log_pos (by linarith only [hn])
  have hexcess := logRichTail_excess s k hD ha ha' le_rfl hn hk htail
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul] at hexcess
  have hbase : (1 - a) * ((s.card : ℝ) * (2 ^ 2 / log (2*2) ^ a)) ≤
      2 * D * log (2*2) ^ (1 - a) := by
    have hmass := htail 2 le_rfl
    rw [filter_true_of_mem (fun i hi => (hk i hi).1), le_div_iff₀ (by norm_num)] at hmass
    have hlog : 0 < log (2*2) := log_pos (by norm_num)
    have hcoef : 1 - a ≤ 2 * log (2*2) := by
      have hl := log_le_sub_one_of_pos (show (0:ℝ) < (2*2)⁻¹ by norm_num)
      rw [log_inv, show ((2:ℝ)*2)⁻¹ = 1 / 4 by norm_num] at hl
      norm_num at hl ⊢
      linarith only [hl,ha]
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_iff₀ (rpow_pos_of_pos hlog a),
      mul_assoc (2 * D), ← Real.rpow_add hlog, sub_add_cancel, Real.rpow_one]
    exact (mul_le_mul_of_nonneg_left hmass hb.le).trans
      ((mul_le_mul_of_nonneg_right hcoef hD).trans_eq (by ring))
  have havg : (1 - a) * (∑ i ∈ s, k i ^ 2 / log (2*k i) ^ a) ≤
      2 * D * log (2*n) ^ (1 - a) := by linarith only [hexcess,hbase]
  have hsum : (∑ i ∈ s, k i ^ 2 * (log (2*n) / log (2*k i)) ^ a) =
      (∑ i ∈ s, k i ^ 2 / log (2*k i) ^ a) * log (2*n) ^ a := by
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [Real.div_rpow htop.le (log_nonneg (by linarith only [(hk i hi).1]))]
    ring
  rw [hsum, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hb]
  have h := mul_le_mul_of_nonneg_right havg (rpow_pos_of_pos htop a).le
  rw [mul_assoc (2 * D), ← Real.rpow_add htop, sub_add_cancel, Real.rpow_one] at h
  linarith only [h]

end Finset
