module

public import Application.TwoOrientations
import Reusable.Analysis.LogRichTail
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The logarithmic moment for either orientation

Each realized label with `k` matches occurs exactly `k(k-1)` times. The exponent
`5/4` on the loss gives exponent `15/16` in the weighted inverse-square estimate.
-/

@[expose] public noncomputable section

open Finset Real

namespace PriceEntropy

variable {Y : Type*} [Fintype Y]

/-- Logarithmic richness penalty for one label in the selected orientation. -/
def orientLoss (x : Y → ℂ) (b : Bool) (a : ℂ × ℂ) : ℝ :=
  (log (2 * (Fintype.card Y : ℝ)) / log (2 * (orientCount x b a : ℝ))) ^ (3/4 : ℝ)

private theorem log_two_mul_card_nonneg (n : ℕ) : 0 ≤ log (2 * (n : ℝ)) := by
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using log_natCast_nonneg (2*n)

/-- Even a label that is absent has nonnegative penalty under totalized division. -/
theorem orientLoss_nonneg (x : Y → ℂ) (b : Bool) (a : ℂ × ℂ) : 0 ≤ orientLoss x b a :=
  Real.rpow_nonneg (div_nonneg (log_two_mul_card_nonneg _) (log_two_mul_card_nonneg _)) _

/-- One constant bounds both orientation moments on every finite injective
configuration. No disjointness of the compared segments is required. -/
theorem orient_log_moment : ∃ D : ℝ, 1 ≤ D ∧
    ∀ {Y : Type*} [Fintype Y] (x : Y → ℂ), Function.Injective x → 2 ≤ Fintype.card Y →
      ∀ b : Bool, (∑ p : ↥(wholePairs x), (orientLoss x b (orientMotion x b p)) ^ (5/4 : ℝ)) ≤
        D * ((Fintype.card Y : ℝ)^3 * log (2 * (Fintype.card Y : ℝ))) := by
  obtain ⟨C,hC,htail⟩ := orient_tail
  refine ⟨32 * C, by linarith only [hC], ?_⟩
  intro Y _ x hx hn b
  have hm : Set.MapsTo (orientMotion x b) ((univ : Finset ↥(wholePairs x)) : Set _)
      (orientLabels x b : Set _) :=
    fun p _ => mem_image_of_mem _ (mem_univ p)
  have hN : 2 ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hn
  have hD := mul_nonneg (zero_le_one.trans hC) (pow_nonneg (Nat.cast_nonneg (α := ℝ)
    (Fintype.card Y)) 3)
  have hk (a) (ha : a ∈ orientLabels x b) :
      2 ≤ (orientCount x b a : ℝ) ∧ (orientCount x b a : ℝ) ≤ (Fintype.card Y : ℝ) := by
    obtain ⟨hl,hu,_⟩ := orient_fiber hx ha
    exact_mod_cast And.intro hl hu
  have ht := sum_sq_log_rpow_le_of_inv_sq_tail (orientLabels x b)
    (fun a => (orientCount x b a : ℝ)) (a := 15/16) hN hD (by norm_num) (by norm_num)
    hk (htail x hx b)
  rw [show (2:ℝ) / (1 - 15/16) = 32 by norm_num] at ht
  refine le_trans ?_ (ht.trans_eq (by ring))
  rw [← sum_fiberwise_of_maps_to hm (fun p => orientLoss x b (orientMotion x b p) ^ (5/4 : ℝ))]
  refine sum_le_sum fun a ha => ?_
  have hf := (orient_fiber hx ha).2.2
  have hratio := div_nonneg (log_two_mul_card_nonneg (Fintype.card Y))
    (log_two_mul_card_nonneg (orientCount x b a))
  calc
    _ = ∑ _p ∈ univ.filter (fun p => orientMotion x b p = a), orientLoss x b a ^ (5/4 : ℝ) :=
      sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul, hf, orientLoss, ← Real.rpow_mul hratio,
        show (3/4:ℝ) * (5/4) = 15/16 by norm_num, sq (orientCount x b a : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (Nat.cast_nonneg _))
        (Real.rpow_nonneg hratio _)

/-- Richness at least the tenth root of the population makes the logarithmic
loss uniformly bounded, without an asymptotic threshold. -/
theorem orientLoss_le (x : Y → ℂ) (b : Bool) (a : ℂ × ℂ) (hn : 2 ≤ Fintype.card Y)
    (ha : (Fintype.card Y : ℝ) ^ (1/10 : ℝ) ≤ (orientCount x b a : ℝ)) :
    orientLoss x b a ≤ 10 := by
  have hN : 2 ≤ (Fintype.card Y : ℝ) := by exact_mod_cast hn
  have hp := zero_lt_two.trans_le hN
  have hk := (one_le_rpow (one_le_two.trans hN) (by norm_num : (0 : ℝ) ≤ 1/10)).trans ha
  have hlog := log_le_log (rpow_pos_of_pos hp _) ha
  rw [Real.log_rpow hp] at hlog
  have hd : 0 < log (2 * (orientCount x b a : ℝ)) := log_pos (by linarith only [hk])
  have hratio : log (2 * (Fintype.card Y : ℝ)) / log (2 * (orientCount x b a : ℝ)) ≤ 10 := by
    rw [div_le_iff₀ hd, log_mul (by norm_num) hp.ne',
      log_mul (by norm_num) (zero_lt_one.trans_le hk).ne']
    linarith only [hlog, log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hpos := div_nonneg (log_two_mul_card_nonneg (Fintype.card Y)) hd.le
  unfold orientLoss
  refine (Real.rpow_le_rpow hpos hratio (by norm_num : (0:ℝ) ≤ 3/4)).trans ?_
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 10)
    (by norm_num : (3:ℝ)/4 ≤ 1)).trans_eq (Real.rpow_one 10)

end PriceEntropy
