module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Incidence estimates for rich motions

The motion count bounds the number of incident points at a given threshold.
Applying the point-line estimate to those points and to the lines for an event
gives a sum of four terms, with the event density retained only in the leading
term. The exponents here are chosen to sum over dyadic motion sizes directly.
-/

public section

namespace PriceEntropy

private theorem rich_motion_power {C n t m q : ℝ} (hC : 1 ≤ C) (hn : 0 < n) (ht : 0 < t)
    (hm : 0 ≤ m) (hm' : m ≤ C * n ^ 3 / t ^ 2) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    m ^ q ≤ C * n ^ (3 * q) / t ^ (2 * q) := by
  have hc := zero_le_one.trans hC
  apply (Real.rpow_le_rpow hm hm' hq).trans
  rw [Real.div_rpow (by positivity) (by positivity),
      Real.mul_rpow hc (by positivity), ← Real.rpow_natCast_mul hn.le,
      ← Real.rpow_natCast_mul ht.le]
  norm_num only [Nat.cast_ofNat]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le hC hq') (by positivity))
    (by positivity)

/-- Direct numerical reduction of a point-line incidence estimate for the
motions of multiplicity at least `t`, given the rich-motion bound for their
number `m`. Here `M` is the number of event lines, at most `α n²`. Both
incidence constants are bounded above by `C`. -/
theorem incidence_scale {C n t α m M I : ℝ} (hC : 1 ≤ C) (hn : 0 < n) (ht : 0 < t)
    (ha : 0 ≤ α) (ha' : α ≤ 1) (hm : 0 ≤ m) (hm' : m ≤ C * n ^ 3 / t ^ 2)
    (hM : 0 ≤ M) (hM' : M ≤ α * n ^ 2)
    (hI : I ≤ C * (m ^ (1 / 2 : ℝ) * M ^ (3 / 4 : ℝ) +
      m ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) + m + M)) :
    I ≤ C ^ 2 * n ^ 3 * α ^ (3 / 4 : ℝ) / t + C ^ 2 * n ^ 3 / t ^ (4 / 3 : ℝ) +
      C ^ 2 * n ^ 3 / t ^ 2 + C ^ 2 * n ^ 2 := by
  have hc := zero_le_one.trans hC
  have hM₀ : M ≤ n ^ 2 := hM'.trans (mul_le_of_le_one_left (sq_nonneg _) ha')
  have h₁ : m ^ (1 / 2 : ℝ) * M ^ (3 / 4 : ℝ) ≤ C * n ^ 3 * α ^ (3 / 4 : ℝ) / t := by
    refine (mul_le_mul (rich_motion_power (q := 1 / 2) hC hn ht hm hm' (by norm_num) (by norm_num))
      (Real.rpow_le_rpow hM hM' (by norm_num : (0 : ℝ) ≤ 3 / 4)) (by positivity)
      (by positivity)).trans_eq ?_
    rw [Real.mul_rpow ha (sq_nonneg n), ← Real.rpow_natCast_mul hn.le,
      div_mul_eq_mul_div, mul_mul_mul_comm, ← Real.rpow_add hn]
    norm_num [Real.rpow_ofNat]
    ring
  have h₂ : m ^ (2 / 3 : ℝ) * M ^ (1 / 3 : ℝ) * n ^ (1 / 3 : ℝ) ≤
      C * n ^ 3 / t ^ (4 / 3 : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (mul_le_mul
      (rich_motion_power (q := 2 / 3) hC hn ht hm hm' (by norm_num) (by norm_num))
      (Real.rpow_le_rpow hM hM₀ (by norm_num : (0 : ℝ) ≤ 1 / 3))
      (by positivity) (by positivity)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_natCast_mul hn.le, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_assoc C,
      ← Real.rpow_add hn, mul_assoc C, ← Real.rpow_add hn]
    norm_num [Real.rpow_ofNat]
  have h₄ : M ≤ C * n ^ 2 := hM₀.trans (le_mul_of_one_le_left (sq_nonneg _) hC)
  apply hI.trans
  refine (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add h₁ h₂) hm') h₄)
    hc).trans_eq ?_
  ring

/-- Cover a nonempty middle range by dyadic blocks starting at `K`, with
an explicit bound on the number of blocks. -/
theorem exists_middle_scale {n K : ℝ} (hK : 1 ≤ K) (hn : K ^ 2 ≤ n) :
    ∃ m : ℕ, 2 ^ m * K ≤ n / K ∧ n / K < 2 ^ (m + 1) * K ∧
      (m : ℝ) + 1 ≤ 2 * Real.log (2 * n) := by
  have hk := zero_lt_one.trans_le hK
  have hp : 0 < n := (pow_pos hk 2).trans_le hn
  have hnear : 1 ≤ n / K / K := by
    rw [le_div_iff₀ hk, one_mul, le_div_iff₀ hk, ← sq]
    exact hn
  obtain ⟨m, hm, hm'⟩ := exists_nat_pow_near hnear (by norm_num : (1 : ℝ) < 2)
  refine ⟨m, (le_div_iff₀ hk).mp hm, (div_lt_iff₀ hk).mp hm', ?_⟩
  have hmn : (2 : ℝ) ^ m ≤ n := hm.trans
    ((div_le_self (by positivity) hK).trans (div_le_self hp.le hK))
  have hlog := Real.log_le_log (by positivity) hmn
  rw [Real.log_pow] at hlog
  have hhalf : 1 / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  rw [Real.log_mul (by norm_num) hp.ne']
  linarith only [hlog, mul_le_mul_of_nonneg_left hhalf (by positivity : 0 ≤ (m : ℝ)), hhalf]

/-- Lower bound on the logarithmic scale for a set with at least two points. -/
theorem one_le_log_twice {n : ℝ} (hn : 2 ≤ n) : 1 ≤ Real.log (2 * n) := by
  have hhalf : 1 / 2 ≤ Real.log 2 := by
    convert Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2) using 1
    norm_num
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith only [hhalf, Real.log_le_log (by norm_num) hn]

/-- Absorb the geometric tails, final dyadic overshoot and translation
contribution into a common event-count bound. -/
theorem middle_rescale {n K C α : ℝ} {m : ℕ} (hn : 2 ≤ n) (hK : 1 ≤ K)
    (hC : 1 ≤ C) (ha : 0 ≤ α) (hm : 2 ^ m * K ≤ n / K)
    (hl : (m : ℝ) + 1 ≤ 2 * Real.log (2 * n)) :
    2 * (((↑(m + 1 : ℕ) : ℝ) + 1) * (C ^ 2 * n ^ 3 * α ^ (3 / 4 : ℝ)) +
      10 * (C ^ 2 * n ^ 3) / K ^ (1 / 3 : ℝ) + 2 * (C ^ 2 * n ^ 3) / K +
      2 * (C ^ 2 * n ^ 2) * (2 ^ (m + 1) * K)) + n ^ 3 / K ≤
      40 * C ^ 2 * (n ^ 3 * Real.log (2 * n)) * (α ^ (3 / 4 : ℝ) + K ^ (-(1 / 3) : ℝ)) := by
  let L := Real.log (2 * n)
  let B := C ^ 2 * n ^ 3
  let R := B / K ^ (1 / 3 : ℝ)
  have hL : 1 ≤ L := one_le_log_twice hn
  have hn₀ : 0 < n := by linarith
  have hk := zero_lt_one.trans_le hK
  have hB : 0 ≤ B := by unfold B; positivity
  have hR : 0 ≤ R := by unfold R; positivity
  have hscale : B / K ≤ R := div_le_div_of_nonneg_left hB (by positivity)
    (Real.rpow_le_self_of_one_le hK (by norm_num))
  have hT : n ^ 3 / K ≤ R := le_trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left (pow_nonneg hn₀.le 3) (one_le_pow₀ hC)) hk.le) hscale
  have hu : 2 * (C ^ 2 * n ^ 2) * (2 ^ (m + 1) * K) ≤ 4 * R := by
    rw [pow_succ' (2 : ℝ) m, mul_assoc (2 : ℝ) _ K]
    calc
      _ ≤ 2 * (C ^ 2 * n ^ 2) * (2 * (n / K)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity)
      _ = 4 * (B / K) := by unfold B; ring
      _ ≤ 4 * R := mul_le_mul_of_nonneg_left hscale (by norm_num)
  have hl' : ((↑(m + 1 : ℕ) : ℝ) + 1) ≤ 20 * L := by
    push_cast
    change (m : ℝ) + 1 ≤ 2 * L at hl
    linarith only [hl, hL]
  have h₁ := mul_le_mul_of_nonneg_right hl' (show 0 ≤ B * α ^ (3 / 4 : ℝ) by positivity)
  have h₂ : 33 * R ≤ 40 * L * R :=
    mul_le_mul_of_nonneg_right (by linarith only [hL]) hR
  rw [Real.rpow_neg hk.le]
  unfold R B L at *
  linear_combination 2 * h₁ + 4 * hscale + 2 * hu + hT + h₂

end PriceEntropy
