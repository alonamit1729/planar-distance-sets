module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The grid averaging rate for the box argument in §29

The number of complete steps is controlled from below using the upper
bound for the length of a step. All other estimates are uniform in the
number of blocks.
-/

public section

open Filter Real

namespace PriceEntropy

private theorem box_step_count {q J : ℝ} {m : ℕ} (hq : 8 ≤ q)
    (hJ : J ≤ 2 * q ^ 12) (ht : q ^ 40 ≤ 2 * ((m : ℝ) + 1) * J) :
    q ^ 13 ≤ 8 * (m : ℝ) := by
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ : 0 < q := by linarith
  have h : q ^ 13 * q ^ 12 ≤ 4 * ((m : ℝ) + 1) * q ^ 12 := by
    rw [← pow_add]
    calc
      _ ≤ q ^ 40 := pow_le_pow_right₀ hq₁ (by decide)
      _ ≤ _ := ht.trans ((mul_le_mul_of_nonneg_left hJ (by positivity :
        0 ≤ 2 * ((m : ℝ) + 1))).trans_eq (by ring))
  have h' := le_of_mul_le_mul_right h (pow_pos hq₀ 12)
  have hq' : q ≤ q ^ 13 := by
    simpa only [pow_one] using pow_le_pow_right₀ hq₁ (by decide : 1 ≤ 13)
  linarith only [hq, hq', h']

/-- The finite numerator in `NestedGrid.planar_grid_step` divided by the
number of complete steps is eventually at most any fixed positive gap
times the number of blocks. Here `N` and `S` are log label counts, `E`
is the log error in maximal reference mass and `B` bounds the logarithm
of the last-cell covering count. No upper bound on the rank is required. -/
theorem eventually_box_grid_rate (c M : ℝ) (hM : 1 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ q : ℝ in atTop, ∀ (m r : ℕ) (J A N S E B : ℝ),
      1 ≤ r → q ^ 12 ≤ J → J ≤ 2 * q ^ 12 →
      q ^ 40 ≤ 2 * ((m : ℝ) + 1) * J → A ≤ M * log q → 1 ≤ A →
      N ≤ M * r * J → S ≤ M * r * J → E ≤ M * q ^ 2 → B ≤ M * r * J →
      2 * N + S + 2 * E + 2 * B + c * A ≤ (m : ℝ) * (r * δ) ∧ 0 < m := by
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    eventually_ge_atTop (16 * (7 + |c|) * M / δ)] with q hq hδq
  intro m r J A N S E B hr hJ hJ' ht hA ha hN hS hE hB
  have hm := box_step_count hq hJ' ht
  have hq₁ : 1 ≤ q := by linarith
  have hq₀ := zero_lt_one.trans_le hq₁
  have hM₀ := zero_lt_one.trans_le hM
  have hr₁ : (1 : ℝ) ≤ r := Nat.one_le_cast.mpr hr
  have hJ₀ := (pow_pos hq₀ 12).trans_le hJ
  have hqJ : q ≤ J := by
    simpa only [pow_one] using (pow_le_pow_right₀ hq₁ (by decide : 1 ≤ 12)).trans hJ
  have hMJ : M * J ≤ M * r * J :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM₀.le hr₁) hJ₀.le
  have hE' := hE.trans ((mul_le_mul_of_nonneg_left
    ((pow_le_pow_right₀ hq₁ (by decide : 2 ≤ 12)).trans hJ) hM₀.le).trans hMJ)
  have hA' := hA.trans ((mul_le_mul_of_nonneg_left
    ((log_le_self hq₀.le).trans hqJ) hM₀.le).trans hMJ)
  have hc : c * A ≤ |c| * (M * r * J) :=
    mul_le_mul (le_abs_self _) hA' (zero_le_one.trans ha) (abs_nonneg _)
  constructor
  · calc
      _ ≤ (7 + |c|) * (M * r * J) := by linarith only [hN, hS, hE', hB, hc]
      _ ≤ (7 + |c|) * (M * r * (2 * q ^ 12)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJ' (by positivity)) (by positivity)
      _ = (16 * (7 + |c|) * M) * (r * q ^ 12 / 8) := by ring
      _ ≤ q * δ * (r * q ^ 12 / 8) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hδq) (by positivity)
      _ = q ^ 13 / 8 * (r * δ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by linarith only [hm]))
        (by positivity)
  · exact Nat.cast_pos.mp (show (0 : ℝ) < m by linarith only [hm, pow_pos hq₀ 13])

end PriceEntropy
