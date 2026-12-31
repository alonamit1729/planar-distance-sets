module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorbing the partition errors in (2.9)

Both cutoff ratios R/H and RH/K give the same exponential saving.
The threshold for absorbing L into that saving is absolute.
-/

public section

open Real Filter

namespace PriceEntropy

/-- The final cost estimate for the partition argument. Only positivity of
the ambient population is needed once the two cutoff costs are available.
The threshold in L is uniform over the cell mass and ambient population. -/
theorem partition_budget (C : ℝ) (hC : 1 ≤ C) :
    ∀ᶠ L : ℝ in atTop, ∀ (r n : ℝ), 0 ≤ r → 0 < n →
      let K := exp (L^(3/20 : ℝ))
      let R := exp (L^(3/20 : ℝ)/10)
      let H := exp (L^(3/20 : ℝ)/2)
      20000 * n * (12 * L * (8*C)^3 * (√r + R/H) * n^2 +
        R * H / n * (80*C^2 * (n^3 * L)) / K) ≤
          10^9 * C^3 * n^3 * (L * √r + exp (-(L^(3/20 : ℝ))/4)) := by
  have ho := isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 3 / 20)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    ho.bound (by norm_num : (0 : ℝ) < 3 / 20)] with L hL hlog
  intro r n hr hn K R H
  let X := L ^ (3/20 : ℝ)
  have hLp := zero_lt_one.trans_le hL
  have hCp := zero_lt_one.trans_le hC
  have herr : L * exp (-2 * X/5) ≤ exp (-X/4) := by
    change ‖log L‖ ≤ 3/20 * ‖X‖ at hlog
    rw [norm_of_nonneg (log_nonneg hL), norm_of_nonneg (rpow_nonneg hLp.le _)] at hlog
    rw [← log_le_log_iff (mul_pos hLp (exp_pos _)) (exp_pos _),
      log_mul hLp.ne' (exp_pos _).ne', log_exp, log_exp]
    linarith only [hlog]
  have h₁ : R / H = exp (-2 * X/5) := by
    change exp (X/10) / exp (X/2) = _
    rw [← exp_sub]
    congr 1
    ring
  have h₂ : R * H / K = exp (-2 * X/5) := by
    change exp (X/10) * exp (X/2) / exp X = _
    rw [← exp_add, ← exp_sub]
    congr 1
    ring
  have h₃ : R * H / n * (80*C^2 * (n^3 * L)) / K =
      80 * C^2 * n^2 * (L * exp (-2 * X/5)) := by
    rw [← h₂]
    have hk : 0 < K := exp_pos _
    field_simp
  rw [h₁,h₃]
  have hcmp : C^2 ≤ C^3 := pow_le_pow_right₀ hC (by decide)
  have hu : C^2 * n^3 * (L * exp (-2 * X/5)) ≤ C^3 * n^3 * exp (-X/4) :=
    mul_le_mul (mul_le_mul_of_nonneg_right hcmp (by positivity)) herr
      (mul_nonneg hLp.le (exp_pos _).le) (by positivity)
  have hv := mul_le_mul_of_nonneg_left herr (show 0 ≤ C^3 * n^3 by positivity)
  have hpos : 0 ≤ C^3 * n^3 * exp (-X/4) := by positivity
  have hmain : 0 ≤ C^3 * n^3 * (L * √r) := by positivity
  change _ ≤ 10^9 * C^3 * n^3 * (L * √r + exp (-X/4))
  linarith only [hu,hv,hpos,hmain]

end PriceEntropy
