module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The final scale comparison of §28

All thresholds on the box parameter are uniform in the size parameter and in the
admissible mean. We allow the full density loss in the weighted Cauchy bound before
specializing to the entire square.
-/

public section
open Real Filter
namespace PriceEntropy

private theorem rectangle_log_size {T L : ℝ} (ht : 0 < T) (hl : 0 < L)
    (hs : T^(100000000:ℕ) ≤ L^(1/1000:ℝ)) :
    100000000000 * log T ≤ log L := by
  have h := log_le_log (pow_pos ht 100000000) hs
  rw [log_pow, Nat.cast_ofNat, log_rpow hl] at h
  linarith only [h]

private theorem rectangle_sum_loss {T L η : ℝ}
    (ht : 5000000 ≤ T) (hl : 0 < L) (hg : 100000000000 * log T ≤ log L)
    (hη : 0 ≤ η) (he : η ≤ (T^(100000000:ℕ))^(-(3/5):ℝ)) :
    η^(1/5:ℝ) + exp (-(T^3)) + L^(-(15/1000):ℝ) ≤ 3 * exp (-(5000000 * log T)) := by
  have ht₁ : 1 ≤ T := by linarith only [ht]
  have ht₀ := zero_lt_one.trans_le ht₁
  have htlog := log_nonneg ht₁
  have ha : η^(1/5:ℝ) ≤ exp (-(5000000 * log T)) := by
    apply (rpow_le_rpow hη he (by norm_num : (0:ℝ) ≤ 1/5)).trans
    have hp := pow_pos ht₀ 100000000
    rw [rpow_def_of_pos (rpow_pos_of_pos hp _), log_rpow hp, log_pow, Nat.cast_ofNat,
      exp_le_exp]
    linarith only [htlog]
  have hb : exp (-(T^3)) ≤ exp (-(5000000 * log T)) := by
    rw [exp_le_exp]
    have h₂ : T ≤ T^2 := le_self_pow₀ ht₁ (by decide)
    have h₃ := mul_le_mul_of_nonneg_right ht (sq_nonneg T)
    linarith only [h₂, h₃, log_le_sub_one_of_pos ht₀]
  have hc : L^(-(15/1000):ℝ) ≤ exp (-(5000000 * log T)) := by
    rw [rpow_def_of_pos hl, exp_le_exp]
    linarith only [htlog, hg]
  exact (add_le_add (add_le_add ha hb) hc).trans_eq (by ring)

/-- Price §28. A lower bound on the squared density of `S^(-0.04)` suffices to force
the strict `S^(-0.60)` conclusion. Only the lower bound on the mean is needed here. -/
theorem eventually_rectangle_scale_density {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ L μ η : ℝ, 1 ≤ L →
      T^(100000000:ℕ) ≤ L^(1/1000:ℝ) → log L - 1300*log T ≤ μ → 0 ≤ η →
      (T^(100000000:ℕ))^(-(1/25):ℝ) ≤ C * Real.sqrt L * exp (-μ/2) *
        (η^(1/5:ℝ) + exp (-(T^3)) + L^(-(15/1000):ℝ)) →
      (T^(100000000:ℕ))^(-(3/5):ℝ) < η := by
  filter_upwards [eventually_ge_atTop (5000000:ℝ), eventually_ge_atTop (3*C)]
    with T ht hct
  intro L μ η hl hs hm hη hw
  have hl₀ := zero_lt_one.trans_le hl
  have ht₁ : 1 < T := by linarith only [ht]
  have ht₀ := zero_lt_one.trans ht₁
  have hC₀ := zero_lt_one.trans_le hC
  by_contra! he
  have hsum := rectangle_sum_loss ht hl₀ (rectangle_log_size ht₀ hl₀ hs) hη he
  have hp : Real.sqrt L * exp (-μ/2) ≤ exp (650 * log T) := by
    rw [sqrt_eq_rpow, rpow_def_of_pos hl₀, ← exp_add, exp_le_exp]
    linarith only [hm]
  apply (not_lt_of_ge hw)
  rw [mul_assoc C (Real.sqrt L)]
  calc
    _ ≤ C * exp (650 * log T) * (3 * exp (-(5000000 * log T))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp hC₀.le) hsum (by positivity) (by positivity)
    _ = (3*C) * (exp (650 * log T) * exp (-(5000000 * log T))) := by ring
    _ ≤ exp (log T) * (exp (650 * log T) * exp (-(5000000 * log T))) :=
      mul_le_mul_of_nonneg_right (hct.trans_eq (exp_log ht₀).symm) (by positivity)
    _ < (T^(100000000:ℕ))^(-(1/25):ℝ) := by
      rw [← exp_add, ← exp_add, rpow_def_of_pos (pow_pos ht₀ 100000000), log_pow,
        Nat.cast_ofNat, exp_lt_exp]
      linarith only [log_pos ht₁]

/-- Consequence for the whole square of ordered pairs, where the squared density is one. -/
theorem eventually_rectangle_scale {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ L μ η : ℝ, 1 ≤ L →
      T^(100000000:ℕ) ≤ L^(1/1000:ℝ) → log L - 1300*log T ≤ μ → μ ≤ log L + C →
      0 ≤ η → 1 ≤ C * Real.sqrt L * exp (-μ/2) *
        (η^(1/5:ℝ) + exp (-(T^3)) + L^(-(15/1000):ℝ)) →
      (T^(100000000:ℕ))^(-(3/5):ℝ) < η := by
  filter_upwards [eventually_ge_atTop (1:ℝ), eventually_rectangle_scale_density hC]
    with T ht h
  intro L μ η hl hs hm _ hη hw
  apply h L μ η hl hs hm hη
  exact (rpow_le_one_of_one_le_of_nonpos (one_le_pow₀ ht) (by norm_num)).trans hw

/-- The close numerical comparison at the end of §28. For every fixed upper error on
the mean, the contribution with both multiplicities small gains a factor `L^(-0.015)`. -/
theorem eventually_small_multiplicity_loss {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ T : ℝ in atTop, ∀ L μ : ℝ, 1 ≤ L →
      T^(100000000:ℕ) ≤ L^(1/1000:ℝ) → log L - 1300*log T ≤ μ → μ ≤ log L + C →
      L^(17/100:ℝ) * exp (-(99/100)*log 2 * μ) ≤
        L * exp (-(3*μ/2)) * L^(-(15/1000):ℝ) := by
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually
    (eventually_ge_atTop C)] with T ht hc
  intro L μ hl hs hlow hu
  have hl₀ := zero_lt_one.trans_le hl
  have hg := rectangle_log_size (zero_lt_one.trans_le ht) hl₀ hs
  have hm : 0 ≤ μ := by linarith only [hlow, hg, hC, hc]
  have h₂ := mul_le_mul_of_nonneg_right log_two_gt_d9.le hm
  rw [rpow_def_of_pos hl₀, rpow_def_of_pos hl₀]
  conv_rhs => lhs; lhs; rw [← exp_log hl₀]
  rw [← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith only [h₂, hu, hg, hc, hC]

/-- Normalize the squared weight after Cauchy--Schwarz on length classes. Here `ρ`
is the density in the lower mass bound, `U` is the first moment and `V` the second.
No logarithmic or asymptotic premise is needed for this calculation. -/
theorem rectangle_mass_normalize_density {n L μ C H X U V D ρ : ℝ}
    (hn : 0 < n) (hL : 1 ≤ L) (hC : 1 ≤ C) (hρ : 0 ≤ ρ)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hl : ρ * (n^2 * exp (-μ/2)) ≤ C * U) (hc : U^2 ≤ D * V) (hd : D ≤ n / √L)
    (hu : V ≤ H * (n^3*L) * exp (-3*μ/4)^2 * X) :
    ρ^2 ≤ (C^2 * H) * √L * exp (-μ/2) * X := by
  have hs : 0 < √L := sqrt_pos_of_pos (zero_lt_one.trans_le hL)
  have hexp : exp (-3*μ/4)^2 = exp (-μ/2)^2 * exp (-μ/2) := by
    rw [pow_two, pow_two, ← exp_add, ← exp_add, ← exp_add]
    congr 1
    ring
  have heq : n / √L * (H * (n^3*L) * exp (-3*μ/4)^2 * X) =
      (n^2 * exp (-μ/2))^2 * (H * √L * exp (-μ/2) * X) := by
    rw [hexp, div_mul_eq_mul_div, div_eq_iff hs.ne']
    conv_lhs => rw [← sq_sqrt (zero_le_one.trans hL)]
    ring
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (n^2 * exp (-μ/2))^2)).mp
  calc
    _ = (ρ * (n^2 * exp (-μ/2))) * (ρ * (n^2 * exp (-μ/2))) := by ring
    _ ≤ (C * U) * (C * U) :=
      mul_le_mul hl hl (by positivity) (mul_nonneg (zero_le_one.trans hC) hU)
    _ = C^2 * U^2 := by ring
    _ ≤ C^2 * (n / √L * (H * (n^3*L) * exp (-3*μ/4)^2 * X)) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul hd hu hV (hD.trans hd))) (sq_nonneg _)
    _ = _ := by rw [heq]; ring

/-- Whole-square normalization of the weighted comparison bound in §28. The two sign
premises on the factors of the second moment are redundant, retained for this interface. -/
theorem rectangle_mass_normalize {n L μ C H X U V D : ℝ}
    (hn : 0 < n) (hL : 1 ≤ L) (hC : 1 ≤ C) (_hH : 0 ≤ H) (_hX : 0 ≤ X)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hD : 0 ≤ D)
    (hl : n^2 * exp (-μ/2) ≤ C * U) (hc : U^2 ≤ D * V) (hd : D ≤ n / √L)
    (hu : V ≤ H * (n^3*L) * exp (-3*μ/4)^2 * X) :
    1 ≤ (C^2 * H) * √L * exp (-μ/2) * X := by
  simpa only [one_pow] using rectangle_mass_normalize_density hn hL hC zero_le_one hU hV hD
    (by rw [one_mul]; exact hl) hc hd hu

end PriceEntropy
