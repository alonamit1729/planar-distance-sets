module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Radial integrals of powers of one plus the squared norm

In real dimensions two and four the radial change of variables `u = 1 + r ^ 2`
reduces the integral to a linear combination of pure powers on `(1, ∞)`.
No inner product or particular normalization of additive Haar measure is required.
-/

public section

open Set Metric Module Real
namespace MeasureTheory

private theorem integral_sq_add_one_Ioi (g : ℝ → ℝ) :
    (∫ r : ℝ in Ioi 0, 2 * r * g (1 + r ^ 2)) = ∫ u : ℝ in Ioi 1, g u := by
  let f := fun r : ℝ => 1 + r ^ 2
  have hd : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt f (2 * r) (Ioi 0) r := by
    intro r _
    apply HasDerivAt.hasDerivWithinAt
    simpa [f] using (hasDerivAt_pow 2 r).const_add 1
  have hi : InjOn f (Ioi 0) := by
    intro x hx y hy h
    exact (sq_eq_sq₀ hx.out.le hy.out.le).mp (add_left_cancel h)
  have hf : f '' Ioi 0 = Ioi 1 := by
    ext u
    rw [mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact lt_add_of_pos_right _ (sq_pos_of_pos hx)
    · intro h
      exact ⟨√(u - 1), sqrt_pos.mpr (sub_pos.mpr h), by
        unfold f
        rw [sq_sqrt (sub_pos.mpr h).le]
        ring⟩
  rw [← hf, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro r hr
  simp only [f, abs_of_nonneg (mul_nonneg zero_le_two hr.out.le), smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The integral of a negative power of one plus the squared norm in dimension two. -/
theorem integral_one_add_norm_sq_rpow_finrank_two (hd : finrank ℝ E = 2)
    {t : ℝ} (ht : 1 < t) :
    (∫ x : E, (1 + ‖x‖ ^ 2) ^ (-t) ∂μ) = μ.real (ball 0 1) / (t - 1) := by
  have : Nontrivial E := (finrank_pos_iff (R := ℝ)).mp (by omega)
  have h := integral_sq_add_one_Ioi (fun u => u ^ (-t))
  rw [integral_Ioi_rpow_of_lt (by linarith : -t < -1) zero_lt_one, one_rpow,
    show -t + 1 = -(t - 1) by ring, neg_div_neg_eq] at h
  simp only [mul_assoc, integral_const_mul] at h
  rw [integral_fun_norm_addHaar μ (fun r : ℝ => (1 + r ^ 2) ^ (-t)), hd]
  norm_num [nsmul_eq_mul, smul_eq_mul]
  rw [div_eq_mul_one_div, ← h]
  ring

/-- The integral of a negative power of one plus the squared norm in dimension four. -/
theorem integral_one_add_norm_sq_rpow_finrank_four (hd : finrank ℝ E = 4)
    {t : ℝ} (ht : 2 < t) :
    (∫ x : E, (1 + ‖x‖ ^ 2) ^ (-t) ∂μ) =
      2 * μ.real (ball 0 1) / ((t - 2) * (t - 1)) := by
  have : Nontrivial E := (finrank_pos_iff (R := ℝ)).mp (by omega)
  have h := integral_sq_add_one_Ioi (fun u => u ^ (1 + -t) - u ^ (-t))
  have h₁ : 1 + -t < -1 := by linarith
  have h₂ : -t < -1 := by linarith
  have hs (r : ℝ) :
      2 * r * ((1 + r ^ 2) ^ (1 + -t) - (1 + r ^ 2) ^ (-t)) =
        2 * (r ^ 3 * (1 + r ^ 2) ^ (-t)) := by
    rw [Real.rpow_add (by positivity : 0 < 1 + r ^ 2), Real.rpow_one]
    ring
  simp only [hs, integral_const_mul] at h
  rw [integral_sub (integrableOn_Ioi_rpow_of_lt h₁ zero_lt_one)
    (integrableOn_Ioi_rpow_of_lt h₂ zero_lt_one),
    integral_Ioi_rpow_of_lt h₁ zero_lt_one, integral_Ioi_rpow_of_lt h₂ zero_lt_one,
    one_rpow, one_rpow, show 1 + -t + 1 = -(t - 2) by ring, show -t + 1 = -(t - 1) by ring,
    neg_div_neg_eq, neg_div_neg_eq, div_sub_div _ _ (by linarith : t - 2 ≠ 0)
      (by linarith : t - 1 ≠ 0), show 1 * (t - 1) - (t - 2) * 1 = 1 by ring] at h
  rw [integral_fun_norm_addHaar μ (fun r : ℝ => (1 + r ^ 2) ^ (-t)), hd]
  norm_num [nsmul_eq_mul, smul_eq_mul]
  rw [div_eq_mul_one_div, ← h]
  ring

/-- For half-dimension one or two, the radial masses at exponents
`3 * β / 2` and `2 * β` are in ratio `β + 1`. -/
theorem radial_beta_ratio {β : ℕ} (hd : finrank ℝ E = 2 * β) (hb : β = 1 ∨ β = 2) :
    let a := fun t : ℝ => ∫ x : E, (1 + ‖x‖ ^ 2) ^ (-t) ∂μ
    0 < a (2 * (β : ℝ)) ∧ a (3 * (β : ℝ) / 2) = ((β : ℝ) + 1) * a (2 * (β : ℝ)) := by
  have hp : 0 < μ.real (ball 0 1) :=
    ENNReal.toReal_pos (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne
  rcases hb with rfl | rfl
  · norm_num at hd
    simp only [Nat.cast_one, mul_one]
    rw [integral_one_add_norm_sq_rpow_finrank_two μ hd (by norm_num : (1 : ℝ) < 2),
      integral_one_add_norm_sq_rpow_finrank_two μ hd (by norm_num : (1 : ℝ) < 3 / 2)]
    constructor
    · positivity
    · ring
  · norm_num at hd
    simp only [Nat.cast_ofNat]
    rw [show (2 : ℝ) * 2 = 4 by norm_num, show (3 : ℝ) * 2 / 2 = 3 by norm_num,
      integral_one_add_norm_sq_rpow_finrank_four μ hd (by norm_num : (2 : ℝ) < 4),
      integral_one_add_norm_sq_rpow_finrank_four μ hd (by norm_num : (2 : ℝ) < 3)]
    constructor
    · positivity
    · ring

end MeasureTheory
