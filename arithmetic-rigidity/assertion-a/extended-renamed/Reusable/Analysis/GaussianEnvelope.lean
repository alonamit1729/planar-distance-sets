module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# A Gaussian envelope under bounded displacement

A Gaussian at one center is controlled by a wider Gaussian at a second
center. The radii enter only through the triangle inequality.
-/

@[expose] public section

namespace Real

/-- Radial Gaussian profile at scale `σ` in dimension `D`, with the constant
`c` left free to accommodate different choices of volume measure. -/
noncomputable def radialGaussian (D : ℕ) (c σ r : ℝ) :=
  c / σ ^ D * exp (-(r ^ 2) / (2 * σ ^ 2))

/-- Dilation of the scale by `1 + ε` absorbs a displacement of at most `R`.
Here `s` is the radius before displacement and `t` is the radius afterwards. -/
theorem radialGaussian_le_dilate {D : ℕ} {c σ ε R s t : ℝ}
    (hc : 0 ≤ c) (hs : 0 < σ) (he : 0 < ε) (hr : 0 ≤ R)
    (ht : 0 ≤ t) (hst : t ≤ s + R) (hsp : 0 ≤ s) :
    radialGaussian D c σ s ≤
      ((1 + ε) ^ D * exp (R ^ 2 / (2 * ε * σ ^ 2))) * radialGaussian D c ((1 + ε) * σ) t := by
  have hp : 0 < 1 + ε := by positivity
  have hw : ε * t ^ 2 ≤ (ε * s ^ 2 + R ^ 2) * (1 + ε) ^ 2 := by
    have hsq := mul_le_mul_of_nonneg_left
      ((pow_le_pow_iff_left₀ ht (add_nonneg hsp hr) (by decide : (2 : ℕ) ≠ 0)).mpr hst) he.le
    have hex : 0 ≤ (ε * s ^ 2 + R ^ 2) * ε * (1 + ε) := by positivity
    linear_combination hsq + sq_nonneg (ε * s - R) + hex
  have hx : -(s ^ 2) / (2 * σ ^ 2) ≤
      R ^ 2 / (2 * ε * σ ^ 2) + -(t ^ 2) / (2 * ((1 + ε) * σ) ^ 2) := by
    field_simp
    linear_combination hw
  unfold radialGaussian
  refine (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (by positivity : 0 ≤ c / σ ^ D)).trans_eq ?_
  rw [exp_add, mul_pow]
  field_simp
  rw [mul_pow, mul_assoc]

end Real
