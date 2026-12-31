module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Quadratic error bounds for logarithmic perturbations

We estimate the log of a quantity known only up to a quadratic error.
The exponent four thirds also admits a global bound by factorization
after taking a cube root.
-/

public section

namespace Real

/-- On the entire half-line from `1 / 2` onward the linear approximation
to the logarithm at one has error at most the squared displacement. -/
theorem abs_log_sub_linear_le_sq {z : ℝ} (hz : 1 / 2 ≤ z) :
    |log z - (z - 1)| ≤ (z - 1) ^ 2 := by
  let x := z - 1
  let f := fun s : ℝ => log (1 + s * x) - s * x + (s * x) ^ 2
  let g := fun s : ℝ => s * x ^ 2 * (1 + 2 * (s * x)) / (1 + s * x)
  have hsx {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) : -(1 / 2) ≤ s * x := by
    have h : -(1 / 2) ≤ x := by unfold x; linarith
    linarith [mul_le_mul_of_nonneg_left h hs.1, hs.2]
  have hd (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (g s) s := by
    have hp : 1 + s * x ≠ 0 := by linarith [hsx hs]
    have ha := (hasDerivAt_id' s).mul_const x
    convert ((((ha.const_add 1).log hp).fun_sub ha).fun_add (ha.fun_pow 2)) using 1
    unfold g
    norm_num
    field_simp
    ring
  have hm : MonotoneOn f (Set.Icc 0 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hd s (interior_subset hs)).hasDerivWithinAt)
    intro s hs
    have h := hsx (interior_subset hs)
    exact div_nonneg (mul_nonneg (mul_nonneg (interior_subset hs).1 (sq_nonneg _))
      (by linarith)) (by linarith)
  have hl := hm (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp [f, x] at hl
  have hu := log_le_sub_one_of_pos (by linarith : 0 < z)
  exact abs_le.mpr ⟨by linarith, by linarith [sq_nonneg (z - 1)]⟩

/-- A quadratic error about one propagates through the logarithm.
The coefficient depends only on the bound for the linear term. -/
theorem abs_log_sub_le_of_linear_error {z a t c : ℝ} (hc : c ≤ 2)
    (ha : |a| ≤ c * |t|) (ht : |t| ≤ 1 / 8) (hz : |z - 1 - a| ≤ t ^ 2) :
    |log z - a| ≤ ((c + 1 / 8) ^ 2 + 1) * t ^ 2 := by
  have hzt : |z - 1| ≤ (c + 1 / 8) * |t| := by
    have h := abs_sub_le (z - 1) a 0
    simp only [sub_zero] at h
    have h' := mul_le_mul_of_nonneg_right ht (abs_nonneg t)
    rw [← sq, sq_abs] at h'
    linarith
  have hz' : 1 / 2 ≤ z := by
    linarith [(abs_le.mp hzt).1, mul_le_mul_of_nonneg_right hc (abs_nonneg t)]
  have hs := sq_le_sq' (abs_le.mp hzt).1 (abs_le.mp hzt).2
  rw [mul_pow, sq_abs] at hs
  linarith only [abs_sub_le (log z) (z - 1) a, abs_log_sub_linear_le_sq hz', hz, hs]

/-- Uniform quadratic remainder for the log of a normalized quadratic with
bounded linear coefficient and nonnegative quadratic coefficient. -/
theorem abs_log_quadratic_sub_le {d e t : ℝ} (hd : |d| ≤ 1) (he : 0 ≤ e)
    (he' : e ≤ 1) (ht : |t| ≤ 1 / 8) :
    |log (1 + 2 * d * t + e * t ^ 2) - 2 * d * t| ≤ 6 * t ^ 2 := by
  have ha : |2 * d * t| ≤ 2 * |t| := by
    rw [abs_mul, abs_mul, abs_of_pos zero_lt_two]
    linarith [mul_le_mul_of_nonneg_right hd (abs_nonneg t)]
  have hz : |1 + 2 * d * t + e * t ^ 2 - 1 - 2 * d * t| ≤ t ^ 2 := by
    ring_nf
    rw [abs_of_nonneg (by positivity)]
    linarith [mul_le_mul_of_nonneg_right he' (sq_nonneg t)]
  linarith only [abs_log_sub_le_of_linear_error le_rfl ha ht hz, sq_nonneg t]

/-- Uniform error for a log whose argument has linear coefficient at most
four thirds in absolute value and a quadratic remainder. -/
theorem abs_log_approx_sub_le {z d t : ℝ} (hd : |d| ≤ 1) (ht : |t| ≤ 1 / 8)
    (hz : |z - 1 - 4 / 3 * d * t| ≤ t ^ 2) : |log z - 4 / 3 * d * t| ≤ 4 * t ^ 2 := by
  have ha : |4 / 3 * d * t| ≤ 4 / 3 * |t| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 3)]
    linarith [mul_le_mul_of_nonneg_right hd (abs_nonneg t)]
  linarith only [abs_log_sub_le_of_linear_error (by norm_num) ha ht hz, sq_nonneg t]

/-- Global quadratic remainder for the four-thirds power on a nonnegative base. -/
theorem abs_rpow_four_thirds_sub_le_sq {x : ℝ} (h : -1 ≤ x) :
    |(1 + x) ^ (4 / 3 : ℝ) - 1 - 4 / 3 * x| ≤ x ^ 2 := by
  let y := (1 + x) ^ (1 / 3 : ℝ)
  have hp : 0 ≤ 1 + x := by linarith
  have hy : 0 ≤ y := Real.rpow_nonneg hp _
  have hx : x = y ^ 3 - 1 := by
    unfold y
    rw [← rpow_mul_natCast hp, show (1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num, rpow_one]
    ring
  have hf : (1 + x) ^ (4 / 3 : ℝ) = y ^ 4 := by
    unfold y
    rw [← rpow_mul_natCast hp, show (1 / 3 : ℝ) * (↑(4 : ℕ) : ℝ) = 4 / 3 by norm_num]
  rw [hf, hx]
  have h₀ : 0 ≤ y ^ 4 - 1 - 4 / 3 * (y ^ 3 - 1) := by
    rw [show y ^ 4 - 1 - 4 / 3 * (y ^ 3 - 1) = (y - 1) ^ 2 * (3 * y ^ 2 + 2 * y + 1) / 3
      by ring]
    positivity
  rw [abs_of_nonneg h₀, ← sub_nonneg]
  rw [show (y ^ 3 - 1) ^ 2 - (y ^ 4 - 1 - 4 / 3 * (y ^ 3 - 1)) =
    (y - 1) ^ 2 * (3 * y ^ 4 + 6 * y ^ 3 + 6 * y ^ 2 + 4 * y + 2) / 3 by ring]
  positivity

/-- Quadratic error for the four-thirds power under a bounded perturbation. -/
theorem abs_rpow_four_thirds_sub_le {x : ℝ} (h : |x| ≤ 1 / 8) :
    |(1 + x) ^ (4 / 3 : ℝ) - 1 - 4 / 3 * x| ≤ x ^ 2 :=
  abs_rpow_four_thirds_sub_le_sq (by linarith [(abs_le.mp h).1])

/-- The four-thirds expansion for a perturbation dominated by its base.
The remainder is bounded by the unperturbed weight times the square of the
parameter, including at points where the base vanishes. -/
theorem abs_rpow_four_thirds_perturb_le {a b t : ℝ} (hb : |b| ≤ a) (ht : |t| ≤ 1) :
    |(|a + t * b|) ^ (4 / 3 : ℝ) - a ^ (4 / 3 : ℝ) - 4 / 3 * a ^ (1 / 3 : ℝ) * b * t| ≤
      a ^ (4 / 3 : ℝ) * t ^ 2 := by
  rcases ((abs_nonneg b).trans hb).eq_or_lt with h | ha
  · subst a
    have h₀ : b = 0 := abs_nonpos_iff.mp hb
    simp [h₀, Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  let x := t * b / a
  have hx : |x| ≤ |t| := by
    unfold x
    rw [abs_div, abs_mul, abs_of_pos ha, div_le_iff₀ ha]
    exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have hm := (abs_le.mp (hx.trans ht)).1
  have hp : 0 ≤ 1 + x := by linarith
  have he : a + t * b = a * (1 + x) := by
    unfold x
    field_simp
  have hf : a ^ (4 / 3 : ℝ) * x = a ^ (1 / 3 : ℝ) * b * t := by
    rw [show (4 / 3 : ℝ) = 1 / 3 + 1 by norm_num, rpow_add_one ha.ne']
    unfold x
    field_simp
  have hg : |a + t * b| ^ (4 / 3 : ℝ) - a ^ (4 / 3 : ℝ) - 4 / 3 * a ^ (1 / 3 : ℝ) * b * t =
      a ^ (4 / 3 : ℝ) * ((1 + x) ^ (4 / 3 : ℝ) - 1 - 4 / 3 * x) := by
    rw [he, abs_of_nonneg (mul_nonneg ha.le hp), mul_rpow ha.le hp]
    linarith only [hf]
  rw [hg, abs_mul, abs_of_nonneg (rpow_nonneg ha.le _)]
  apply mul_le_mul_of_nonneg_left _ (rpow_nonneg ha.le _)
  exact (abs_rpow_four_thirds_sub_le_sq hm).trans (sq_le_sq.mpr hx)

end Real
