module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# First variation from approximate integral tests

Each of two signed test functions may have its own small approximation error.
A uniform quadratic remainder gives a quantitative bound on the integrated
linear term and hence stationarity when the allowed gain vanishes.
-/

public section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {f : X → ℝ} {a C : ℝ}

/-- A single test with gain at most `κ` and a pointwise lower approximation of
error `δ` bounds the signed first variation. Only the lower estimate is needed. -/
theorem integral_le_of_test_minorant {g : X → ℝ} {t κ δ : ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hgain : (∫ x, g x ∂μ) ≤ a + κ)
    (h : ∀ᵐ x ∂μ, a + t * f x - δ ≤ g x) :
    t * (∫ x, f x ∂μ) ≤ κ + δ := by
  have hi : Integrable (fun x => a + t * f x) μ := (integrable_const _).add (hf.const_mul t)
  have hm := integral_mono_ae (hi.sub (integrable_const δ)) hg h
  simp only [Pi.sub_apply, integral_sub hi (integrable_const δ),
    integral_add (integrable_const a) (hf.const_mul t), integral_const_mul] at hm
  simp [integral_const] at hm
  linarith

/-- Two tests at a single radius `r` control the magnitude of the integrated
linear term. The gain allowance `κ` may be positive for near maximizers.
Arbitrarily accurate test approximations suffice, with no attainment assumption. -/
theorem abs_integral_le_of_quadratic_tests {r κ : ℝ} (hf : Integrable f μ) (hr : 0 < r)
    (h : ∀ t : ℝ, |t| = r → ∀ ε : ℝ, 0 < ε → ∃ g : X → ℝ, Integrable g μ ∧
      (∫ x, g x ∂μ) ≤ a + κ ∧ ∀ x, |g x - a - 2 * t * f x| ≤ C * t ^ 2 + ε) :
    |∫ x, f x ∂μ| ≤ (κ + C * r ^ 2) / (2 * r) := by
  have hs (t : ℝ) (ht : |t| = r) : 2 * t * (∫ x, f x ∂μ) ≤ κ + C * t ^ 2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨g, hg, hgain, herr⟩ := h t ht ε hε
    rw [add_assoc]
    apply integral_le_of_test_minorant hf hg hgain
    exact ae_of_all _ fun x => by linarith only [(abs_le.mp (herr x)).1]
  have hp := hs r (abs_of_pos hr)
  have hn := hs (-r) (by rw [abs_neg, abs_of_pos hr])
  rw [le_div_iff₀ (by positivity : 0 < 2 * r), ← abs_of_pos (by positivity : 0 < 2 * r),
    ← abs_mul, abs_le]
  constructor <;> linarith only [hp, hn]

/-- Paired tests on any collection of positive radii accumulating at zero
suffice for stationarity. In particular the test family may be countable. -/
theorem integral_eq_zero_of_small_quadratic_tests (hf : Integrable f μ) (hC : 0 < C)
    (h : ∀ δ : ℝ, 0 < δ → ∃ r : ℝ, 0 < r ∧ r ≤ δ ∧
      ∀ t : ℝ, |t| = r → ∀ ε : ℝ, 0 < ε → ∃ g : X → ℝ, Integrable g μ ∧
        (∫ x, g x ∂μ) ≤ a ∧ ∀ x, |g x - a - 2 * t * f x| ≤ C * t ^ 2 + ε) :
    (∫ x, f x ∂μ) = 0 := by
  by_contra hne
  have hp := abs_pos.mpr hne
  obtain ⟨r, hr, hr', htest⟩ := h _ (div_pos hp hC)
  have hsmall := (le_div_iff₀ hC).mp hr'
  have hm := abs_integral_le_of_quadratic_tests (a := a) (C := C) (κ := 0) hf hr
    (by simpa only [add_zero] using htest)
  rw [le_div_iff₀ (by positivity : 0 < 2 * r)] at hm
  linarith only [hm, mul_le_mul_of_nonneg_left hsmall hr.le, mul_pos hr hp]

/-- If tests of both signs allow no positive gain and have a common quadratic
error bound, the integrated first variation vanishes. -/
theorem integral_eq_zero_of_quadratic_tests (hf : Integrable f μ) (hC : 0 < C)
    (h : ∀ t : ℝ, |t| ≤ 1 / 8 → ∀ ε : ℝ, 0 < ε → ∃ g : X → ℝ, Integrable g μ ∧
      (∫ x, g x ∂μ) ≤ a ∧ ∀ x, |g x - a - 2 * t * f x| ≤ C * t ^ 2 + ε) :
    (∫ x, f x ∂μ) = 0 := by
  apply integral_eq_zero_of_small_quadratic_tests (a := a) hf hC
  intro δ hδ
  refine ⟨min δ (1 / 8), lt_min hδ (by norm_num), min_le_left _ _, ?_⟩
  exact fun t ht => h t (ht.le.trans (min_le_right _ _))

end MeasureTheory
