module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Chord kernels and a uniform estimate away from the diagonal

For a distance `r`, use the profile
`(√(1+t)/(1+t*r²/4))^β`. Its concentration estimate is dimension-free,
uniform for all positive integer exponents and all distances at least
a fixed positive number. The profile does not require a choice of measure.
-/

@[expose] public section

namespace Real

/-- A radial kernel profile in the chord distance, with scale parameter
`t` and natural exponent `β`. -/
noncomputable def chordApprox (β : ℕ) (t r : ℝ) :=
  (Real.sqrt (1 + t) / (1 + t * (r ^ 2 / 4))) ^ β

/-- Nonnegativity at every distance and nonnegative scale. -/
theorem chordApprox_nonneg (β : ℕ) {t : ℝ} (ht : 0 ≤ t) (r : ℝ) :
    0 ≤ chordApprox β t r := by
  unfold chordApprox
  positivity

/-- Continuity of the profile in the distance parameter. -/
theorem continuous_chordApprox (β : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Continuous (chordApprox β t) := by
  have hd : Continuous (fun r : ℝ => 1 + t * (r ^ 2 / 4)) :=
    continuous_const.add (continuous_const.mul ((continuous_pow 2).div_const _))
  exact (continuous_const.div hd (fun r => by positivity)).pow β

/-- Joint continuity of the radial kernel on any metric space. -/
theorem continuous_chordApprox_dist {X : Type*} [MetricSpace X] (β : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    Continuous fun z : X × X => chordApprox β t (dist z.1 z.2) :=
  (continuous_chordApprox β ht).comp continuous_dist

/-- Explicit uniform decay for distances above `δ`. The same cutoff
works simultaneously for every exponent at least one. -/
theorem chordApprox_le_of_scale {β : ℕ} (hβ : 1 ≤ β)
    {δ ε t r : ℝ} (hδ : 0 < δ) (hε : 0 < ε)
    (ht : max 1 (32 / (δ ^ 4 * (min ε 1) ^ 2)) ≤ t) (hr : δ ≤ r) :
    chordApprox β t r ≤ ε := by
  let a := min ε 1
  have ha : 0 < a := lt_min hε one_pos
  have h1 : 1 ≤ t := (max_le_iff.mp ht).1
  have ht₀ : 0 ≤ t := zero_le_one.trans h1
  have hs : 32 ≤ t * (δ ^ 4 * a ^ 2) :=
    (div_le_iff₀ (by positivity : 0 < δ ^ 4 * a ^ 2)).mp (max_le_iff.mp ht).2
  have hu : 1 + t ≤ (a * (t * (r ^ 2 / 4))) ^ 2 := by
    calc
      1 + t ≤ 2 * t := by linarith only [h1]
      _ ≤ t * (δ ^ 4 * a ^ 2) * t / 16 := by
        linarith only [mul_le_mul_of_nonneg_right hs ht₀]
      _ ≤ t * (r ^ 4 * a ^ 2) * t / 16 := by
        have h4 := pow_le_pow_left₀ hδ.le hr 4
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h4 (sq_nonneg a)) ht₀)
          ht₀) (by positivity)
      _ = _ := by ring
  have hratio : √(1 + t) / (1 + t * (r ^ 2 / 4)) ≤ a := by
    apply (div_le_iff₀ (by positivity)).mpr
    exact (sqrt_le_left (by positivity)).mpr hu |>.trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) ha.le)
  exact (pow_le_of_le_one (by positivity) (hratio.trans (min_le_right _ _))
    (Nat.ne_of_gt hβ)).trans (hratio.trans (min_le_left _ _))

/-- For every positive distance tolerance and error tolerance, a single
nonnegative scale controls the kernel outside that neighbourhood. -/
theorem chordApprox_small {β : ℕ} (hβ : 1 ≤ β) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ t : ℝ, 0 ≤ t ∧ ∀ r : ℝ, δ ≤ r → chordApprox β t r ≤ ε :=
  ⟨_, zero_le_one.trans (le_max_left _ _), fun _ hr =>
    chordApprox_le_of_scale hβ hδ hε le_rfl hr⟩

end Real
