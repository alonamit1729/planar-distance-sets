module

public import Reusable.Combinatorics.DyadicIncidence
import Mathlib.Tactic.Positivity

/-!
# Truncated second moments from incidence bounds

A dyadic estimate controls the large values. A comparison family with
a positive lower cutoff controls the remaining values by its second moment.
-/

public section

namespace Finset

/-- Bound the sum of squares of `j` from upper tail bounds above `R`.
The contribution below `R` is charged to a comparison function `k` whose
values are at least `R²`. The truncation keeps all values exactly at `R`. -/
theorem sum_sq_le_of_dyadic_incidence {G : Type*} [Fintype G] {j k : G → ℝ}
    {R a c d : ℝ} {m : ℕ} (hR : 0 < R) (hk : ∀ g, R ^ 2 ≤ k g)
    (hj : ∀ g, 0 ≤ j g) (hjm : ∀ g, j g ≤ 2 ^ m * R) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : ∀ t : ℝ, R ≤ t →
      (∑ g ∈ univ.filter (fun g => t ≤ j g), j g) ≤ a / t + c / t ^ 2 + d) :
    ∑ g, j g ^ 2 ≤ 2 * (((m : ℝ) + 1) * a + 2 * c / R + 2 * d * (2 ^ m * R)) +
      (∑ g, k g ^ 2) / R ^ 2 := by
  let w (g : G) := max R (j g)
  let f (g : G) := if R ≤ j g then j g else 0
  have hp (i : ℕ) : R ≤ 2 ^ i * R :=
    le_mul_of_one_le_left hR.le (one_le_pow₀ one_le_two)
  have hw (g) : R ≤ w g := le_max_left _ _
  have hwm (g) : w g ≤ 2 ^ m * R := max_le (hp m) (hjm g)
  have hf (g) : 0 ≤ f g := by unfold f; split <;> simp [hj g]
  have he (t : ℝ) (ht' : R ≤ t) :
      ∑ g ∈ univ.filter (fun g => t ≤ w g), f g =
        ∑ g ∈ univ.filter (fun g => t ≤ j g), j g := by
    rw [sum_filter, sum_filter]
    refine sum_congr rfl fun g _ => ?_
    by_cases h : R ≤ j g
    · simp only [w, f, max_eq_right h, ite_eq_left h]
    · simp [f, h, show ¬t ≤ j g from fun h' => h (ht'.trans h')]
  have htail : ∑ g, w g * f g ≤ 2 * (((m : ℝ) + 1) * a +
      2 * c / R + 2 * d * (2 ^ m * R)) := by
    have bound := sum_mul_le_of_dyadic_incidence (a := a) (b := 0) hR hw hwm hf
      le_rfl hc hd (fun i _ => by
        rw [he _ (hp i), zero_div, add_zero]
        exact ht _ (hp i))
    simpa only [mul_zero, zero_div, add_zero] using bound
  refine le_trans ?_ (add_le_add_left htail _)
  rw [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun g _ => ?_
  by_cases h : R ≤ j g
  · simp only [w, f, max_eq_right h, ite_eq_left h, sq (j g)]
    exact le_add_of_nonneg_right (by positivity)
  · simp only [f, ite_eq_right h, mul_zero, zero_add]
    rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hR), ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg (hj g) hR.le)
      ((mul_le_mul_of_nonneg_right (le_of_not_ge h) hR.le).trans (by simpa [sq] using hk g)) 2

end Finset
