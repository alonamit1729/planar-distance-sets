module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Relative accuracy of slopes computed after rounding

Approximating all four endpoints introduces two additive errors. Separation
on each side bounds both errors relative to the corresponding displacement,
without a lower or upper bound on the multiplier.
-/

public section

namespace Complex

private theorem rounded_displacement {x y a b : ℂ} {r s ε : ℝ}
    (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) (hr : 1000*r ≤ ε*s)
    (hx : ‖x-a‖ ≤ 10*r) (hy : ‖y-b‖ ≤ 10*r) (hd : s ≤ ‖x-y‖) :
    a-b ≠ 0 ∧ 4 * ‖(x-y) - (a-b)‖ ≤ ε * ‖x-y‖ ∧ ‖x-y‖ ≤ 2 * ‖a-b‖ := by
  have he₁ : ‖(x-y) - (a-b)‖ ≤ 20*r := by
    rw [show x-y-(a-b) = (x-a)-(y-b) by abel]
    exact (norm_sub_le _ _).trans ((add_le_add hx hy).trans_eq (by ring))
  have he₂ : 4 * ‖(x-y) - (a-b)‖ ≤ ε * ‖x-y‖ := by
    linarith only [he₁,hr,mul_le_mul_of_nonneg_left hd he.le,norm_nonneg ((x-y)-(a-b))]
  have he₃ : ‖x-y‖ ≤ 2 * ‖a-b‖ := by
    have htri : ‖x-y‖ ≤ ‖(x-y) - (a-b)‖ + ‖a-b‖ := by
      simpa only [sub_add_cancel] using norm_add_le ((x-y) - (a-b)) (a-b)
    linarith only [htri,he₂,norm_nonneg ((x-y)-(a-b)),mul_le_of_le_one_left (norm_nonneg (x-y)) he']
  exact ⟨norm_pos_iff.mp (by linarith only [hs,hd,he₃]),he₂,he₃⟩

/-- If each endpoint is rounded within `10*r` and the two displacements
are at least `s`, the rounded slope is nonzero and dividing the exact
multiplier by it gives a point within `ε` of one. -/
theorem norm_div_rounded_slope_le {x y x' y' a b a' b' u : ℂ} {r s ε : ℝ}
    (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) (hr : 1000*r ≤ ε*s)
    (hx : ‖x-a‖ ≤ 10*r) (hy : ‖y-b‖ ≤ 10*r)
    (hx' : ‖x'-a'‖ ≤ 10*r) (hy' : ‖y'-b'‖ ≤ 10*r)
    (hd : s ≤ ‖x-y‖) (hd' : s ≤ ‖x'-y'‖) (ha : x'-y' = u*(x-y)) :
    (a'-b')/(a-b) ≠ 0 ∧ ‖u/((a'-b')/(a-b))-1‖ ≤ ε := by
  obtain ⟨h₁,hx₀,_⟩ := rounded_displacement hs he he' hr hx hy hd
  obtain ⟨h₂,hy₀,hb⟩ := rounded_displacement hs he he' hr hx' hy' hd'
  refine ⟨div_ne_zero h₂ h₁,?_⟩
  have heq : u*(a-b) - (a'-b') = ((x'-y') - (a'-b')) - u*((x-y)-(a-b)) := by
    linear_combination -ha
  rw [div_div_eq_mul_div, div_sub_one h₂, norm_div, div_le_iff₀ (norm_pos_iff.mpr h₂), heq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hu : ‖x'-y'‖ = ‖u‖ * ‖x-y‖ := by rw [ha,norm_mul]
  linarith only [mul_le_mul_of_nonneg_left hx₀ (norm_nonneg u), hy₀,
    congrArg (fun t : ℝ => ε * t) hu, mul_le_mul_of_nonneg_left hb he.le]

end Complex
