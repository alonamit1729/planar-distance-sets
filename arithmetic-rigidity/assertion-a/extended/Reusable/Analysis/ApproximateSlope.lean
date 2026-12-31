module

public import Reusable.Analysis.RoundedSlope
import Mathlib.Tactic.Linarith

/-! # Relative slope estimates for approximately related displacements -/

public section
namespace Complex

/-- If the displacement relation holds up to an additive error `r`,
the slope after rounding all four endpoints to within `2*r` still
determines the multiplier to relative accuracy `ε`. Separation of both
actual displacements suffices, regardless of the size of the multiplier. -/
theorem norm_div_rounded_slope_le_of_approx {x y x' y' a b a' b' u : ℂ} {r s ε : ℝ}
    (hs : 0 < s) (he : 0 < ε) (he' : ε ≤ 1) (hr : 2000*r ≤ ε*s)
    (hx : ‖x-a‖ ≤ 2*r) (hy : ‖y-b‖ ≤ 2*r)
    (hx' : ‖x'-a'‖ ≤ 2*r) (hy' : ‖y'-b'‖ ≤ 2*r)
    (hd : s ≤ ‖x-y‖) (hd' : s ≤ ‖x'-y'‖) (ha : ‖(x'-y') - u*(x-y)‖ ≤ r) :
    (a'-b')/(a-b) ≠ 0 ∧ ‖u/((a'-b')/(a-b))-1‖ ≤ ε := by
  let z := y' + u*(x-y)
  have hz : ‖x'-z‖ ≤ r := by
    rw [show x'-z = x'-y' - u*(x-y) by unfold z; abel]
    exact ha
  have hr₀ := (norm_nonneg _).trans hz
  have hz' : ‖z-a'‖ ≤ 10*r := by
    refine (norm_sub_le_norm_sub_add_norm_sub z x' a').trans ?_
    rw [norm_sub_rev z x']
    linarith only [hz,hx',hr₀]
  have hsep : s/2 ≤ ‖z-y'‖ := by
    have h := hd'.trans (norm_sub_le_norm_sub_add_norm_sub x' z y')
    linarith only [h,hz,hr,mul_le_of_le_one_left hs.le he',hs]
  have hround : 2*r ≤ 10*r := by linarith only [hr₀]
  exact norm_div_rounded_slope_le (half_pos hs) he he' (by linarith only [hr])
    (hx.trans hround) (hy.trans hround) hz' (hy'.trans hround)
    ((half_le_self hs.le).trans hd) hsep (add_sub_cancel_left _ _)

end Complex
