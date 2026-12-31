module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Rotation points and match lines

In the Elekes–Sharir coordinates the center is doubled to avoid halves in
the equation of the match line. Translations are excluded from this chart.
-/

@[expose] public section

namespace PriceEntropy

/-- A direct motion `z ↦ u * z + t` with unit multiplier other than 1 is
encoded by twice its fixed point and the cotangent of its half-angle. -/
noncomputable def motionPoint (u t : ℂ) : ℂ × ℝ :=
  (2 * t / (1 - u), ((1 + u) / (1 - u)).im)

private theorem cayley_re {u : ℂ} (hu : ‖u‖ = 1) : ((1 + u) / (1 - u)).re = 0 := by
  have h := Complex.normSq_eq_norm_sq u
  rw [hu, one_pow, Complex.normSq_apply] at h
  rw [Complex.div_re, ← add_div, Complex.add_re, Complex.sub_re, Complex.add_im,
    Complex.sub_im, Complex.one_re, Complex.one_im]
  have hz : (1 + u.re) * (1 - u.re) + (0 + u.im) * (0 - u.im) = 0 := by
    linear_combination -h
  rw [hz, zero_div]

/-- Two nontranslation direct motions with the same chart point coincide. -/
theorem motionPoint_inj {u t v w : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (hu1 : u ≠ 1) (hv1 : v ≠ 1) (h : motionPoint u t = motionPoint v w) :
    (u, t) = (v, w) := by
  have h1 := sub_ne_zero.mpr hu1.symm
  have h2 := sub_ne_zero.mpr hv1.symm
  have he : (1 + u) / (1 - u) = (1 + v) / (1 - v) :=
    Complex.ext ((cayley_re hu).trans (cayley_re hv).symm) (congrArg Prod.snd h)
  rw [div_eq_div_iff h1 h2] at he
  have huv : u = v := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination he
  subst v
  have ht : 2 * t / (1 - u) = 2 * w / (1 - u) := congrArg Prod.fst h
  exact Prod.ext rfl (mul_left_cancel₀ two_ne_zero ((div_left_inj₀ h1).mp ht))

/-- Incidence with the line of `(x,y)` is equivalent to the motion sending
`x` to `y`. This also covers fixed points `x = y`. -/
theorem motionPoint_incidence {u t x y : ℂ} (hu : ‖u‖ = 1) (hu1 : u ≠ 1) :
    (motionPoint u t).1 = (x + y) + ((motionPoint u t).2 : ℂ) * (Complex.I * (y - x)) ↔
      u * x + t = y := by
  have h1 := sub_ne_zero.mpr hu1.symm
  have he := Complex.re_add_im ((1 + u) / (1 - u))
  rw [cayley_re hu, Complex.ofReal_zero, zero_add] at he
  simp only [motionPoint, ← mul_assoc, he]
  rw [div_mul_eq_mul_div, ← mul_div_cancel_right₀ (x + y) h1, ← add_div, div_left_inj₀ h1]
  constructor
  · intro h
    apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
    linear_combination h
  · intro h
    linear_combination 2 * h

end PriceEntropy
