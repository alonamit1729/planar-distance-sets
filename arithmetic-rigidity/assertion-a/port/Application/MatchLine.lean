module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Lines of matches

Use the Elekes–Sharir parametrization with both horizontal coordinates
doubled. This nonsingular change of coordinates preserves coplanarity.
-/

@[expose] public section

open Complex

namespace PriceEntropy

/-- Horizontal intercept and slope of the line of motions taking `x` to `y`.
At height `s`, its first two coordinates give twice the center of rotation. -/
noncomputable def matchLine (x y : ℂ) : ℂ × ℂ := (x + y, I * (y - x))

/-- The match is recovered uniquely from its line parameters. -/
theorem matchLine_inj {x y z w : ℂ} (h : matchLine x y = matchLine z w) :
    (x, y) = (z, w) := by
  have he : x + y = z + w := congrArg Prod.fst h
  have hd : I * (y - x) = I * (w - z) := congrArg Prod.snd h
  have hs := mul_left_cancel₀ I_ne_zero hd
  apply Prod.ext
  · change x = z
    linear_combination (he - hs) / 2
  · change y = w
    linear_combination (he + hs) / 2

/-- A real affine plane contains at most one line from a fixed source.
Indeed the horizontal differences at heights zero and one would otherwise
span the entire horizontal plane, forcing the plane equation to be trivial. -/
theorem matchLine_plane {L : (ℂ × ℝ) →ₗ[ℝ] ℝ} (hL : L ≠ 0) {c : ℝ} {x y z : ℂ}
    (h : ∀ s : ℝ, L ((matchLine x y).1 + (s : ℂ) * (matchLine x y).2, s) = c)
    (h' : ∀ s : ℝ, L ((matchLine x z).1 + (s : ℂ) * (matchLine x z).2, s) = c) :
    y = z := by
  by_contra hyz
  have hdiff (s : ℝ) : L (y - z + (s : ℂ) * (I * (y - z)), 0) = 0 := by
    have hp : (y - z + (s : ℂ) * (I * (y - z)), (0 : ℝ)) =
        ((matchLine x y).1 + (s : ℂ) * (matchLine x y).2, s) -
        ((matchLine x z).1 + (s : ℂ) * (matchLine x z).2, s) := by
      apply Prod.ext
      · simp only [matchLine, Prod.fst_sub]
        ring
      · simp
    rw [hp, map_sub, h, h', sub_self]
  have h₀ : L (y - z, 0) = 0 := by simpa using hdiff 0
  have h₁ : L (I * (y - z), 0) = 0 := by
    have hp : (I * (y - z), (0 : ℝ)) =
        (y - z + ((1 : ℝ) : ℂ) * (I * (y - z)), (0 : ℝ)) - (y - z, (0 : ℝ)) := by
      apply Prod.ext <;> simp
    rw [hp, map_sub, hdiff, h₀, sub_self]
  have horizontal (w : ℂ) : L (w, 0) = 0 := by
    let t := w / (y - z)
    have hp : (w, (0 : ℝ)) = t.re • (y - z, (0 : ℝ)) + t.im • (I * (y - z), (0 : ℝ)) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, real_smul]
        rw [← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ w (sub_ne_zero.mpr hyz)]
      · simp
    rw [hp, map_add, map_smul, map_smul, h₀, h₁, smul_zero, smul_zero, add_zero]
  have constant (w : ℂ) (s : ℝ) : L (w, s) = c := by
    let v := (matchLine x y).1 + (s : ℂ) * (matchLine x y).2
    have hp : (w, s) = (w - v, (0 : ℝ)) + (v, s) := by apply Prod.ext <;> simp
    rw [hp, map_add, horizontal, zero_add]
    exact h s
  apply hL
  apply LinearMap.ext
  rintro ⟨w, s⟩
  change L (w, s) = 0
  rw [constant, ← constant 0 0]
  exact map_zero L

end PriceEntropy
