module

public import Reusable.Analysis.QuadraticSpace
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Interpolation of symmetric differences of products of quadratics

After subtracting the central value, the even part along each line is a
linear combination of the square and fourth power. Its values at steps one
and two determine it at every real step.
-/

@[expose] public section

namespace Function

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {f g : E → ℝ}

/-- The symmetric second differences on all lines obey quartic interpolation.
This condition concerns the even part around each base point. It does not
require the function itself to be even. -/
def HasQuarticSymmDiff (f : E → ℝ) : Prop :=
  ∀ (x v : E) (t : ℝ),
    12 * (f (x + t • v) + f (x - t • v) - 2 * f x) =
      4 * t^2 * (4 - t^2) * (f (x + v) + f (x - v) - 2 * f x) +
      t^2 * (t^2 - 1) * (f (x + (2 : ℝ) • v) + f (x - (2 : ℝ) • v) - 2 * f x)

/-- The interpolation identity persists under pointwise addition. -/
theorem HasQuarticSymmDiff.add (hf : HasQuarticSymmDiff f) (hg : HasQuarticSymmDiff g) :
    HasQuarticSymmDiff (fun z => f z + g z) := by
  intro x v t
  linear_combination hf x v t + hg x v t

/-- The interpolation identity persists under pointwise subtraction. -/
theorem HasQuarticSymmDiff.sub (hf : HasQuarticSymmDiff f) (hg : HasQuarticSymmDiff g) :
    HasQuarticSymmDiff (fun z => f z - g z) := by
  intro x v t
  linear_combination hf x v t - hg x v t

/-- Restricting an affine quadratic to an affine line gives a scalar quadratic.
The identity is valid at every real parameter, including zero, and the
direction may itself be zero. -/
theorem quadratic_on_line (hf : f ∈ quadraticAffine E) (x v : E) :
    ∃ a b : ℝ, ∀ t : ℝ, f (x + t • v) = f x + a * t + b * t^2 := by
  obtain ⟨D, l, c, _, h⟩ := hf
  refine ⟨l v + D x v + D v x, D v v, fun t => ?_⟩
  simp only [h, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A product of two quadratic functions has quartic symmetric differences.
No norm or dimension condition on the real vector space is necessary. -/
theorem hasQuarticSymmDiff_mul (hf : f ∈ quadraticAffine E) (hg : g ∈ quadraticAffine E) :
    HasQuarticSymmDiff (fun z => f z * g z) := by
  intro x v t
  obtain ⟨a, b, h⟩ := quadratic_on_line hf x v
  obtain ⟨c, d, k⟩ := quadratic_on_line hg x v
  have he (s : ℝ) :
      f (x + s • v) * g (x + s • v) + f (x - s • v) * g (x - s • v) - 2 * (f x * g x) =
        2 * (f x * d + g x * b + a * c) * s^2 + 2 * b * d * s^4 := by
    rw [sub_eq_add_neg x, ← neg_smul, h, k, h, k]
    ring
  have h1 := he 1
  rw [one_smul] at h1
  rw [he, h1, he]
  ring

end Function
