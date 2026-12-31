module

public import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Quadratic dependence on affine lines

Recover a symmetric bilinear form from an exact expansion on every affine line with
a translation-invariant quadratic coefficient. The second theorem derives this
expansion from a pencil of scalar functions constant on the fibres of `(x,y) ↦ x + t • y`.
No regularity on the scalar functions is needed.
-/

public section

namespace LinearMap

variable {𝕜 V : Type*} [Field 𝕜] [NeZero (2 : 𝕜)] [AddCommGroup V] [Module 𝕜 V]

omit [Module 𝕜 V] in
private theorem additive_of_midpoint {f : V → 𝕜}
    (h : ∀ x y, f (x + y) + f (x - y) = 2 * f x) (h0 : f 0 = 0) (x y : V) :
    f (x + y) = f x + f y := by
  have dbl (x : V) : f (x + x) = 2 * f x := by
    simpa only [sub_self, h0, add_zero] using h x x
  have hh := h (x + y) (x - y)
  rw [show x + y + (x - y) = x + x by abel,
    show x + y - (x - y) = y + y by abel, dbl, dbl] at hh
  apply mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0)
  linear_combination -hh

/-- An exact quadratic expansion on each line whose second coefficient depends only
on the direction determines a global affine quadratic function and its first variation. -/
theorem exists_bilinear_of_line_expansion (a q : V → 𝕜) (d : V → V → 𝕜)
    (h : ∀ x y t, a (x + t • y) = a x + t * d x y + t ^ 2 * q y) :
    ∃ (l : V →ₗ[𝕜] 𝕜) (B : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜), (∀ x y, B x y = B y x) ∧
      (∀ x, a x = a 0 + l x + B x x) ∧ (∀ y, q y = B y y) ∧
      ∀ x y, d x y = l y + 2 * B x y := by
  let p (x y : V) := a (x + y) - a x - a y + a 0
  have sym (x y : V) : p x y = p y x := by
    unfold p
    rw [add_comm x y]
    ring
  have diff (x y : V) (t : 𝕜) : p x (t • y) = t * (d x y - d 0 y) := by
    have hz := h 0 y t
    rw [zero_add] at hz
    unfold p
    rw [h, hz]
    ring
  have first (x y : V) : p x y = d x y - d 0 y := by
    simpa only [one_smul, one_mul] using diff x y 1
  have hom (x : V) (t : 𝕜) (y : V) : p x (t • y) = t * p x y := by rw [diff, first]
  have mid (x y : V) : a (x + y) + a (x - y) = 2 * a x + 2 * q y := by
    have hp := h x y 1
    have hm := h x y (-1)
    rw [one_smul] at hp
    rw [neg_one_smul, ← sub_eq_add_neg] at hm
    linear_combination hp + hm
  have add (z x y : V) : p z (x + y) = p z x + p z y := by
    apply additive_of_midpoint
    · intro u v
      unfold p
      rw [← add_assoc z u v, ← add_sub_assoc z u v]
      linear_combination mid (z + u) v - mid u v
    · simp [p]
  let B := LinearMap.mk₂ 𝕜 (fun x y => p x y / 2)
    (by intro x y z; rw [sym (x + y), add, sym z x, sym z y, add_div])
    (by intro t x y; rw [sym (t • x), hom, sym y x, smul_eq_mul, mul_div_assoc])
    (by intro x y z; rw [add, add_div])
    (by intro t x y; rw [hom, smul_eq_mul, mul_div_assoc])
  have pol (x y : V) : 2 * B x y = p x y :=
    mul_div_cancel₀ _ (two_ne_zero : (2 : 𝕜) ≠ 0)
  have diag (y : V) : q y = B y y := by
    have hm := mid y y
    rw [sub_self] at hm
    apply mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0)
    rw [pol]
    unfold p
    linear_combination -hm
  have value (x : V) : a x = a 0 + d 0 x + B x x := by
    simpa only [zero_add, one_smul, one_mul, one_pow, diag] using h 0 x 1
  have bs (x y : V) : B x y = B y x := by
    apply mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0)
    rw [pol, pol, sym]
  let l : V →ₗ[𝕜] 𝕜 :=
    { toFun := d 0
      map_add' := by
        intro x y
        have hv := value (x + y)
        rw [map_add B, LinearMap.add_apply, map_add, map_add, bs y x] at hv
        have hp := pol x y
        unfold p at hp
        linear_combination -hv + value x + value y - hp
      map_smul' := by
        intro t x
        have ht := h 0 x t
        rw [zero_add, diag] at ht
        have hv := value (t • x)
        rw [map_smul B, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at hv
        change d 0 (t • x) = t * d 0 x
        linear_combination ht - hv }
  refine ⟨l, B, bs, value, diag, ?_⟩
  intro x y
  change d x y = d 0 y + 2 * B x y
  rw [pol, first]
  ring

/-- Classify quadratic pencils constant on every fibre of `(x,y) ↦ x + t • y`.
The two diagonal functions have a common quadratic part, and the mixed coefficient
is its polarization plus linear terms determined by the diagonals. The proof is
algebraic over every field of characteristic different from two. -/
theorem exists_bilinear_of_quadratic_pencil (a c : V → 𝕜) (b : V → V → 𝕜)
    (h : ∀ x y t, a x + t * b x y + t ^ 2 * c y =
      a (x + t • y) + t * b (x + t • y) 0 + t ^ 2 * c 0) :
    ∃ (l m : V →ₗ[𝕜] 𝕜) (B : V →ₗ[𝕜] V →ₗ[𝕜] 𝕜), (∀ x y, B x y = B y x) ∧
      (∀ x, a x = a 0 + l x + B x x) ∧ (∀ y, c y = c 0 + m y + B y y) ∧
      ∀ x y, b x y = b 0 0 + m x + l y + 2 * B x y := by
  have pair (x y : V) (t : 𝕜) (ht : t ≠ 0) :
      2 * b (x + t • y) 0 = b x y + b x (-y) + t * (c y - c (-y)) := by
    have hn := h x (-y) (-t)
    rw [neg_smul, smul_neg, neg_neg] at hn
    apply mul_left_cancel₀ ht
    linear_combination hn - h x y t
  have slope (x y : V) (t : 𝕜) :
      b (x + t • y) 0 - b (x - t • y) 0 = t * (c y - c (-y)) := by
    by_cases ht : t = 0
    · simp [ht]
    have hn := pair x y (-t) (neg_ne_zero.mpr ht)
    rw [neg_smul, ← sub_eq_add_neg] at hn
    apply mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0)
    linear_combination pair x y t ht - hn
  have jump (x y : V) : b (x + y) 0 - b (x - y) 0 = c y - c (-y) := by
    simpa only [one_smul, one_mul] using slope x y 1
  have add (x y : V) : b (x + y) 0 - b 0 0 = (b x 0 - b 0 0) + (b y 0 - b 0 0) := by
    let z := (2 : 𝕜)⁻¹ • y
    have hz : z + z = y := by
      rw [← two_smul 𝕜]
      exact smul_inv_smul₀ two_ne_zero y
    have hj := jump (x + z) z
    rw [add_assoc, hz, add_sub_cancel_right] at hj
    have hj' := jump z z
    rw [hz, sub_self] at hj'
    linear_combination hj - hj'
  have odd (x : V) : b (-x) 0 = 2 * b 0 0 - b x 0 := by
    have ha := add x (-x)
    rw [add_neg_cancel] at ha
    linear_combination -ha
  have diff (y : V) : c y - c (-y) = 2 * (b y 0 - b 0 0) := by
    have hj := jump 0 y
    rw [zero_add, zero_sub, odd] at hj
    linear_combination -hj
  let m : V →ₗ[𝕜] 𝕜 :=
    { toFun := fun x => b x 0 - b 0 0
      map_add' := add
      map_smul' := by
        intro t y
        change b (t • y) 0 - b 0 0 = t * (b y 0 - b 0 0)
        have hs := slope 0 y t
        rw [zero_add, zero_sub, odd, diff] at hs
        apply mul_left_cancel₀ (two_ne_zero : (2 : 𝕜) ≠ 0)
        linear_combination hs }
  have mix (x : V) : b x 0 = b 0 0 + m x := by
    change b x 0 = b 0 0 + (b x 0 - b 0 0)
    ring
  let q (y : V) := c y - c 0 - m y
  let d (x y : V) := b x y - b x 0
  have line (x y : V) (t : 𝕜) : a (x + t • y) = a x + t * d x y + t ^ 2 * q y := by
    have ht := h x y t
    rw [mix (x + t • y), map_add, map_smul, smul_eq_mul] at ht
    unfold d q
    rw [mix x]
    linear_combination -ht
  obtain ⟨l, B, bs, ha, hq, hd⟩ := exists_bilinear_of_line_expansion a q d line
  refine ⟨l, m, B, bs, ha, ?_, ?_⟩
  · intro y
    have hy := hq y
    unfold q at hy
    linear_combination hy
  · intro x y
    have hxy := hd x y
    unfold d at hxy
    linear_combination hxy + mix x

end LinearMap
