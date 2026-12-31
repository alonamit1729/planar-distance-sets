module

public import Reusable.LinearAlgebra.QuadraticPencil
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Hermitian pencils constant on linear fibres

The two real axes of the complex parameter suffice. The real diagonal expansions
obtained from them have the same quadratic component. Their agreement recovers the
imaginary part of the mixed coefficient without a differentiability assumption.
-/

public section

open Complex
open scoped ComplexConjugate

namespace LinearMap

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module ℝ V] [IsScalarTower ℝ ℂ V]

private theorem pencil_real_parts (a c : V → ℝ) (b : V → V → ℂ)
    (h : ∀ x y (t : ℂ), a x + 2 * (conj t * b x y).re + normSq t * c y =
      a (x + t • y) + 2 * (conj t * b (x + t • y) 0).re + normSq t * c 0) :
    ∃ (l m : V →ₗ[ℝ] ℝ) (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ), (∀ x y, B x y = B y x) ∧
      (∀ x, B (I • x) (I • x) = B x x) ∧
      (∀ x, a x = a 0 + l x + B x x) ∧ (∀ y, c y = c 0 + m y + B y y) ∧
      (∀ x y, 2 * (b x y).re = 2 * (b 0 0).re + m x + l y + 2 * B x y) ∧
      ∀ x y, 2 * (b x y).im = 2 * (b 0 0).im - m (I • x) + l (I • y) + 2 * B x (I • y) := by
  have realSmul (t : ℝ) (y : V) : (t : ℂ) • y = t • y := IsScalarTower.algebraMap_smul ℂ t y
  have hr (x y : V) (t : ℝ) :
      a x + t * (2 * (b x y).re) + t ^ 2 * c y =
      a (x + t • y) + t * (2 * (b (x + t • y) 0).re) + t ^ 2 * c 0 := by
    have hp := h x y t
    simp only [conj_ofReal, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, normSq_ofReal, realSmul] at hp
    linear_combination hp
  have hi (x y : V) (t : ℝ) :
      a x + t * (2 * (b x (-(I • y))).im) + t ^ 2 * c (-(I • y)) =
      a (x + t • y) + t * (2 * (b (x + t • y) (-(I • (0 : V)))).im) +
        t ^ 2 * c (-(I • (0 : V))) := by
    have hp := h x (-(I • y)) (t * I)
    have hs : (↑t * I : ℂ) • -(I • y) = t • y := by
      rw [mul_smul, smul_neg, smul_smul, I_mul_I, neg_one_smul, neg_neg, realSmul]
    simp only [hs, map_mul, conj_ofReal, conj_I, mul_assoc, neg_mul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      neg_re, I_re, I_im, one_mul, zero_sub, neg_neg, normSq_I, mul_one, normSq_ofReal] at hp
    simp only [smul_zero, neg_zero]
    linear_combination hp
  obtain ⟨l,m,B,bs,ha,hc,hbr⟩ :=
    exists_bilinear_of_quadratic_pencil a c (fun x y => 2 * (b x y).re) hr
  obtain ⟨u,v,D,ds,ha',hc',hbi⟩ :=
    exists_bilinear_of_quadratic_pencil a (fun y => c (-(I • y)))
      (fun x y => 2 * (b x (-(I • y))).im) hi
  have diag (x : V) : D x x = B x x := by
    have p := ha (-x)
    have q := ha' (-x)
    simp only [map_neg, LinearMap.neg_apply, neg_neg] at p q
    linarith only [p, q, ha x, ha' x]
  have eqD (x y : V) : D x y = B x y := by
    have hh := diag (x + y)
    simp only [map_add, LinearMap.add_apply, ds y x, bs y x, diag] at hh
    linarith only [hh]
  have eql (x : V) : u x = l x := by
    have hh := ha' x
    rw [diag] at hh
    linarith only [hh, ha x]
  have hh (x : V) : -m (I • x) + B (I • x) (I • x) = v x + B x x := by
    have p := hc (-(I • x))
    have q := hc' x
    simp only [map_neg, LinearMap.neg_apply, neg_neg, smul_zero, neg_zero, diag] at p q
    linarith only [p, q]
  have inv (x : V) : B (I • x) (I • x) = B x x := by
    have hn := hh (-x)
    simp only [smul_neg, map_neg, LinearMap.neg_apply, neg_neg] at hn
    linarith only [hn, hh x]
  refine ⟨l, m, B, bs, inv, ha, hc, hbr, ?_⟩
  intro x y
  have hv : v x = -m (I • x) := by linarith only [hh x, inv x]
  have hb := hbi x (I • y)
  simp only [smul_smul, I_mul_I, neg_one_smul, neg_neg, smul_zero, neg_zero,
    eqD, eql, hv] at hb
  linear_combination hb

/-- A Hermitian pencil constant on the fibres of each linear projection
`(x, y) ↦ x + t • y` has a common Hermitian quadratic part on the two diagonals.
The off-diagonal is determined up to its value at the origin. The sesquilinear
map is linear in its first argument. No continuity hypothesis is needed. -/
theorem exists_sesquilinear_of_hermitian_pencil (a c : V → ℝ) (b : V → V → ℂ)
    (h : ∀ x y (t : ℂ), a x + 2 * (conj t * b x y).re + normSq t * c y =
      a (x + t • y) + 2 * (conj t * b (x + t • y) 0).re + normSq t * c 0) :
    ∃ (L M : V →ₗ[ℂ] ℂ) (H : V →ₗ[ℂ] V →ₛₗ[starRingEnd ℂ] ℂ),
      (∀ x y, H y x = conj (H x y)) ∧
      (∀ x, a x = a 0 + (L x).re + (H x x).re) ∧
      (∀ y, c y = c 0 + (M y).re + (H y y).re) ∧
      ∀ x y, 2 * b x y = 2 * b 0 0 + M x + conj (L y) + 2 * H x y := by
  obtain ⟨l, m, B, bs, inv, ha, hc, hbr, hbi⟩ := pencil_real_parts a c b h
  have ji (x y) : B (I • x) (I • y) = B x y := by
    have e := inv (x + y)
    simp only [smul_add, map_add, LinearMap.add_apply, bs y x, bs (I • y) (I • x), inv] at e
    linarith only [e]
  have skew (x y) : B (I • x) y = -B x (I • y) := by
    have e := ji x (I • y)
    rw [smul_smul, I_mul_I, neg_one_smul, map_neg] at e
    linarith only [e]
  let extC := Module.Dual.extendRCLike (𝕜 := ℂ) (F := V)
  have reC (g : V →ₗ[ℝ] ℝ) (x) : (extC g x).re = g x :=
    Module.Dual.re_extendRCLike_apply (𝕜 := ℂ) g x
  have imC (g : V →ₗ[ℝ] ℝ) (x) : (extC g x).im = -g (I • x) :=
    Module.Dual.im_extendRCLike_apply (𝕜 := ℂ) g x
  let f (x y : V) := extC (B y) x
  have fr (x y) : (f x y).re = B x y := (reC (B y) x).trans (bs y x)
  have fi (x y) : (f x y).im = B x (I • y) := by
    unfold f
    rw [imC, bs y (I • x), skew, neg_neg]
  have herm (x y) : f y x = conj (f x y) := by
    apply Complex.ext
    · rw [conj_re, fr, fr, bs]
    · rw [conj_im, fi, fi, bs y (I • x), skew]
  have add (x y z) : f (x + y) z = f x z + f y z := map_add (extC (B z)) x y
  have sm (t : ℂ) (x y) : f (t • x) y = t • f x y := map_smul (extC (B y)) t x
  let H := LinearMap.mk₂'ₛₗ (RingHom.id ℂ) (starRingEnd ℂ) f add sm
    (by intro x y z; rw [herm (y + z) x, add, map_add, ← herm y x, ← herm z x])
    (by intro t x y; rw [herm (t • y) x, sm, smul_eq_mul, map_mul, ← herm y x, smul_eq_mul])
  refine ⟨extC l, extC m, H, herm, ?_, ?_, ?_⟩
  · intro x
    change a x = a 0 + (extC l x).re + (f x x).re
    rw [reC, fr, ha]
  · intro y
    change c y = c 0 + (extC m y).re + (f y y).re
    rw [reC, fr, hc]
  · intro x y
    change 2 * b x y = 2 * b 0 0 + extC m x + conj (extC l y) + 2 * f x y
    rw [two_mul, two_mul, two_mul]
    apply Complex.ext <;> simp only [add_re, add_im, conj_re, conj_im, fr, fi, reC, imC]
    · linarith only [hbr x y]
    · linarith only [hbi x y]

end LinearMap
