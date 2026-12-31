module

public import Application.ObservedEntropy
public import Application.GramChart
public import Reusable.Analysis.GaussianEntropy
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pointwise normal marginals for Gaussian mixtures on two columns

The density is a product of two Euclidean Gaussian densities. Orthogonal
rotation separates its tangent and normal coordinates exactly.
-/

@[expose] public section

open Matrix MeasureTheory Real
open scoped ComplexConjugate

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V

/-- Normalized Euclidean Gaussian density for a single column. -/
noncomputable def gaussianColumn (σ : ℝ) (z x : V) : ℝ :=
  Real.radialGaussian (Module.finrank ℝ V)
    ((2 * π) ^ (-(Module.finrank ℝ V : ℝ) / 2)) σ ‖x - z‖

/-- Product Gaussian density in the two-column coordinates. -/
noncomputable def gaussianColumns (σ : ℝ) (z y : Y) : ℝ :=
  gaussianColumn σ z.1 y.1 * gaussianColumn σ z.2 y.2

/-- A Gaussian density of positive scale is positive everywhere. -/
theorem gaussianColumn_pos {σ : ℝ} (hs : 0 < σ) (z x : V) :
    0 < gaussianColumn σ z x := by
  unfold gaussianColumn radialGaussian
  positivity

/-- The two coordinates along the unit tangent, in column order. -/
noncomputable def tangentColumn (u : V) (z : Y) : V :=
  !₂[conj (u 0) * z.1 0 + conj (u 1) * z.1 1,
    conj (u 0) * z.2 0 + conj (u 1) * z.2 1]

/-- Normal and tangent projection reconstruct the columns in the unit frame. -/
theorem offsetChart_reconstruct {u : V} (hu : ‖u‖ = 1) (z : Y) :
    offsetChart u (offset u z, tangentColumn u z) = z := by
  have h := EuclideanSpace.norm_sq_eq u
  rw [hu, one_pow, Fin.sum_univ_two] at h
  have he : u 0 * conj (u 0) + u 1 * conj (u 1) = 1 := by
    rw [RCLike.mul_conj, RCLike.mul_conj, ← RCLike.ofReal_pow, ← RCLike.ofReal_pow,
      ← RCLike.ofReal_add, ← h, RCLike.ofReal_one]
  have hh (x : K) : (u 0 * conj (u 0) + u 1 * conj (u 1)) * x = x := by rw [he, one_mul]
  ext i <;> fin_cases i <;>
    simp [offsetChart, leftColumns, directionFrame, transposeColumns, offset, tangentColumn] <;>
    refine Eq.trans ?_ (hh _)
  all_goals ring

private theorem offsetChart_sub (u x y s t : V) :
    offsetChart u (x, y) - offsetChart u (s, t) = offsetChart u (x - s, y - t) := by
  ext i <;> fin_cases i <;>
    simp [offsetChart, leftColumns, directionFrame, transposeColumns] <;> ring

/-- Pointwise split of a translated isotropic Gaussian into its normal and tangent
factors. Both factors have the original scale and the projected means. -/
theorem gaussianColumns_offsetChart {u : V} (hu : ‖u‖ = 1) (σ : ℝ) (z : Y) (s t : V) :
    gaussianColumns σ z (offsetChart u (s, t)) =
      gaussianColumn σ (offset u z) s * gaussianColumn σ (tangentColumn u z) t := by
  have he : frobSq (offsetChart u (s, t) - z) =
      ‖s - offset u z‖ ^ 2 + ‖t - tangentColumn u z‖ ^ 2 := by
    conv_lhs => arg 1; rhs; rw [← offsetChart_reconstruct hu z]
    rw [offsetChart_sub, frobSq_chart hu]
  simp only [frobSq, Prod.fst_sub, Prod.snd_sub] at he
  simp only [gaussianColumns, gaussianColumn, radialGaussian]
  rw [mul_mul_mul_comm, ← exp_add, ← add_div, ← neg_add, he,
    mul_mul_mul_comm, ← exp_add, ← add_div, ← neg_add]

local notation "EndPt" => (V × V) →ₗ[ℝ] V

/-- Factoring a two-column Gaussian in orthogonal endpoint coordinates. -/
theorem gaussianColumns_endpoints {X C : EndPt}
    (ho : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2) (σ : ℝ) (z y : Y) :
    gaussianColumns σ z y = gaussianColumn σ (X z) (X y) * gaussianColumn σ (C z) (C y) := by
  have he := ho (y - z)
  simp only [map_sub, Prod.fst_sub, Prod.snd_sub] at he
  simp only [gaussianColumns, gaussianColumn, radialGaussian]
  rw [mul_mul_mul_comm, ← exp_add, ← add_div, ← neg_add, ← he,
    mul_mul_mul_comm, ← exp_add, ← add_div, ← neg_add]

/-- Positive coverage of each projected atom suffices for pointwise domination
by an endpoint product, even with extra atoms or different weights in that product. -/
theorem gaussianColumns_le_endpoint_product {σ : ℝ} (hs : 0 < σ)
    {X C : EndPt} (ho : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    {α : Type*} [Fintype α] {w v r : α → ℝ} {z : α → Y} {b c : V → ℝ}
    (hw : ∀ a, 0 ≤ w a) (hv : ∀ a, 0 < v a) (hr : ∀ a, 0 < r a)
    (hb : ∀ a x, v a * gaussianColumn σ (X (z a)) x ≤ b x)
    (hc : ∀ a x, r a * gaussianColumn σ (C (z a)) x ≤ c x) (y : Y) :
    (∑ a, w a * gaussianColumns σ (z a) y) ≤
      (∑ a, w a / (v a * r a)) * (b (X y) * c (C y)) := by
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ => ?_
  have hvr := mul_pos (hv a) (hr a)
  have hx := (gaussianColumn_pos hs (X (z a)) (X y)).le
  have hy := (gaussianColumn_pos hs (C (z a)) (C y)).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul (hb a (X y)) (hc a (C y)) (mul_nonneg (hr a).le hy)
      ((mul_nonneg (hv a).le hx).trans (hb a (X y)))) (div_nonneg (hw a) hvr.le))
  rw [gaussianColumns_endpoints ho, mul_mul_mul_comm (v a), ← mul_assoc _ (v a * r a),
    div_mul_cancel₀ _ hvr.ne']

variable [MeasurableSpace K] [BorelSpace K]

/-- The density is measurable in its argument. -/
theorem measurable_gaussianColumn (σ : ℝ) (z : V) : Measurable (gaussianColumn σ z) := by
  unfold gaussianColumn radialGaussian
  fun_prop

/-- The Gaussian mass is exactly one, independently of the center. -/
theorem integral_gaussianColumn {σ : ℝ} (hs : 0 < σ) (z : V) :
    (∫ x, gaussianColumn σ z x) = 1 :=
  Real.integral_radialGaussian_sub z hs

variable {α ι : Type*}

/-- The normal marginal of a finite weighted Gaussian sum is the finite
weighted Gaussian sum of the projected means, at every normal coordinate.
The weights may vanish and need not sum to one. -/
theorem offsetMarginal_gaussian {σ : ℝ} (hs : 0 < σ)
    {u : V} (hu : ‖u‖ = 1) (s : Finset α) (w : α → ℝ) (z : α → Y) (x : V) :
    offsetMarginal u (fun y => ∑ a ∈ s, w a * gaussianColumns σ (z a) y) x =
      ∑ a ∈ s, w a * gaussianColumn σ (offset u (z a)) x := by
  simp only [offsetMarginal, gaussianColumns_offsetChart hu, ← mul_assoc]
  rw [integral_finsetSum]
  · simp only [integral_const_mul, integral_gaussianColumn hs, mul_one]
  · intro a _
    exact (Integrable.of_integral_ne_zero
      ((integral_gaussianColumn hs (tangentColumn u (z a))).trans_ne one_ne_zero)).const_mul _

/-- Pooled graph-label marginal for a finite mixture of isotropic Gaussian
subdensities. The weights are those of the joint label and atom. -/
theorem graphMarginal_gaussian {σ : ℝ} (hs : 0 < σ)
    {u : ι → V} {f : (Y) → ℝ} {p : (Y) → ι → ℝ}
    (i : ι) (hu : ‖u i‖ = 1) {s : Finset α} {w : α → ℝ} {z : α → Y}
    (he : ∀ y, f y * p y i = ∑ a ∈ s, w a * gaussianColumns σ (z a) y) (x : V) :
    graphMarginal u f p i x = ∑ a ∈ s, w a * gaussianColumn σ (offset (u i) (z a)) x := by
  unfold graphMarginal
  rw [funext he]
  exact offsetMarginal_gaussian hs hu s w z x

/-- Covering endpoint mixtures have unit mass and everywhere positive
density. Their weights can differ from one another and from the block weights. -/
theorem gaussianColumns_cover [Fintype α] {σ : ℝ} (hs : 0 < σ)
    {X C : EndPt} (ho : ∀ y, ‖X y‖ ^ 2 + ‖C y‖ ^ 2 = ‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    (z : α → Y) {w v r : α → ℝ}
    (hw : ∀ a, 0 < w a) (hv : ∀ a, 0 < v a) (hr : ∀ a, 0 < r a)
    (hv1 : ∑ a, v a = 1) (hr1 : ∑ a, r a = 1) :
    let b := fun x => ∑ a, v a * gaussianColumn σ (X (z a)) x
    let c := fun x => ∑ a, r a * gaussianColumn σ (C (z a)) x
    (∀ x, 0 < b x) ∧ (∀ x, 0 < c x) ∧ (∫ x, b x) = 1 ∧ (∫ x, c x) = 1 ∧
      ∃ B : ℝ, ∀ y, (∑ a, w a * gaussianColumns σ (z a) y) ≤ B * (b (X y) * c (C y)) := by
  intro b c
  have hn : Finset.univ.Nonempty (α := α) := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hv1
    exact zero_ne_one hv1
  have mass (F : EndPt) (d : α → ℝ) (hd : ∑ a, d a = 1) :
      (∫ x, ∑ a, d a * gaussianColumn σ (F (z a)) x) = 1 := by
    rw [integral_finsetSum]
    · simp only [integral_const_mul, integral_gaussianColumn hs, mul_one, hd]
    · intro a _
      exact (Integrable.of_integral_ne_zero
        ((integral_gaussianColumn hs (F (z a))).trans_ne one_ne_zero)).const_mul _
  have hx a x := mul_pos (hv a) (gaussianColumn_pos hs (X (z a)) x)
  have hy a x := mul_pos (hr a) (gaussianColumn_pos hs (C (z a)) x)
  refine ⟨fun x => Finset.sum_pos (fun a _ => hx a x) hn,
    fun x => Finset.sum_pos (fun a _ => hy a x) hn, mass X v hv1, mass C r hr1,
    _, gaussianColumns_le_endpoint_product hs ho (fun a => (hw a).le) hv hr ?_ ?_⟩
  · exact fun a x => Finset.single_le_sum (fun i _ => (hx i x).le) (Finset.mem_univ a)
  · exact fun a x => Finset.single_le_sum (fun i _ => (hy i x).le) (Finset.mem_univ a)

end PriceEntropy
