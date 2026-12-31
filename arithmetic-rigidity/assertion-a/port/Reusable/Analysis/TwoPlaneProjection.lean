module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Estimates for projections onto real invariant summands

An arbitrary real change of basis can make two line or plane summands
nearly parallel. We use one operator which acts by scalars in the two
coordinates. A real polynomial of degree four gives an estimate for the
projection without any estimate for the original basis. Repeated roots
within a summand are allowed.
-/

public section
open RCLike
open scoped ComplexConjugate
namespace ContinuousLinearMap

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike K]

private theorem quadratic_row (M : E →L[ℝ] E) (f : E →ₗ[ℝ] K)
    (z w : K) (h : ∀ x, f (M x) = z * f x) (x : E) :
    f (M (M x) - (2 * re w) • M x + ‖w‖^2 • x) =
      ((z-w)*(z-conj w)) * f x := by
  rw [map_add, map_sub, map_smul, map_smul, h, h, real_smul_eq_coe_mul,
    real_smul_eq_coe_mul, ofReal_mul, ofReal_ofNat, ofReal_pow, ← mul_conj,
    ← add_conj]
  ring

private theorem quadratic_bound (M : E →L[ℝ] E) (w : K)
    {A : ℝ} (hM : ‖M‖ ≤ A) (hw : ‖w‖ ≤ A) (x : E) :
    ‖M (M x) - (2 * re w) • M x + ‖w‖^2 • x‖ ≤ 4*A^2*‖x‖ := by
  have hA := (norm_nonneg M).trans hM
  have hx (y : E) : ‖M y‖ ≤ A*‖y‖ :=
    (M.le_opNorm y).trans (mul_le_mul_of_nonneg_right hM (norm_nonneg _))
  have hr : ‖2*re w‖ ≤ 2*A := by
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left ((norm_re_le_norm w).trans hw) (by norm_num)
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sq_nonneg ‖w‖)]
  calc
    _ ≤ A*(A*‖x‖) + 2*A*(A*‖x‖) + A^2*‖x‖ := by
      gcongr
      · exact (hx (M x)).trans (mul_le_mul_of_nonneg_left (hx x) hA)
      · exact hx x
    _ = _ := by ring

/-- For two real lines or two complex planes in real coordinates,
the projection onto the first component times the product of the two
squared cross gaps is a quartic in any separating operator. The identity
also holds when that product is zero. -/
theorem two_summand_projection (M : E →L[ℝ] E) (e : E ≃ₗ[ℝ] K × K)
    (z w : K) (h : ∀ x, e (M x) = (z * (e x).1, w * (e x).2)) (x : E) :
    let D := fun y => M (M y) - (2 * re w) • M y + ‖w‖^2 • y
    let a := (z-w)*(z-conj w)
    ‖a‖^2 • e.symm ((e x).1, 0) = (2 * re a) • D x - D (D x) := by
  intro D a
  let f := (LinearMap.fst ℝ K K).comp e.toLinearMap
  let g := (LinearMap.snd ℝ K K).comp e.toLinearMap
  have hf (y : E) : f (D y) = a * f y :=
    quadratic_row M f z w (fun s => congrArg Prod.fst (h s)) y
  have hg (y : E) : g (D y) = 0 := by
    rw [show g (D y) = _ from quadratic_row M g w w
      (fun s => congrArg Prod.snd (h s)) y, sub_self, zero_mul, zero_mul]
  apply e.injective
  apply Prod.ext
  · change f _ = f _
    have he : f (e.symm ((e x).1, 0)) = f x :=
      by change (e (e.symm ((e x).1, 0))).1 = (e x).1; rw [e.apply_symm_apply]
    rw [map_smul, he, map_sub, map_smul, hf, hf, hf, real_smul_eq_coe_mul,
      real_smul_eq_coe_mul, ofReal_pow, ← mul_conj, ofReal_mul, ofReal_ofNat,
      ← add_conj]
    ring
  · change g _ = g _
    have he : g (e.symm ((e x).1, 0)) = 0 := congrArg Prod.snd (e.apply_symm_apply ((e x).1, 0))
    rw [map_smul, he, map_sub, map_smul, hg, hg, smul_zero, smul_zero, sub_zero]

/-- A quantitative bound on the first projection, requiring only gaps
between different summands. The bound is independent of the condition
number of the coordinates witnessing diagonalization. -/
theorem norm_two_summand_projection_le (M : E →L[ℝ] E) (e : E ≃ₗ[ℝ] K × K)
    {z w : K} (h : ∀ x, e (M x) = (z * (e x).1, w * (e x).2))
    {A : ℝ} (hM : ‖M‖ ≤ A) (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ A)
    (h₁ : 1 ≤ A * ‖z-w‖) (h₂ : 1 ≤ A * ‖z-conj w‖) (x : E) :
    ‖e.symm ((e x).1, 0)‖ ≤ 48*A^8*‖x‖ := by
  let D := fun y => M (M y) - (2 * re w) • M y + ‖w‖^2 • y
  let a := (z-w)*(z-conj w)
  have hA := (norm_nonneg M).trans hM
  have hD (y : E) : ‖D y‖ ≤ 4*A^2*‖y‖ := quadratic_bound M w hM hw y
  have ha : 1 ≤ A^2 * ‖a‖ := by
    rw [show ‖a‖ = ‖z-w‖*‖z-conj w‖ from norm_mul _ _, sq, mul_mul_mul_comm]
    exact one_le_mul_of_one_le_of_one_le h₁ h₂
  have hu : ‖a‖ ≤ 4*A^2 := by
    rw [show ‖a‖ = ‖z-w‖*‖z-conj w‖ from norm_mul _ _]
    calc
      _ ≤ (‖z‖+‖w‖)*(‖z‖+‖conj w‖) :=
        mul_le_mul (norm_sub_le _ _) (norm_sub_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (A+A)*(A+A) := by rw [norm_conj]; gcongr
      _ = _ := by ring
  have hr : ‖2*re a‖ ≤ 8*A^2 := by
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    linarith [(norm_re_le_norm a).trans hu]
  have hc : ‖a‖^2 * ‖e.symm ((e x).1, 0)‖ ≤ 48*A^4*‖x‖ := by
    rw [← Real.norm_of_nonneg (sq_nonneg ‖a‖), ← norm_smul,
      two_summand_projection M e z w h x]
    change ‖(2*re a) • D x - D (D x)‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul]
    calc
      _ ≤ 8*A^2*(4*A^2*‖x‖) + 4*A^2*(4*A^2*‖x‖) := by
        apply add_le_add
        · exact mul_le_mul hr (hD x) (norm_nonneg _) (by positivity)
        · exact (hD (D x)).trans (mul_le_mul_of_nonneg_left (hD x) (by positivity))
      _ = _ := by ring
  calc
    _ ≤ (A^2*‖a‖)^2 * ‖e.symm ((e x).1, 0)‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ ha)
    _ = A^4*(‖a‖^2 * ‖e.symm ((e x).1, 0)‖) := by ring
    _ ≤ A^4*(48*A^4*‖x‖) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

end ContinuousLinearMap
