module

public import Reusable.Analysis.HopfChord
public import Reusable.MeasureTheory.SLColumns
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Integrating one row of a two-row Gram determinant

For the matrix with rows `s` and `t`, the determinant of one plus its Gram
matrix is a positive quadratic polynomial in `t`. A determinant-one map and
a real dilation transform this polynomial to a multiple of `1 + ‖t‖^2`.
The Hopf formula gives one map that works over the reals and complexes,
including at the zero row.
-/

public section

open Real Matrix EuclideanGeometry
open scoped RealInnerProductSpace

namespace MeasureTheory

variable {K : Type*} [RCLike K]

local notation "V" => EuclideanSpace K (Fin 2)

private theorem gram_row_aux (s : V) {L : ℝ} (hL : 0 < L) (hs : L ^ 2 = 1 + ‖s‖ ^ 2) :
    √(1 + ‖(-(2 * L)⁻¹ : ℝ) • hopfCoords s‖ ^ 2) = (2 + ‖s‖ ^ 2) / (2 * L) := by
  rw [sqrt_eq_iff_eq_sq (by positivity) (by positivity), norm_smul, mul_pow, Real.norm_eq_abs,
    sq_abs, neg_sq, norm_hopfCoords]
  field_simp
  rw [hs]
  ring

/-- A determinant-one change of coordinates and a real dilation make the
Gram determinant radial in the second row. This holds even when `s = 0`. -/
theorem exists_gram_row_change (s : V) :
    ∃ B : Matrix (Fin 2) (Fin 2) K, B.det = 1 ∧ ∀ t : V,
      1 + ‖s‖^2 + ‖t‖^2 + ‖t 0 * s 1 - t 1 * s 0‖^2 =
        (1 + ‖s‖^2) * (1 + ‖(√(√(1 + ‖s‖^2)))⁻¹ • B.toEuclideanLin t‖^2) := by
  let L := √(1 + ‖s‖^2)
  have hL : 0 < L := by unfold L; positivity
  have hs : L ^ 2 = 1 + ‖s‖ ^ 2 := sq_sqrt (by positivity)
  let x := (-(2 * L)⁻¹ : ℝ) • hopfCoords s
  refine ⟨spinFactor x, det_spinFactor x, fun t => ?_⟩
  have h : L * ‖(spinFactor x).toEuclideanLin t‖^2 =
      ‖t‖^2 + ‖t 0 * s 1 - t 1 * s 0‖^2 := by
    rw [norm_spinFactor_sq, ← hopf_chord_homogeneous t s]
    unfold x
    rw [gram_row_aux s hL hs, real_inner_smul_left, real_inner_comm (hopfCoords s) (hopfCoords t)]
    field_simp
    ring
  rw [add_assoc (1 + ‖s‖^2), ← h, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow,
    sq_sqrt hL.le]
  rw [← hs]
  field_simp

variable [MeasurableSpace K] [BorelSpace K]

/-- Integrate any real function of the Gram determinant in one row.
The factor uses real dimension, including for complex entries. -/
theorem gram_row_integral_comp (s : V) (f : ℝ → ℝ) :
    (∫ t : V, f (1 + ‖s‖^2 + ‖t‖^2 + ‖t 0 * s 1 - t 1 * s 0‖^2)) =
      (1 + ‖s‖^2) ^ ((Module.finrank ℝ K : ℝ) / 2) *
        ∫ t : V, f ((1 + ‖s‖^2) * (1 + ‖t‖^2)) := by
  obtain ⟨B, hB, h⟩ := exists_gram_row_change s
  have hd : IsUnit (LinearMap.det (B.toEuclideanLin.restrictScalars ℝ)) := by
    rw [det_restrictScalars_toEuclideanLin_one B hB]
    exact isUnit_one
  let e := (LinearMap.equivOfIsUnitDet hd).toContinuousLinearEquiv.toHomeomorph
  have he : (e : V → V) = B.toEuclideanLin := funext (LinearMap.equivOfIsUnitDet_apply hd)
  have hm := e.measurableEmbedding
  rw [he] at hm
  let F := fun t : V => f ((1 + ‖s‖^2) * (1 + ‖t‖^2))
  have hr : Module.finrank ℝ V = 2 * Module.finrank ℝ K := by
    rw [← Module.finrank_mul_finrank ℝ K V, finrank_euclideanSpace_fin, mul_comm]
  have hs : 0 ≤ 1 + ‖s‖^2 := by positivity
  simp_rw [h]
  change (∫ t : V, F ((√(√(1 + ‖s‖^2)))⁻¹ • B.toEuclideanLin t)) = _
  rw [(volume_preserving_column B hB).integral_comp hm
    (fun t => F ((√(√(1 + ‖s‖^2)))⁻¹ • t)),
    Measure.integral_comp_inv_smul_of_nonneg volume F (sqrt_nonneg _),
    hr, smul_eq_mul, pow_mul, sq_sqrt (sqrt_nonneg _), sqrt_eq_rpow,
    ← rpow_mul_natCast hs]
  congr 2
  ring

/-- The exact one-row marginal of an inverse power of a Gram determinant.
With the Bochner integral convention this identity holds for every real
exponent, whether or not the integral converges. -/
theorem gram_row_integral (s : V) (r : ℝ) :
    (∫ t : V, (1 + ‖s‖^2 + ‖t‖^2 + ‖t 0 * s 1 - t 1 * s 0‖^2) ^ (-r)) =
      (1 + ‖s‖^2) ^ ((Module.finrank ℝ K : ℝ) / 2 - r) * ∫ t : V, (1 + ‖t‖^2) ^ (-r) := by
  rw [gram_row_integral_comp s (fun u => u ^ (-r))]
  have hs : 0 < 1 + ‖s‖^2 := by positivity
  simp_rw [Real.mul_rpow hs.le (by positivity : 0 ≤ 1 + ‖_‖^2)]
  rw [integral_const_mul, ← mul_assoc, ← rpow_add hs, sub_eq_add_neg]

end MeasureTheory
