module

public import Application.OffsetEndpoint
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Affine changes of the matrix variable in §3.4

The two columns of `Y` are transformed by `Z = A Y R + T`. For the
canonical perpendicular, the scalar multiplying the old offset row is
`det A / ‖A u‖`. The formula works for both fields, with an ordinary
transpose in the right action. The resulting map of offset rows at a fixed
direction is a homeomorphism.
-/

@[expose] public section

open MeasureTheory Matrix

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Right multiplication on the matrix represented by its two columns. -/
noncomputable def rightColumns (R : Mat) (y : Y) : Y :=
  transposeColumns (leftColumns Rᵀ (transposeColumns y))

/-- The matrix variable after the affine change in §3.4. -/
noncomputable def affineColumns (A R : Mat) (T y : Y) : Y :=
  rightColumns R (leftColumns A y) + T

/-- Transposition as an involution on the two columns. -/
noncomputable def transposeEquiv : Y ≃ₗ[K] Y where
  toFun := transposeColumns
  invFun := transposeColumns
  left_inv y := by ext i <;> fin_cases i <;> rfl
  right_inv y := by ext i <;> fin_cases i <;> rfl
  map_add' y z := by ext i <;> fin_cases i <;> rfl
  map_smul' r y := by ext i <;> fin_cases i <;> rfl

/-- Invertible matrix acting on a column. -/
noncomputable def columnEquiv {A : Mat} (hA : A.det ≠ 0) : V ≃ₗ[K] V := by
  have h : IsUnit (LinearMap.det A.toEuclideanLin) := by
    change IsUnit (LinearMap.det (A.toLpLin 2 2))
    rw [LinearMap.det_toLpLin]
    exact isUnit_iff_ne_zero.mpr hA
  refine LinearEquiv.ofBijective A.toEuclideanLin ?_
  rw [← show ⇑(LinearMap.equivOfIsUnitDet h) = ⇑A.toEuclideanLin from
    funext (LinearMap.equivOfIsUnitDet_apply h)]
  exact (LinearMap.equivOfIsUnitDet h).bijective

/-- The invertible real-linear part of the affine transformation. -/
noncomputable def columnsLinearEquiv {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0) :
    Y ≃ₗ[ℝ] Y :=
  let e := columnEquiv hA
  let d := columnEquiv ((det_transpose R).trans_ne hR)
  (((e.prodCongr e).trans transposeEquiv).trans
    ((d.prodCongr d).trans transposeEquiv)).restrictScalars ℝ

/-- The real-linear part followed by translation gives `A Y R + T`. -/
theorem affineColumns_eq {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0) (T y : Y) :
    affineColumns A R T y = columnsLinearEquiv hA hR y + T := rfl

/-- The matrix parameter change is a homeomorphism. -/
noncomputable def affineColumnsHomeomorph {A R : Mat} (hA : A.det ≠ 0)
    (hR : R.det ≠ 0) (T : Y) : Y ≃ₜ Y :=
  (columnsLinearEquiv hA hR).toContinuousLinearEquiv.toHomeomorph.trans
    (Homeomorph.addRight T)

/-- Evaluation of the homeomorphism on a pair of columns. -/
theorem affineColumnsHomeomorph_apply {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0)
    (T y : Y) : affineColumnsHomeomorph hA hR T y = affineColumns A R T y := rfl

/-- Stretch of a unit representative by an invertible matrix is positive. -/
theorem column_stretch_pos {A : Mat} (hA : A.det ≠ 0) {u : V} (hu : ‖u‖ = 1) :
    0 < ‖A.toEuclideanLin u‖ :=
  norm_pos_iff.mpr ((columnEquiv hA).map_ne_zero_iff.mpr
    (norm_pos_iff.mp (hu.symm ▸ zero_lt_one)))

/-- The coefficient relating the old and new offset rows. -/
noncomputable def offsetScale (A : Mat) (u : V) : K :=
  (↑‖A.toEuclideanLin u‖ : K)⁻¹ * A.det

/-- The coefficient is nonzero even if the original direction is an
eigenvector of the left transformation. -/
theorem offsetScale_ne_zero {A : Mat} (hA : A.det ≠ 0) {u : V} (hu : ‖u‖ = 1) :
    offsetScale A u ≠ 0 :=
  mul_ne_zero (inv_ne_zero (RCLike.ofReal_ne_zero.mpr (column_stretch_pos hA hu).ne')) hA

private theorem offset_leftColumns (A : Mat) (u : V) (y : Y) :
    offset (directionImage A u) (leftColumns A y) = offsetScale A u • offset u y := by
  ext i
  fin_cases i <;>
    simp [offset, directionImage, leftColumns, offsetScale, det_fin_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem offset_rightColumns (R : Mat) (u : V) (y : Y) :
    offset u (rightColumns R y) = Rᵀ.toEuclideanLin (offset u y) := by
  ext i
  fin_cases i <;>
    simp [offset, rightColumns, leftColumns, transposeColumns,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Exact covariance formula for both normal coordinates, including
translation. The right multiplication acts on the offset as a row. -/
theorem offset_affineColumns (A R : Mat) (T : Y) (u : V) (y : Y) :
    offset (directionImage A u) (affineColumns A R T y) =
      offsetScale A u • Rᵀ.toEuclideanLin (offset u y) + offset (directionImage A u) T := by
  have hadd (v : V) (z : Y) : offset v (z + T) = offset v z + offset v T := by
    ext i
    fin_cases i <;> simp [offset] <;> ring
  rw [affineColumns, hadd, offset_rightColumns, offset_leftColumns, map_smul]

/-- A bijective continuous change of graph coordinates at a fixed label. -/
noncomputable def offsetHomeomorph {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0)
    (T : Y) {u : V} (hu : ‖u‖ = 1) : V ≃ₜ V :=
  let d := columnEquiv ((det_transpose R).trans_ne hR)
  let s := LinearEquiv.smulOfNeZero K V _ (offsetScale_ne_zero hA hu)
  (d.trans s).toContinuousLinearEquiv.toHomeomorph.trans
    (Homeomorph.addRight (offset (directionImage A u) T))

/-- Computing the new graph label from the old offset commutes with
computing the offset after the affine change of matrix variable. -/
theorem offsetHomeomorph_offset {A R : Mat} (hA : A.det ≠ 0) (hR : R.det ≠ 0)
    (T : Y) {u : V} (hu : ‖u‖ = 1) (y : Y) :
    offsetHomeomorph hA hR T hu (offset u y) =
      offset (directionImage A u) (affineColumns A R T y) :=
  (offset_affineColumns A R T u y).symm

/-- A compensating right factor on the local normalizer recovers the
same normalized representative after the common change of direction.
This equality precedes any left isometry from polar decomposition. -/
theorem directionImage_comp_inv {A : Mat} (hA : A.det ≠ 0) (B : Mat)
    {u : V} (hu : ‖u‖ = 1) :
    directionImage (B * A⁻¹) (directionImage A u) = directionImage B u := by
  have he : (B * A⁻¹).toEuclideanLin (A.toEuclideanLin u) = B.toEuclideanLin u := by
    change (Matrix.toLpLin 2 2 (B * A⁻¹)) ((Matrix.toLpLin 2 2 A) u) = _
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul, mul_assoc,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), mul_one]
  let r := (↑‖A.toEuclideanLin u‖ : K)
  have hr : r ≠ 0 := RCLike.ofReal_ne_zero.mpr (column_stretch_pos hA hu).ne'
  rw [directionImage, directionImage, directionImage, map_smul, he, norm_smul, norm_inv,
    RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _), RCLike.ofReal_mul,
    RCLike.ofReal_inv, smul_smul, mul_inv, inv_inv]
  rw [mul_comm r, mul_assoc, mul_inv_cancel₀ hr, mul_one]

/-- Applying the inverse matrix to the transformed unit representative
and normalizing returns the original representative. -/
theorem directionImage_inv {A : Mat} (hA : A.det ≠ 0) {u : V} (hu : ‖u‖ = 1) :
    directionImage A⁻¹ (directionImage A u) = u := by
  have h := directionImage_comp_inv hA 1 hu
  have he : (1 : Mat).toEuclideanLin u = u := by
    change (Matrix.toLpLin 2 2 (1 : Mat)) u = u
    rw [Matrix.toLpLin_one, LinearMap.id_apply]
  have hi : directionImage (1 : Mat) u = u := by
    rw [directionImage, he, hu, RCLike.ofReal_one, inv_one, one_smul]
  rw [one_mul, hi] at h
  exact h

end PriceEntropy
