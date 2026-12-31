module

public import Application.GaussianMarginal
public import Reusable.Analysis.Matrix.ColumnPair
import Mathlib.Tactic.FinCases

/-!
# Euclidean block coordinates for the selected slice tests

The block coordinates used by the affine estimate carry the Frobenius norm.
The inverse splitting takes a tangent vector and a normal vector in that order.
It uses exactly the frame of the slice normalizer. The selected matrix acts
on the two columns after reconstruction.
-/

@[expose] public section

open MeasureTheory

namespace PriceEntropy

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (V × V)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Split a two-column block into its tangent and offset coordinates for a unit direction. -/
noncomputable def sliceSplit {u : V} (hu : ‖u‖ = 1) : E ≃ₗᵢ[ℝ] E :=
  let packedTranspose : E →ₗ[ℝ] E := {
    toFun z := WithLp.toLp 2 (transposeColumns z.ofLp)
    map_add' x y := by
      apply WithLp.ofLp_injective
      ext i <;> fin_cases i <;> rfl
    map_smul' r x := by
      apply WithLp.ofLp_injective
      ext i <;> fin_cases i <;> rfl
  }
  let L : E →ₗᵢ[ℝ] E := {
    toLinearMap := (directionFrame u).toColumnPair.comp packedTranspose
    norm_map' z := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_comm (‖z.fst‖ ^ 2)]
      exact frobSq_chart hu z.snd z.fst
  }
  (L.toLinearIsometryEquiv rfl).symm

/-- The inverse uses the rows of tangent and normal coefficients in the unitary frame. -/
theorem sliceSplit_symm_apply {u : V} (hu : ‖u‖ = 1) (t s : V) :
    (sliceSplit hu).symm (WithLp.toLp 2 (t, s)) =
      WithLp.toLp 2 (leftColumns (directionFrame u) (transposeColumns (t, s))) := rfl

/-- The forward splitting gives the original tangent and normal coordinates,
including the prescribed phase of the complex offset. -/
theorem sliceSplit_apply {u : V} (hu : ‖u‖ = 1) (z : E) :
    sliceSplit hu z = WithLp.toLp 2 (tangentColumn u z.ofLp, offset u z.ofLp) := by
  apply (sliceSplit hu).symm.injective
  rw [LinearIsometryEquiv.symm_apply_apply, sliceSplit_symm_apply]
  apply WithLp.ofLp_injective
  exact (offsetChart_reconstruct hu z.ofLp).symm

/-- Projection onto the second summand is the normal map used in the block law. -/
theorem sliceSplit_snd {u : V} (hu : ‖u‖ = 1) (z : E) :
    (sliceSplit hu z).snd = offset u z.ofLp := by
  rw [sliceSplit_apply]
  rfl

/-- The selected determinant-one change in Euclidean block coordinates. -/
noncomputable def columnChange {B : Mat} (hB : B.det = 1) : E ≃L[ℝ] E :=
  B.columnPairEquiv (hB.trans_ne one_ne_zero)

/-- Unpacking recovers left multiplication on each column. -/
theorem columnChange_apply {B : Mat} (hB : B.det = 1) (z : E) :
    (columnChange hB z).ofLp = leftColumns B z.ofLp := rfl

/-- The real volume factor is one over both the real and complex fields. -/
theorem abs_det_columnChange {B : Mat} (hB : B.det = 1) :
    |LinearMap.det (columnChange hB).toLinearEquiv.toLinearMap| = 1 := by
  change |LinearMap.det B.toColumnPair| = 1
  rw [Matrix.det_toColumnPair, hB, norm_one, one_pow, abs_one]

/-- The selected change obeys the single-column operator norm bound. -/
theorem norm_columnChange_le {B : Mat} (hB : B.det = 1) :
    ‖(columnChange hB).toContinuousLinearMap‖ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ :=
  B.norm_toColumnPair_le

/-- Determinant one in dimension two gives the same bound for the inverse. -/
theorem norm_columnChange_symm_le {B : Mat} (hB : B.det = 1) :
    ‖(columnChange hB).symm.toContinuousLinearMap‖ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  have h := B.norm_columnPairEquiv_symm_le_fin_two (hB.trans_ne one_ne_zero)
  refine h.trans_eq ?_
  rw [hB, norm_one, div_one]

set_option synthInstance.maxSize 2048 in

/-- Euclidean packing preserves the product volume of the two columns. -/
theorem integral_packedColumns (w : V × V → ℝ) :
    (∫ z : E, w z.ofLp) = ∫ z, w z :=
  (WithLp.volume_preserving_ofLp V V).integral_comp
    (MeasurableEquiv.toLp 2 (V × V)).symm.measurableEmbedding w

/-- The factor in the affine product estimate is the exact slice normalizer
of the selected test, with no extra Jacobian or phase. -/
theorem sliceSplit_factor {u : V} (hu : ‖u‖ = 1) {B : Mat} (hB : B.det = 1) (w : V × V → ℝ) :
    (∫ s : V, (∫ t : V,
      w (columnChange hB ((sliceSplit hu).symm (WithLp.toLp 2 (t, s)))).ofLp) ^ 2) =
      sliceC u (w ∘ leftColumns B) := rfl

end PriceEntropy
