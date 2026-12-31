module

public import Application.Offset
public import Application.ProjectiveKernel
public import Reusable.MeasureTheory.SLColumns
public import Reusable.MeasureTheory.ScaledMap
public import Reusable.MeasureTheory.ColumnTranspose
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two-offset Jacobian and independent graph-label reference measure

When the two rows are independent the ordered offset pair identifies the
original point and multiplies real volume by exactly the direction kernel.
-/

@[expose] public section

open MeasureTheory Matrix Real

namespace PriceEntropy

variable {K ι : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Rows of the map taking a single column to its two signed offsets. -/
private noncomputable def offsetMatrix (v w : V) : Mat := !![-v 1, v 0; -w 1, w 0]

variable {u : ι → EuclideanSpace K (Fin 2)} {i j : ι}

private theorem kernel_offsetMatrix (u : ι → V) (i j : ι) :
    directionKernel u i j = ‖(offsetMatrix (u i) (u j)).det‖ ^ (2 * Module.finrank ℝ K) := by
  rw [directionKernel,offsetMatrix,det_fin_two_of]
  congr 2
  ring

private theorem det_offsetMatrix_ne_zero (hk : 0 < directionKernel u i j) :
    (offsetMatrix (u i) (u j)).det ≠ 0 := by
  intro h
  rw [kernel_offsetMatrix, h, norm_zero,
    zero_pow (Nat.mul_ne_zero (by decide) (Module.finrank_pos (R := ℝ) (M := K)).ne')] at hk
  exact lt_irrefl _ hk

private theorem offset_pair_eq (v w : V) :
    (fun y : V × V => (offset v y,offset w y)) = transposeColumns ∘
      (fun y : V × V => ((offsetMatrix v w).toEuclideanLin y.1,
        (offsetMatrix v w).toEuclideanLin y.2)) := by
  funext y
  ext k <;> fin_cases k <;> simp [offset, transposeColumns, offsetMatrix] <;> rfl

variable [MeasurableSpace K] [BorelSpace K]

/-- Real Jacobian for two offsets in distinct projective directions, with
the exponent counting both columns and the real dimension of the field. -/
theorem map_volume_offset_pair (hk : 0 < directionKernel u i j) :
    Measure.map (fun y : V × V => (offset (u i) y, offset (u j) y)) volume =
      ENNReal.ofReal (directionKernel u i j)⁻¹ • (volume : Measure (V × V)) := by
  have hm : Measurable (⇑(offsetMatrix (u i) (u j)).toEuclideanLin) :=
    (offsetMatrix (u i) (u j)).toEuclideanLin.continuous_of_finiteDimensional.measurable
  have hcol : Measurable (fun y : V × V => ((offsetMatrix (u i) (u j)).toEuclideanLin y.1,
      (offsetMatrix (u i) (u j)).toEuclideanLin y.2)) :=
    (hm.comp measurable_fst).prodMk (hm.comp measurable_snd)
  rw [offset_pair_eq, ← Measure.map_map volume_preserving_transposeColumns.measurable hcol,
    map_volume_columns _ (det_offsetMatrix_ne_zero hk),
    Measure.map_smul _ volume_preserving_transposeColumns.measurable.aemeasurable,
    volume_preserving_transposeColumns.map_eq, kernel_offsetMatrix]

/-- Pullback of any integrable test on a pair of offsets, weighted by
the real Jacobian. The test can include a jointly measurable event. -/
theorem integrable_offset_pair_test (hk : 0 < directionKernel u i j)
    {w : V × V → ℝ} (hw : Integrable w) :
    Integrable (fun y : V × V =>
      directionKernel u i j * w (offset (u i) y, offset (u j) y)) :=
  (hw.smul_comp_of_map_eq_smul
    ((continuous_offset (u i)).measurable.prodMk
      (continuous_offset (u j)).measurable).aemeasurable hk (map_volume_offset_pair hk)).1

/-- Exact integral identity for any integrable two-offset test. -/
theorem integral_offset_pair_test (hk : 0 < directionKernel u i j)
    {w : V × V → ℝ} (hw : Integrable w) :
    (∫ y : V × V, directionKernel u i j * w (offset (u i) y, offset (u j) y)) =
      ∫ z, w z :=
  (hw.smul_comp_of_map_eq_smul
    ((continuous_offset (u i)).measurable.prodMk
      (continuous_offset (u j)).measurable).aemeasurable hk (map_volume_offset_pair hk)).2

/-- Pulling back independent integrable densities at two transverse offsets
and multiplying by the exact Jacobian gives an integrable function. -/
theorem integrable_offset_pair (hk : 0 < directionKernel u i j)
    {a b : V → ℝ} (ha : Integrable a) (hb : Integrable b) :
    Integrable (fun y : V × V =>
      directionKernel u i j * (a (offset (u i) y) * b (offset (u j) y))) :=
  integrable_offset_pair_test hk (ha.mul_prod hb)

/-- Exact mass of the independent graph-label reference for an ordered
pair of transverse directions. -/
theorem integral_offset_pair (hk : 0 < directionKernel u i j)
    {a b : V → ℝ} (ha : Integrable a) (hb : Integrable b) :
    (∫ y : V × V, directionKernel u i j * (a (offset (u i) y) * b (offset (u j) y))) =
      (∫ x, a x) * ∫ x, b x := by
  exact (integral_offset_pair_test hk (ha.mul_prod hb)).trans (integral_prod_mul a b)

/-- The ordered offsets of two transverse directions determine the block
bijectively, with a measurable inverse. -/
theorem exists_offset_pair_equiv (hk : 0 < directionKernel u i j) :
    ∃ e : (V × V) ≃ᵐ (V × V), ⇑e =
      (fun y : V × V => (offset (u i) y, offset (u j) y)) := by
  let B := offsetMatrix (u i) (u j)
  have h : IsUnit (LinearMap.det B.toEuclideanLin) := by
    change IsUnit (LinearMap.det (B.toLpLin 2 2))
    rw [LinearMap.det_toLpLin]
    exact isUnit_iff_ne_zero.mpr (det_offsetMatrix_ne_zero hk)
  let e := (LinearMap.equivOfIsUnitDet h).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he : (e : V → V) = B.toEuclideanLin := funext (LinearMap.equivOfIsUnitDet_apply h)
  have hi : Function.Involutive (transposeColumns (K := K)) := by
    intro y
    ext k <;> fin_cases k <;> rfl
  let t := MeasurableEquiv.ofInvolutive _ hi volume_preserving_transposeColumns.measurable
  refine ⟨(e.prodCongr e).trans t, ?_⟩
  rw [offset_pair_eq]
  funext y
  change transposeColumns (e y.1, e y.2) = _
  rw [he]
  rfl

end PriceEntropy
