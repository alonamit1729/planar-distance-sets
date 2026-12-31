module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.RingTheory.Norm.Transitivity

/-!
# Real volume under special linear changes of columns

A square matrix of determinant one over a real or complex field induces
a map of real determinant one after restriction of scalars. This gives
volume preservation for one column and for a pair of columns. More generally,
the determinant on two columns is a power of the norm of the determinant,
with exponent twice the real dimension of the field.
-/

public section

namespace MeasureTheory

variable {K ι : Type*} [RCLike K] [Fintype ι] [DecidableEq ι]

local notation "V" => EuclideanSpace K ι

/-- Real determinant of a real or complex special linear change of coordinates. -/
theorem det_restrictScalars_toEuclideanLin_one (B : Matrix ι ι K) (hB : B.det = 1) :
    LinearMap.det (B.toEuclideanLin.restrictScalars ℝ) = 1 := by
  rw [LinearMap.det_restrictScalars]
  change Algebra.norm ℝ (LinearMap.det (B.toLpLin 2 2)) = 1
  rw [LinearMap.det_toLpLin, hB, map_one]

/-- The real determinant of the simultaneous action on two columns. The
algebra norm is invariant under conjugation, so its square can be evaluated
on the product of a scalar and its conjugate. This includes singular matrices. -/
theorem det_columns (B : Matrix ι ι K) :
    LinearMap.det ((B.toEuclideanLin.restrictScalars ℝ).prodMap
      (B.toEuclideanLin.restrictScalars ℝ)) = ‖B.det‖ ^ (2 * Module.finrank ℝ K) := by
  rw [LinearMap.det_prodMap, LinearMap.det_restrictScalars]
  change Algebra.norm ℝ (LinearMap.det (B.toLpLin 2 2)) *
    Algebra.norm ℝ (LinearMap.det (B.toLpLin 2 2)) = _
  rw [LinearMap.det_toLpLin]
  calc
    _ = Algebra.norm ℝ (RCLike.conjAe B.det * B.det) := by
      rw [map_mul, Algebra.norm_eq_of_algEquiv]
    _ = Algebra.norm ℝ (algebraMap ℝ K (‖B.det‖ ^ 2)) := by
      apply congrArg (Algebra.norm ℝ)
      change (starRingEnd K) B.det * B.det = (↑(‖B.det‖ ^ 2) : K)
      rw [RCLike.conj_mul, RCLike.ofReal_pow]
    _ = _ := by rw [Algebra.norm_algebraMap, pow_mul]

variable [MeasurableSpace K] [BorelSpace K]

/-- Exact pushforward of real volume by an invertible change of two columns. -/
theorem map_volume_columns (B : Matrix ι ι K) (hB : B.det ≠ 0) :
    Measure.map (fun x : V × V => (B.toEuclideanLin x.1, B.toEuclideanLin x.2)) volume =
      ENNReal.ofReal (‖B.det‖ ^ (2 * Module.finrank ℝ K))⁻¹ • volume := by
  have : ((volume : Measure V).prod (volume : Measure V)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure (volume : Measure V) (volume : Measure V)
  have hp := pow_pos (norm_pos_iff.mpr hB) (2 * Module.finrank ℝ K)
  exact (Measure.map_linearMap_addHaar_eq_smul_addHaar
    ((volume : Measure V).prod (volume : Measure V))
    ((det_columns B).trans_ne hp.ne')).trans (by
      rw [det_columns, abs_of_pos (inv_pos.mpr hp)]
      rfl)

/-- Special linear maps preserve the standard real volume on a column. -/
theorem volume_preserving_column (B : Matrix ι ι K) (hB : B.det = 1) :
    MeasurePreserving (fun x : V => B.toEuclideanLin x) volume volume := by
  have h := det_restrictScalars_toEuclideanLin_one B hB
  refine ⟨B.toEuclideanLin.continuous_of_finiteDimensional.measurable, ?_⟩
  exact (Measure.map_linearMap_addHaar_eq_smul_addHaar volume (h.trans_ne one_ne_zero)).trans
    (by rw [h, inv_one, abs_one, ENNReal.ofReal_one, one_smul])

/-- Acting by the same special linear matrix on two columns preserves volume. -/
theorem volume_preserving_columns (B : Matrix ι ι K) (hB : B.det = 1) :
    MeasurePreserving (fun x : V × V => (B.toEuclideanLin x.1, B.toEuclideanLin x.2))
      volume volume :=
  (volume_preserving_column B hB).prod (volume_preserving_column B hB)

/-- The joint column transformation is a measurable embedding. -/
theorem measurableEmbedding_columns (B : Matrix ι ι K) (hB : B.det = 1) :
    MeasurableEmbedding (fun x : V × V => (B.toEuclideanLin x.1, B.toEuclideanLin x.2)) := by
  have h : IsUnit (LinearMap.det (B.toEuclideanLin.restrictScalars ℝ)) := by
    rw [det_restrictScalars_toEuclideanLin_one B hB]
    exact isUnit_one
  let e := (LinearMap.equivOfIsUnitDet h).toContinuousLinearEquiv.toHomeomorph
  have he : (e : V → V) = B.toEuclideanLin := funext (LinearMap.equivOfIsUnitDet_apply h)
  have hm := e.measurableEmbedding
  rw [he] at hm
  exact hm.prodMap hm

end MeasureTheory
