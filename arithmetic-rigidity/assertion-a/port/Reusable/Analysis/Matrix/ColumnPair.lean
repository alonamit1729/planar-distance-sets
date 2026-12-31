module

public import Reusable.Analysis.Matrix.DetStretch
public import Reusable.MeasureTheory.SLColumns
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# Simultaneous action of a matrix on two Euclidean columns

Packing a pair of columns in the Hilbert direct sum gives the Frobenius norm.
The real determinant is unchanged by packing. The operator norm bound for a
single column transfers without a dimension factor, including the inverse
bound in dimension two.
-/

@[expose] public section

namespace Matrix

variable {K ι : Type*} [RCLike K] [Fintype ι] [DecidableEq ι]
local notation "V" => EuclideanSpace K ι
local notation "E" => WithLp 2 (V × V)

/-- Left multiplication on both columns, regarded as a real linear map. -/
noncomputable def toColumnPair (B : Matrix ι ι K) : E →ₗ[ℝ] E :=
  let L := B.toEuclideanLin.restrictScalars ℝ
  (WithLp.linearEquiv 2 ℝ (V × V)).symm.conj (L.prodMap L)

/-- Component formula for the action on a pair of columns. -/
theorem toColumnPair_apply (B : Matrix ι ι K) (z : E) :
    B.toColumnPair z = WithLp.toLp 2 (B.toEuclideanLin z.fst, B.toEuclideanLin z.snd) := rfl

/-- Exact real determinant for a pair of Euclidean columns, including singular matrices. -/
theorem det_toColumnPair (B : Matrix ι ι K) :
    LinearMap.det B.toColumnPair = ‖B.det‖ ^ (2 * Module.finrank ℝ K) := by
  let L := B.toEuclideanLin.restrictScalars ℝ
  exact (LinearMap.det_conj (L.prodMap L) (WithLp.linearEquiv 2 ℝ (V × V)).symm).trans
    (MeasureTheory.det_columns B)

/-- The continuous real-linear change of two Euclidean columns by an invertible matrix. -/
noncomputable def columnPairEquiv (B : Matrix ι ι K) (hB : B.det ≠ 0) : E ≃L[ℝ] E :=
  (B.toColumnPair.equivOfDetNeZero (by
    rw [det_toColumnPair]
    exact pow_ne_zero _ (norm_ne_zero_iff.mpr hB))).toContinuousLinearEquiv

/-- The forward action of the equivalence agrees with left multiplication. -/
theorem columnPairEquiv_apply (B : Matrix ι ι K) (hB : B.det ≠ 0) (z : E) :
    B.columnPairEquiv hB z = B.toColumnPair z := rfl

omit [DecidableEq ι] in
private theorem norm_pair_le {x y : E} {C : ℝ} (hC : 0 ≤ C)
    (hf : ‖x.fst‖ ≤ C * ‖y.fst‖) (hs : ‖x.snd‖ ≤ C * ‖y.snd‖) :
    ‖x‖ ≤ C * ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [mul_pow, WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    mul_add, ← mul_pow, ← mul_pow]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hf 2)
    (pow_le_pow_left₀ (norm_nonneg _) hs 2)

/-- Packing two columns incurs no loss in the operator norm estimate. -/
theorem norm_toColumnPair_le (B : Matrix ι ι K) :
    ‖B.toColumnPair.toContinuousLinearMap‖ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun z =>
    norm_pair_le (norm_nonneg _) ?_ ?_
  · exact B.toEuclideanLin.toContinuousLinearMap.le_opNorm z.fst
  · exact B.toEuclideanLin.toContinuousLinearMap.le_opNorm z.snd

/-- In dimension two the inverse norm on column pairs is bounded by
the original single-column operator norm divided by the absolute determinant. -/
theorem norm_columnPairEquiv_symm_le_fin_two (B : Matrix (Fin 2) (Fin 2) K)
    (hB : B.det ≠ 0) :
    ‖(B.columnPairEquiv hB).symm.toContinuousLinearMap‖ ≤
      ‖B.toEuclideanLin.toContinuousLinearMap‖ / ‖B.det‖ := by
  have hd := norm_pos_iff.mpr hB
  have hc := div_nonneg (norm_nonneg B.toEuclideanLin.toContinuousLinearMap) hd.le
  have h (x : EuclideanSpace K (Fin 2)) :
      ‖x‖ ≤ ‖B.toEuclideanLin.toContinuousLinearMap‖ / ‖B.det‖ * ‖B.toEuclideanLin x‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hd, mul_comm, mul_comm ‖B.toEuclideanLin.toContinuousLinearMap‖]
    exact B.norm_det_mul_norm_le_norm_apply_mul_opNorm_fin_two x
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun z => ?_
  obtain ⟨y, rfl⟩ := (B.columnPairEquiv hB).surjective z
  change ‖(B.columnPairEquiv hB).symm (B.columnPairEquiv hB y)‖ ≤ _
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact norm_pair_le hc (h y.fst) (h y.snd)

end Matrix
