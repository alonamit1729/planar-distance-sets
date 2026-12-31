module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
# Normalizing a bounded neighborhood by a choice of columns

Choose columns in the set whose determinant is close to the supremum in
absolute value. Replacing each column in turn gives coordinate bounds for
all points of the set in the resulting basis. This yields a Euclidean
radius arbitrarily close to the square root of the dimension, even for
sets which are neither closed nor convex.
-/

public section

open Real Finset Bornology Matrix
open scoped Topology

namespace EuclideanGeometry

variable {K ι : Type*} [RCLike K] [Fintype ι] [DecidableEq ι]

local notation "V" => EuclideanSpace K ι

private theorem column_det_bddAbove {S : Set V} (hb : IsBounded S) :
    BddAbove ((fun M : Matrix ι ι K => ‖M.det‖) ''
      {M | ∀ i, M.toEuclideanLin (EuclideanSpace.single i 1) ∈ S}) := by
  obtain ⟨B, hB⟩ := hb.exists_norm_le
  have hk : IsCompact ((Metric.closedBall (0 : K) B).matrix : Set (Matrix ι ι K)) :=
    (isCompact_closedBall _ _).matrix
  apply BddAbove.mono _ (hk.image continuous_id.matrix_det.norm).bddAbove
  apply Set.image_mono
  intro M hM i j
  rw [Metric.mem_closedBall, dist_zero_right]
  simpa [toEuclideanLin, toLpLin_apply] using
    (PiLp.norm_apply_le _ i).trans (hB _ (hM j))

private theorem exists_pos_column_det {S : Set V} (h₀ : S ∈ 𝓝 0) :
    ∃ M : Matrix ι ι K, (∀ i, M.toEuclideanLin (EuclideanSpace.single i 1) ∈ S) ∧
      0 < ‖M.det‖ := by
  obtain ⟨r, hr, hrS⟩ := Metric.mem_nhds_iff.mp h₀
  let a : K := ↑(r / 2)
  refine ⟨a • 1, fun i => hrS ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right]
    simpa [toEuclideanLin, toLpLin_one, norm_smul, a, RCLike.norm_ofReal,
      abs_of_pos hr] using half_lt_self hr
  · rw [det_smul, det_one, mul_one]
    exact norm_pos_iff.mpr (pow_ne_zero _ (RCLike.ofReal_ne_zero.mpr (half_pos hr).ne'))

private theorem column_replacement {S : Set V} {R : Matrix ι ι K}
    (hR : ∀ i, R.toEuclideanLin (EuclideanSpace.single i 1) ∈ S)
    {v : V} (hv : R.toEuclideanLin v ∈ S) (j : ι) :
    ‖v j‖ * ‖R.det‖ ∈ (fun M : Matrix ι ι K => ‖M.det‖) ''
      {M | ∀ i, M.toEuclideanLin (EuclideanSpace.single i 1) ∈ S} := by
  refine ⟨R.updateCol j (R.toEuclideanLin v), fun i => ?_, ?_⟩
  · by_cases hij : i = j
    · subst i
      convert hv using 1
      ext k
      simp [toEuclideanLin, toLpLin_apply]
    · convert hR i using 1
      ext k
      simp [toEuclideanLin, toLpLin_apply, updateCol_ne hij]
  · have he : (R.toEuclideanLin v).ofLp = fun k => ∑ i, v i • R k i := by
      funext k
      simp [toEuclideanLin, toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
    change ‖(R.updateCol j (R.toEuclideanLin v)).det‖ = _
    rw [he, R.det_updateCol_sum j v, smul_eq_mul, norm_mul]

/-- A bounded neighborhood of zero in real or complex Euclidean space admits
a basis of vectors from the set such that the coordinates of every point of
the set have Euclidean norm less than the prescribed constant, provided that
constant exceeds the square root of the dimension. -/
theorem exists_column_normalization_bound {S : Set V} (hb : IsBounded S) (h₀ : S ∈ 𝓝 0)
    {c : ℝ} (hc : √(Fintype.card ι) < c) :
    ∃ R : Matrix ι ι K, R.det ≠ 0 ∧
      (∀ i, R.toEuclideanLin (EuclideanSpace.single i 1) ∈ S) ∧
      ∀ v : V, R.toEuclideanLin v ∈ S → ‖v‖ < c := by
  let D := (fun M : Matrix ι ι K => ‖M.det‖) ''
    {M | ∀ i, M.toEuclideanLin (EuclideanSpace.single i 1) ∈ S}
  have hD : BddAbove D := column_det_bddAbove hb
  obtain ⟨M, hM, hp⟩ := exists_pos_column_det h₀
  have hm : ‖M.det‖ ∈ D := ⟨M, hM, rfl⟩
  have hpos := hp.trans_le (le_csSup hD hm)
  have hc₀ := (sqrt_nonneg _).trans_lt hc
  have hlt : √(Fintype.card ι) * sSup D / c < sSup D := by
    rw [div_lt_iff₀ hc₀, mul_comm (sSup D)]
    exact mul_lt_mul_of_pos_right hc hpos
  obtain ⟨_, ⟨R, hR, rfl⟩, hR'⟩ := exists_lt_of_lt_csSup ⟨_, hm⟩ hlt
  have hdet : 0 < ‖R.det‖ := lt_of_le_of_lt (by positivity) hR'
  refine ⟨R, norm_pos_iff.mp hdet, hR, fun v hv => ?_⟩
  have hcoord (j : ι) : ‖v j‖ * ‖R.det‖ ≤ sSup D :=
    le_csSup hD (column_replacement hR hv j)
  have hnorm : ‖v‖ * ‖R.det‖ ≤ √(Fintype.card ι) * sSup D := by
    rw [← sq_le_sq₀ (by positivity) (by positivity), mul_pow, mul_pow,
      EuclideanSpace.norm_sq_eq, sum_mul, sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : ι, (sSup D) ^ 2 := by
        refine sum_le_sum fun j _ => ?_
        rw [← mul_pow]
        exact (sq_le_sq₀ (by positivity) hpos.le).mpr (hcoord j)
      _ = _ := by simp
  apply lt_of_mul_lt_mul_right _ hdet.le
  exact hnorm.trans_lt ((div_lt_iff₀ hc₀).mp hR' |>.trans_eq (mul_comm _ _))

/-- Choose an invertible matrix with columns in a bounded neighborhood of
zero so that every unit direction, scaled by the prescribed factor before
applying this matrix, lands outside the set. -/
theorem exists_column_normalization {S : Set V} (hb : IsBounded S) (h₀ : S ∈ 𝓝 0)
    {c : ℝ} (hc : √(Fintype.card ι) < c) :
    ∃ R : Matrix ι ι K, R.det ≠ 0 ∧
      (∀ i, R.toEuclideanLin (EuclideanSpace.single i 1) ∈ S) ∧
      ∀ v : V, ‖v‖ = 1 → (c : K) • R.toEuclideanLin v ∉ S := by
  obtain ⟨R, hd, hR, h⟩ := exists_column_normalization_bound hb h₀ hc
  refine ⟨R, hd, hR, fun v hv hm => ?_⟩
  rw [← map_smul] at hm
  have hlt := h _ hm
  rw [norm_smul, RCLike.norm_ofReal, abs_of_pos ((sqrt_nonneg _).trans_lt hc),
    hv, mul_one] at hlt
  exact lt_irrefl _ hlt

end EuclideanGeometry
