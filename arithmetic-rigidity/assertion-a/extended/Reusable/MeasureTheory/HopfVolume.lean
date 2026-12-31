module

public import Reusable.Analysis.HopfSphere
public import Reusable.MeasureTheory.SphereIsometry
import Reusable.MeasureTheory.RadialHomogeneous
import Mathlib.Tactic.Linarith

/-!
# The Hopf map preserves normalized spherical volume

The two determinant forms associated to lifts of antipodal points
give an isometric coordinate system. A radial test about either point
therefore has the same average as a test of just one coordinate of a
uniform unit vector. This proves the pushforward identity over both
the real and complex numbers without any explicit density formula.
-/

public section

open MeasureTheory Metric Matrix

namespace EuclideanGeometry

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)

/-- The two determinants with unit lifts of antipodes as second columns
are the coordinates of a linear isometry. -/
private theorem norm_antipodal {v w : V} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : hopfCoords w = -hopfCoords v) (x : V) :
    ‖(!![v 1, -v 0; w 1, -w 0]).toEuclideanLin x‖ = ‖x‖ := by
  have hc := hopf_chord_homogeneous x v
  have hd := hopf_chord_homogeneous x w
  rw [hv, one_pow, mul_one] at hc
  rw [hw, one_pow, mul_one, h, inner_neg_right] at hd
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← sub_eq_add_neg,
    mul_comm (v 1), mul_comm (v 0), mul_comm (w 1), mul_comm (w 0)]
  linarith only [hc, hd]

private theorem radial_hopfCoords {f : X → Z} (hf : ∀ x, (f x).val = hopfCoords x.val)
    (k : ℝ → ℝ) (hk : Continuous k) (y : Z) :
    (∫ x, k (dist (f x) y) ∂Measure.unitSphereProbability V) =
    ∫ x : X, k (2 * ‖x.val 0‖) ∂Measure.unitSphereProbability V := by
  have hy := mem_sphere_zero_iff_norm.mp y.prop
  obtain ⟨v, hv, he⟩ := exists_hopfCoords y.val hy
  obtain ⟨w, hw, hw'⟩ := exists_hopfCoords (-y.val) ((norm_neg _).trans hy)
  let a : V →ₗᵢ[ℝ] V := {
    toLinearMap := (!![v 1, -v 0; w 1, -w 0]).toEuclideanLin.restrictScalars ℝ
    norm_map' := norm_antipodal hv hw (by rw [he, hw']) }
  let e := a.toLinearIsometryEquiv rfl
  have hp : MeasurePreserving e.unitSphereMap (Measure.unitSphereProbability V)
      (Measure.unitSphereProbability V) := e.measurePreserving_unitSphereMap.smul_measure _
  have hi : Continuous (fun x : X => k (2 * ‖x.val 0‖)) :=
    hk.comp (continuous_const.mul (((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).norm))
  have hm := integral_map hp.aemeasurable hi.aestronglyMeasurable
  rw [hp.map_eq] at hm
  refine (integral_congr_ae (ae_of_all _ fun x => congrArg k ?_)).trans hm.symm
  change dist (f x).val y.val = 2 * ‖e x.val 0‖
  rw [hf, ← he]
  have hd := dist_hopfCoords_sq (mem_sphere_zero_iff_norm.mp x.prop) hv
  have hc : e x.val 0 = x.val 0 * v 1 - x.val 1 * v 0 := by
    change (!![v 1, -v 0; w 1, -w 0]).toEuclideanLin x.val 0 = _
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ← sub_eq_add_neg,
      mul_comm (v 1), mul_comm (v 0)]
  rw [hc]
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg zero_le_two (norm_nonneg _))).mp
  linarith only [hd]

/-- The quadratic Hopf map from the unit sphere of a two-dimensional
real or complex inner product space preserves normalized spherical volume. -/
theorem measurePreserving_hopfCoords {f : X → Z} (hf : ∀ x, (f x).val = hopfCoords x.val) :
    MeasurePreserving f (Measure.unitSphereProbability V) (Measure.unitSphereProbability E) := by
  have hc : Continuous f := continuous_induced_rng.mpr (by
    change Continuous (fun x : X => (f x).val)
    simp_rw [hf]
    exact (continuous_hopfCoords K).comp continuous_subtype_val)
  refine ⟨hc.measurable, ?_⟩
  have : IsProbabilityMeasure ((Measure.unitSphereProbability V).map f) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr inferInstance
  apply Measure.eq_of_radial_integral_const Measure.transitive_unitSphereProbability
  intro k hk y z
  have h (w : Z) : Continuous (fun x : Z => k (dist x w)) :=
    hk.comp (continuous_id.dist continuous_const)
  rw [integral_map hc.measurable.aemeasurable (h y).aestronglyMeasurable,
    integral_map hc.measurable.aemeasurable (h z).aestronglyMeasurable,
    radial_hopfCoords hf k hk y, radial_hopfCoords hf k hk z]

end EuclideanGeometry
