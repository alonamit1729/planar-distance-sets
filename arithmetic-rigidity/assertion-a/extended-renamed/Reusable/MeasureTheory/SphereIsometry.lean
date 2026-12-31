module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection

/-!
# Orthogonal invariance of spherical measure

The statement concerns the sphere with its chordal distance and the
measure induced by cones over sets of directions.
-/

@[expose] public section

open MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

local notation "S" => sphere (0 : E) 1

namespace LinearIsometryEquiv

/-- The action of an orthogonal transformation on the unit sphere. -/
def unitSphereMap (e : E ≃ₗᵢ[ℝ] E) (x : S) : S :=
  ⟨e x, mem_sphere_zero_iff_norm.mpr ((e.norm_map x).trans (mem_sphere_zero_iff_norm.mp x.prop))⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- The restricted map preserves chordal distances. -/
theorem isometry_unitSphereMap (e : E ≃ₗᵢ[ℝ] E) : Isometry e.unitSphereMap :=
  Isometry.of_dist_eq fun x y => e.isometry.dist_eq x y

/-- Every orthogonal transformation preserves the angular measure
obtained from real volume. -/
theorem measurePreserving_unitSphereMap (e : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving e.unitSphereMap (volume : Measure E).toSphere
      (volume : Measure E).toSphere := by
  have hm := e.isometry_unitSphereMap.continuous.measurable
  refine ⟨hm,?_⟩
  ext s hs
  rw [Measure.map_apply hm hs,Measure.toSphere_apply' _ (hm hs),Measure.toSphere_apply' _ hs]
  congr 1
  rw [← e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding
    (Ioo (0:ℝ) 1 • (Subtype.val '' s))]
  congr 1
  ext z
  simp only [mem_smul,mem_image,mem_preimage]
  constructor
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,rfl⟩
    exact ⟨r,hr,e y,⟨e.unitSphereMap y,hy,rfl⟩,(_root_.map_smul e r (y:E)).symm⟩
  · rintro ⟨r,hr,_,⟨y,hy,rfl⟩,he⟩
    refine ⟨r,hr,e.symm y,⟨e.symm.unitSphereMap y,?_,rfl⟩,e.injective ?_⟩
    · have h : e.unitSphereMap (e.symm.unitSphereMap y) = y :=
        Subtype.ext (e.apply_symm_apply y)
      rwa [h]
    · rwa [_root_.map_smul,e.apply_symm_apply]

end LinearIsometryEquiv

namespace MeasureTheory.Measure

/-- Real spherical volume normalized to have mass one in positive dimension. -/
noncomputable def unitSphereProbability (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : Measure (sphere (0:E) 1) :=
  let σ := (volume : Measure E).toSphere
  (σ univ)⁻¹ • σ

instance [Nontrivial E] : IsProbabilityMeasure (unitSphereProbability E) where
  measure_univ := by
    unfold unitSphereProbability
    dsimp only
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (mt measure_univ_eq_zero.mp (toSphere_ne_zero _)) (measure_ne_top _ _)

/-- Reflections give transitivity through measure-preserving isometries
of the unit sphere. -/
theorem transitive_unitSphereProbability (x y : S) :
    ∃ e : S → S, Isometry e ∧ MeasurePreserving e (unitSphereProbability E)
      (unitSphereProbability E) ∧ e x = y := by
  let e := (ℝ ∙ ((x:E) - (y:E)))ᗮ.reflection
  refine ⟨e.unitSphereMap,e.isometry_unitSphereMap,?_,?_⟩
  · exact e.measurePreserving_unitSphereMap.smul_measure _
  · exact Subtype.ext (Submodule.reflection_sub ((mem_sphere_zero_iff_norm.mp x.prop).trans
      (mem_sphere_zero_iff_norm.mp y.prop).symm))

end MeasureTheory.Measure
