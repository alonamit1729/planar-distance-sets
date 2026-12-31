module

public import Application.ProjectiveJacobian
public import Application.ProjectiveGram
public import Application.ProjectiveLabels
import Reusable.MeasureTheory.FiberDensityMap

/-!
# The conditional pair law of (3.11)

Only a point and a determinant-one positive form are retained.
Their joint law need not be a product. Weights are transported before
reading offsets, so the common dependence on the point is preserved.
-/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000
open MeasureTheory Metric Matrix EuclideanGeometry
open scoped ComplexOrder
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "S" => hopfSection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "β" => Module.finrank ℝ K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

local notation "Y" => V × V

/-- The Hermitian parameter of (3.11), with the entrywise Borel structure. -/
abbrev PlaneForm (K : Type*) [RCLike K] :=
  {a : Fin 2 → Fin 2 → K // (Matrix.of a).PosDef ∧ (Matrix.of a).det = 1}

local notation "T" => (Y) × PlaneForm K

/-- Density in (3.11), relative to independent uniform projective directions. -/
noncomputable def formDensity (G : PlaneForm K) (p : Z × Z) : ℝ :=
  directionPairDensity p * gramJacSq (Matrix.of G.val) p.1 * gramJacSq (Matrix.of G.val) p.2

variable (K) in
theorem measurable_formDensity :
    Measurable (fun p : (T) × Z × Z => ENNReal.ofReal (formDensity p.1.2 p.2)) := by
  have hm : Measurable (fun p : (T) × Z × Z => Matrix.of.symm (Matrix.of p.1.2.val)) := by
    simp only [Equiv.symm_apply_apply]
    exact measurable_fst.snd.subtype_val
  exact ((((continuous_directionPairDensity K).measurable.comp measurable_snd).mul
    (measurable_gramJacSq (G := fun p : (T) × Z × Z => Matrix.of p.1.2.val) hm measurable_snd.fst)).mul
    (measurable_gramJacSq (G := fun p : (T) × Z × Z => Matrix.of p.1.2.val) hm measurable_snd.snd)).ennreal_ofReal

/-- Conditional drawing in (3.11) expressed by a joint measure. -/
noncomputable def planeDraw (P : Measure T) : Measure ((T) × Z × Z) :=
  (P.prod ((σ).prod σ)).withDensity
    (fun p => ENNReal.ofReal (formDensity p.1.2 p.2))

/-- The two labels use a common point. -/
noncomputable def planeLabels (p : (T) × Z × Z) : (Z × V) × (Z × V) :=
  (planeLabel (p.1.1,p.2.1),planeLabel (p.1.1,p.2.2))

variable (K) in
theorem measurable_planeLabels :
    Measurable (planeLabels (K := K)) :=
  ((measurable_planeLabel K).comp (measurable_fst.fst.prodMk measurable_snd.fst)).prodMk
    ((measurable_planeLabel K).comp (measurable_fst.fst.prodMk measurable_snd.snd))

namespace BlockLaw
local notation "Base" => RadialBase K

/-- Retain only the normalized point and the Gram matrix of the inverse action. -/
noncomputable def RadialBase.state (u : Base) : T :=
  (u.recover.2, ⟨Matrix.of.symm ((u.sl⁻¹)ᴴ * u.sl⁻¹), by
    rw [Equiv.apply_symm_apply]
    exact ⟨gram_posDef (det_inv_one u.det_sl),gram_det (det_inv_one u.det_sl)⟩⟩)

theorem RadialBase.measurable_state (K : Type*) [RCLike K] :
    Measurable (RadialBase.state (K := K)) := by
  have hm := measurable_sl_inv (L := RadialBase.sl) (fun u => u.det_sl)
    (RadialBase.measurable_sl K)
  have hg := measurable_gram hm
  exact (RadialBase.measurable_recover K).snd.prodMk hg.subtype_mk

theorem RadialBase.formDensity_state (u : Base) (p : Z × Z) :
    formDensity u.state.2 p = planeDensity u.sl⁻¹ p := by
  simp only [state,formDensity, Equiv.apply_symm_apply, gramJacSq_eq, planeDensity]

/-- The precise joint law of the point, Hermitian form and both output
directions. This formula also verifies normalization under the random base. -/
theorem RadialBase.planeDraw_eq (μ : Measure Base) :
    planeDraw (μ.map RadialBase.state) =
      ((μ.prod Π₂).map (fun p =>
        (p.1, Prod.map (projectiveChange p.1.det_sl)
          (projectiveChange p.1.det_sl) p.2))).map (Prod.map RadialBase.state id) := by
  have hs := RadialBase.measurable_state K
  have he := Measure.map_prod_map μ ((σ).prod σ) hs measurable_id
  rw [Measure.map_id] at he
  rw [map_projectiveChange_joint μ (fun u => u.det_sl) (RadialBase.measurable_sl K),
    planeDraw, he, ← Measure.map_withDensity_comp _ (hs.prodMap measurable_id)
      (measurable_formDensity K)]
  have eq :
      (fun p : (T) × Z × Z => ENNReal.ofReal (formDensity p.1.2 p.2)) ∘
          Prod.map (RadialBase.state (K := K)) id =
        (fun p : Base × Z × Z => ENNReal.ofReal (planeDensity p.1.sl⁻¹ p.2)) :=
    funext fun p => congrArg ENNReal.ofReal (p.1.formDensity_state p.2)
  rw [eq]

/-- Projecting away the directions recovers the original point-form
law. In particular the conditional weighting has unit mass almost surely. -/
theorem RadialBase.planeDraw_fst (μ : Measure Base) :
    (planeDraw (μ.map RadialBase.state)).map Prod.fst = μ.map RadialBase.state := by
  have hs := RadialBase.measurable_state K
  have ht := measurable_paired_projectiveChange K
  rw [RadialBase.planeDraw_eq, Measure.map_map measurable_fst (hs.prodMap measurable_id),
    Measure.map_map (measurable_fst.comp (hs.prodMap measurable_id)) ht]
  change (μ.prod Π₂).map (RadialBase.state ∘ Prod.fst) = _
  rw [← Measure.map_map hs measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]

theorem RadialBase.planeDraw_labels (μ : Measure Base) :
    (planeDraw (μ.map RadialBase.state)).map planeLabels =
      ((μ.prod Π₂).map (fun p =>
        (p.1, Prod.map (projectiveChange p.1.det_sl)
          (projectiveChange p.1.det_sl) p.2))).map projectiveLabels := by
  rw [RadialBase.planeDraw_eq, Measure.map_map (measurable_planeLabels K)
    ((RadialBase.measurable_state K).prodMap measurable_id)]
  rfl

end BlockLaw
end PriceEntropy
