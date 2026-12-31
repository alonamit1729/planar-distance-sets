module

public import Application.ConditionalPlanes
public import Application.PositivePlaneDensity

/-!
# Removing the Hermitian weight in the first part of §3.5

For equivalence of measures one can discard the random form entirely,
before disintegrating over directions. This avoids choosing conditional
laws of Hermitian matrices for this step.
-/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000

open MeasureTheory Metric Matrix
open scoped ComplexOrder
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "T" => (Y) × PlaneForm K
local notation "S" => hopfSection K
local notation "σ" => (uniformDirections K : Measure Z)

/-- The finite positive weight of (3.11) away from the common null diagonal. -/
theorem formDensity_pos (G : PlaneForm K) {p : Z × Z} (hp : p.1 ≠ p.2) :
    0 < formDensity G p := by
  have hj (z : Z) : 0 < gramJacSq (Matrix.of G.val) z := by
    rw [gramJacSq_eq_dotProduct]
    apply inv_pos.mpr
    apply pow_pos
    apply G.prop.1.re_dotProduct_pos
    intro he
    have hz : (S z).val = 0 := WithLp.ofLp_injective 2 he
    have hu := mem_sphere_zero_iff_norm.mp (S z).prop
    simp [hz] at hu
  exact mul_pos (mul_pos (directionPairDensity_pos hp) (hj p.1)) (hj p.2)

/-- Equivalence before taking conditional measures. No upper or lower
uniform bounds on the eigenvalues of the positive form enter. -/
theorem planeDraw_equiv (P : Measure T) :
    planeDraw P ≪ P.prod ((σ).prod σ) ∧ P.prod ((σ).prod σ) ≪ planeDraw P := by
  refine ⟨withDensity_absolutelyContinuous _ _,
    withDensity_absolutelyContinuous' (measurable_formDensity K).aemeasurable ?_⟩
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae
    (ae_distinct_pair K)] with p hp
  exact (ENNReal.ofReal_pos.mpr (formDensity_pos p.1.2 hp)).ne'

/-- The offset map in the order direction, point. -/
noncomputable def planeRow (p : Z × (Y)) : V := offset (S p.1).val p.2

theorem measurable_planeRow (K : Type*) [RCLike K] :
    Measurable (planeRow (K := K)) :=
  ((measurable_planeLabel K).comp measurable_swap).snd

/-- Two uniform directions evaluated at a common point. -/
noncomputable def uniformLabels (p : (Z × Z) × (Y)) : (Z × V) × (Z × V) :=
  ((p.1.1,planeRow (p.1.1,p.2)), (p.1.2,planeRow (p.1.2,p.2)))

theorem measurable_uniformLabels (K : Type*) [RCLike K] :
    Measurable (uniformLabels (K := K)) :=
  (measurable_fst.fst.prodMk ((measurable_planeRow K).comp
    (measurable_fst.fst.prodMk measurable_snd))).prodMk
  (measurable_fst.snd.prodMk ((measurable_planeRow K).comp
    (measurable_fst.snd.prodMk measurable_snd)))

private theorem uniformLabels_map (P : Measure T) [IsProbabilityMeasure P] :
    (P.prod ((σ).prod σ)).map planeLabels =
      (((σ).prod σ).prod (P.map Prod.fst)).map uniformLabels := by
  have h := Measure.map_prod_map ((σ).prod σ) P measurable_id measurable_fst
  rw [Measure.map_id, ← Measure.prod_swap (μ := P) (ν := (σ).prod σ)] at h
  rw [h, Measure.map_map (measurable_uniformLabels K) (measurable_id.prodMap measurable_fst),
    Measure.map_map ((measurable_uniformLabels K).comp (measurable_id.prodMap measurable_fst))
      measurable_swap]
  rfl

/-- The law obtained from independent uniform directions and the bare point
marginal is equivalent to a product of single labels. -/
theorem uniformLabels_equiv {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} {γ : Measure (Z × V)} (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ) :
    (((σ).prod σ).prod ν).map uniformLabels ≪ γ.prod γ ∧
      γ.prod γ ≪ (((σ).prod σ).prod ν).map uniformLabels := by
  rw [← hν, ← uniformLabels_map P, ← hi]
  exact ⟨(planeDraw_equiv P).2.map (measurable_planeLabels K),
    (planeDraw_equiv P).1.map (measurable_planeLabels K)⟩

end PriceEntropy
