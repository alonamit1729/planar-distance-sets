module

public import Application.RowVolume
import Reusable.MeasureTheory.JointAbsoluteContinuity

/-!
# Equivalence of the single graph law to direction times volume

The unweighted single row and the graph marginal have the same null
sets by projection of the tagged pair law. To identify these null sets,
lift the two fiber comparisons to the common base of directions.
-/

public section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

open MeasureTheory Metric
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "T" => (Y) × PlaneForm K
local notation "σ" => (uniformDirections K : Measure Z)

/-- The unweighted graph label law has the same null sets as the
weighted graph marginal, even without any nondegeneracy assumption. -/
theorem uniformLabel_equiv {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ) :
    ((σ).prod ν).map (fun p => (p.1,planeRow p)) ≪ γ ∧
    γ ≪ ((σ).prod ν).map (fun p => (p.1,planeRow p)) := by
  obtain ⟨h₁,h₂⟩ := uniformLabels_equiv hν hi
  have hm := measurable_fst.prodMk (measurable_planeRow K)
  have hp := (measurePreserving_fst (μ := σ) (ν := σ)).prod (MeasurePreserving.id ν)
  have he : ((((σ).prod σ).prod ν).map uniformLabels).map Prod.fst =
      ((σ).prod ν).map (fun p => (p.1,planeRow p)) := by
    rw [Measure.map_map measurable_fst (measurable_uniformLabels K)]
    exact (Measure.map_map hm hp.measurable).symm.trans
      (congrArg (Measure.map (fun p => (p.1,planeRow p))) hp.map_eq)
  have e₁ := h₁.map measurable_fst
  have e₂ := h₂.map measurable_fst
  rw [he, Measure.map_fst_prod, measure_univ, one_smul] at e₁ e₂
  exact ⟨e₁,e₂⟩

/-- The graph marginal is equivalent to the product of the uniform
direction measure and volume on the offset space. -/
theorem label_volume_equiv {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ)
    (hn : ∀ a : V, a ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂ν, columnOperator y a = z) :
    γ ≪ (σ).prod (volume : Measure V) ∧ (σ).prod (volume : Measure V) ≪ γ := by
  obtain ⟨h₁,h₂⟩ := uniformLabel_equiv hν hi
  have he := ae_rowLaw_volume hν hi hn
  have hs : Measurable (fun q : Z × V => q.2) := measurable_snd
  have hA := Measure.joint_absolutelyContinuous_of_ae_map (ν := ν) (ρ := volume)
    (μ := σ) (measurable_planeRow K) hs (by
      filter_upwards [he] with z hz
      rw [Measure.map_id']
      exact hz.1)
  have hB := Measure.joint_absolutelyContinuous_of_ae_map (ν := volume) (ρ := ν)
    (μ := σ) hs (measurable_planeRow K) (by
      filter_upwards [he] with z hz
      rw [Measure.map_id']
      exact hz.2)
  rw [Measure.map_id'] at hA hB
  exact ⟨h₂.trans hA, hB.trans h₁⟩

/-- Pull back any almost-everywhere property of a volume-typical graph
to uniform directions paired independently with the bare point. -/
theorem ae_planeRow_of_ae_volume {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ)
    (hn : ∀ a : V, a ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂ν, columnOperator y a = z)
    {F : Z × V → Prop} (h : ∀ᵐ p ∂(σ).prod (volume : Measure V), F p) :
    ∀ᵐ p ∂(σ).prod ν, F (p.1,planeRow p) := by
  have hac := (uniformLabel_equiv hν hi).1.trans (label_volume_equiv hν hi hn).1
  exact ae_of_ae_map (measurable_fst.prodMk (measurable_planeRow K)).aemeasurable
    (h.filter_mono hac.ae_le)

end PriceEntropy
