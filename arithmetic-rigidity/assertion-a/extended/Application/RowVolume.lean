module

public import Application.RowNondegenerate
public import Application.RowShear
import Application.AngularSingleton
import Reusable.MeasureTheory.ShearClass
import Reusable.MeasureTheory.TranslationClass
import Reusable.MeasureTheory.DifferenceTranslations

/-!
# Equivalence of typical offset laws to Lebesgue measure

Use the projective action to add any constant to the ratio of the two
row coefficients. Only nonsingularity of this action is needed. Thus
we avoid computing a density for this scalar and lifting exceptional
sets through a coordinate chart.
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

private theorem shift_ratio {u v : Z} (huv : u ≠ v) (c : K) :
    ∃ A : Z → Z, QuasiMeasurePreserving A σ σ ∧
      ∀ᵐ w ∂σ, rowS u v (A w) / rowT u v (A w) = rowS u v w / rowT u v w + c := by
  obtain ⟨L,hL,he⟩ := exists_row_shear huv c
  have := nullSingletonClass_uniformDirections K
  refine ⟨projectiveChange hL, ⟨?_,?_⟩,?_⟩
  · exact (measurable_projectiveChange (L := fun _ => L) (fun _ => hL) measurable_const measurable_id).aemeasurable
  · rw [map_projectiveChange]
    exact withDensity_absolutelyContinuous _ _
  · exact (measure_eq_zero_iff_ae_notMem.mp (measure_singleton u)).mono fun w hw => he w hw

private theorem shear_action {u v : Z} (huv : u ≠ v) (w : Z)
    (ν : Measure Y) :
    let F := fun p : Y => (p.1, rowS u v w • p.1 + rowT u v w • p.2)
    Measurable F ∧ (twoRowLaw ν u v).map F = twoRowLaw ν u w := by
  intro F
  have hf : Measurable F := by unfold F; fun_prop
  have hm (z : Z) : Measurable (fun y : Y => planeRow (z,y)) :=
    (measurable_planeRow K).comp measurable_prodMk_left
  refine ⟨hf,?_⟩
  unfold twoRowLaw
  rw [Measure.map_map hf ((hm u).prodMk (hm v))]
  apply congrArg (fun f => ν.map f)
  funext y
  exact Prod.ext rfl (planeRow_eq huv w y).symm

/-- For almost every fixed direction, the unweighted law of the offset
is equivalent to Lebesgue measure. The form can be random given the point. -/
theorem ae_rowLaw_volume {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ)
    (hn : ∀ a : V, a ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂ν, columnOperator y a = z) :
    ∀ᵐ v ∂σ, rowLaw ν v ≪ volume ∧ (volume : Measure V) ≪ rowLaw ν v := by
  obtain ⟨u,hu⟩ := (Measure.ae_ae_of_ae_prod
    ((ae_distinct_pair K).and (ae_twoRowLaw_equiv hν hi))).exists
  have hp (w : Z) := rowLaw_prob ν w
  filter_upwards [hu] with v hv
  have huv : u ≠ v := hv.1
  apply Measure.absolutelyContinuous_addHaar_of_map_add_left
  apply Measure.map_add_left_ac_of_differences (r := fun w => rowS u v w / rowT u v w)
    (rowLaw_span hν hi hn u) (shift_ratio huv)
  apply Measure.ae_ac_smul_sub_of_shear (measurable_rowS u v) (measurable_rowT u v)
  filter_upwards [hu] with w hw
  obtain ⟨hF,he⟩ := shear_action huv w ν
  refine ⟨rowT_ne huv (Ne.symm hw.1),rowLaw ν w,hp w,?_,?_⟩
  · have e := hv.2.2.map hF
    rw [he] at e
    exact e.trans hw.2.1
  · have e := hv.2.1.map hF
    rw [he] at e
    exact hw.2.2.trans e

end PriceEntropy
