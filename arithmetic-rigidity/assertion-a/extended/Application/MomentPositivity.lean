module

public import Application.JointMoment
import Application.OffsetEndpoint
import Reusable.MeasureTheory.JointAbsoluteContinuity

/-!
# Real graph densities in (3.12)

Each fixed-direction row is a coordinate projection after a volume-preserving
change of variables. This lets us pull the good set of a Radon–Nikodym
derivative back to independent point and direction draws, with the point
quantifier outermost. No statement on individual prescribed rows is needed.
-/

@[expose] public section

set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

open MeasureTheory Metric
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "σ" => (uniformDirections K : Measure Z)
local notation "R" => (Measure.prod σ (volume : Measure V))

private theorem planeRow_map_ac {ν : Measure Y} (hν : ν ≪ volume) (u : Z) :
    ν.map (fun y => planeRow (u,y)) ≪ (volume : Measure V) := by
  borelize K
  let w := (hopfSection K u).val
  have hw : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp (hopfSection K u).prop
  have hc := measurePreserving_offsetChart hw
  have hm := (continuous_offset w).measurable
  have he : offset w ∘ offsetChart w = Prod.fst :=
    funext fun y => offset_offsetChart hw y.1 y.2
  refine (hν.map hm).trans ?_
  rw [← hc.map_eq, Measure.map_map hm hc.measurable, he]
  exact Measure.quasiMeasurePreserving_fst.absolutelyContinuous

/-- Almost every point sees a finite, strictly positive graph density
for almost every direction. Only domination of the reference by the
label measure is needed on the graph side. -/
theorem ae_label_rn_pos_finite {ν : Measure Y} [IsProbabilityMeasure ν]
    {γ : Measure (Z × V)} [IsProbabilityMeasure γ] (hν : ν ≪ volume) (hγ' : R ≪ γ) :
    ∀ᵐ y ∂ν, ∀ᵐ u ∂σ, 0 < γ.rnDeriv R (u, planeRow (u,y)) ∧
      γ.rnDeriv R (u, planeRow (u,y)) < ⊤ := by
  have hs : Measurable (fun q : Z × V => q.2) := measurable_snd
  have hac := Measure.joint_absolutelyContinuous_of_ae_map (ν := ν) (ρ := volume)
    (μ := σ) (measurable_planeRow K) hs (by
      filter_upwards with u
      rw [Measure.map_id']
      exact planeRow_map_ac hν u)
  rw [Measure.map_id'] at hac
  have h := (Measure.rnDeriv_pos' hγ').and (γ.rnDeriv_lt_top R)
  have ha := ae_of_ae_map (measurable_fst.prodMk (measurable_planeRow K)).aemeasurable
    (h.filter_mono hac.ae_le)
  exact Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae ha)

/-- Real version of the graph density evaluated at the given point and direction. -/
noncomputable def labelValue (γ : Measure (Z × V)) (y : Y) (u : Z) : ℝ :=
  (γ.rnDeriv R (u, planeRow (u,y))).toReal

/-- The direction dependence is measurable even at exceptional points. -/
theorem measurable_labelValue (γ : Measure (Z × V)) (y : Y) :
    Measurable (labelValue γ y) := by
  have hm : Measurable (fun u : Z => (u, planeRow (u,y))) :=
    measurable_id.prodMk ((measurable_planeRow K).comp measurable_prodMk_right)
  exact ((γ.measurable_rnDeriv R).comp hm).ennreal_toReal

/-- On finite rows the extended product is the embedding of the real product. -/
theorem labelMoment_eq_of_lt_top (γ : Measure (Z × V)) (y : Y) (u v : Z)
    (hu : γ.rnDeriv R (u, planeRow (u,y)) < ⊤)
    (hv : γ.rnDeriv R (v, planeRow (v,y)) < ⊤) :
    labelMoment γ ((u,v),y) = ENNReal.ofReal (labelValue γ y u * labelValue γ y v) := by
  rw [labelValue, labelValue, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal hu.ne, ENNReal.ofReal_toReal hv.ne]
  rfl

end PriceEntropy
