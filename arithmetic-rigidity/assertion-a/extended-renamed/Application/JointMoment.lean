module

public import Application.FormMoment
public import Application.LabelVolume
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Application.LabelReference
import Reusable.MeasureTheory.RecoverWeight

/-!
# Joint measure identity underlying (3.12)

The two copies of the graph density and the random-form moment give
identical measures on directions and points. This statement precedes
disintegration with respect to the point. The chord weight is removed
only after proving that both unweighted source measures miss the diagonal.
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
local notation "T" => (Y) × PlaneForm K
local notation "U" => (Z × Z) × (Y)
local notation "σ" => (uniformDirections K : Measure Z)
local notation "R" => (Measure.prod σ (volume : Measure V))
local notation "Λ" => (Measure.prod (Measure.prod σ σ) (volume : Measure Y))

/-- Product of the graph densities evaluated at the rows of the point. -/
noncomputable def labelMoment (γ : Measure (Z × V)) (p : U) : ENNReal :=
  γ.rnDeriv R (uniformLabels p).1 * γ.rnDeriv R (uniformLabels p).2

theorem measurable_labelMoment (γ : Measure (Z × V)) : Measurable (labelMoment γ) :=
  ((γ.measurable_rnDeriv R).comp (measurable_uniformLabels K).fst).mul
    ((γ.measurable_rnDeriv R).comp (measurable_uniformLabels K).snd)

private theorem recover_product {γ : Measure (Z × V)} [IsProbabilityMeasure γ]
    (hg : γ ≪ R) :
    ((γ.prod γ).map undoLabels).withDensity chordFactor⁻¹ =
      (Λ).withDensity (labelMoment γ) := by
  let d := fun z : (Z × V) × (Z × V) => γ.rnDeriv R z.1 * γ.rnDeriv R z.2
  have hd : Measurable d := ((γ.measurable_rnDeriv R).comp measurable_fst).mul
    ((γ.measurable_rnDeriv R).comp measurable_snd)
  have hu := measurable_uniformLabels K
  have h₀ : ((Λ).withDensity chordFactor).map uniformLabels = (R).prod R :=
    uniformLabels_reference K
  have he : (((Λ).withDensity (labelMoment γ)).withDensity chordFactor).map uniformLabels =
      γ.prod γ := by
    rw [← withDensity_mul _ (measurable_labelMoment γ) (measurable_chordFactor K), mul_comm,
      withDensity_mul _ (measurable_chordFactor K) (measurable_labelMoment γ)]
    change (((Λ).withDensity chordFactor).withDensity (d ∘ uniformLabels)).map uniformLabels = _
    rw [Measure.map_withDensity_comp _ hu hd, h₀]
    have e := prod_withDensity (μ := R) (ν := R) (γ.measurable_rnDeriv R)
      (γ.measurable_rnDeriv R)
    rw [γ.withDensity_rnDeriv_eq _ hg] at e
    exact e.symm
  have hne : ∀ᵐ p ∂(Λ).withDensity (labelMoment γ), p.1.1 ≠ p.1.2 :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (Measure.quasiMeasurePreserving_fst.ae (ae_distinct_pair K))
  have hm := Measure.map_recover_withDensity_inv hu (measurable_undoLabels K)
    measurable_id (measurable_chordFactor K)
    (hne.mono fun p hp => undoLabels_uniformLabels p hp)
    (hne.mono fun p hp => chordFactor_ne p hp)
  rw [Function.comp_id, he, Measure.map_id] at hm
  exact hm

/-- The joint measure version of (3.12), before disintegration. Neither
side needs to have finite mass after the common weight is removed. -/
theorem joint_moment_identity {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ)
    (hn : ∀ a : V, a ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂ν, columnOperator y a = z) :
    (Λ).withDensity (labelMoment γ) =
      ((P.prod ((σ).prod σ)).withDensity formMoment).map forgetForm := by
  rw [← recover_product (label_volume_equiv hν hi hn).1, ← hi, recover_planeDraw]

end PriceEntropy
