module

public import Application.PlaneEquivalence
import Reusable.MeasureTheory.TaggedFibers

/-!
# Product measure classes for a typical pair of rows

Condition on both directions simultaneously, keeping the law of the
point fixed. The actual marginal pushforwards can stand in for the
conditional single laws in all statements about null sets.
-/

@[expose] public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 450000

open MeasureTheory Metric
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "T" => (Y) × PlaneForm K
local notation "σ" => (uniformDirections K : Measure Z)

/-- Law of a single row under the bare point law. -/
noncomputable def rowLaw (ν : Measure Y) (u : Z) : Measure V :=
  ν.map (fun y => planeRow (u,y))

/-- Law of two rows evaluated at the same point. -/
noncomputable def twoRowLaw (ν : Measure Y) (u v : Z) : Measure Y :=
  ν.map (fun y => (planeRow (u,y),planeRow (v,y)))

/-- A single exceptional set of direction pairs works for all Borel sets
of pairs of offsets, in both absolute continuity directions. -/
theorem ae_twoRowLaw_equiv {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν] {γ : Measure (Z × V)}
    [IsProbabilityMeasure γ] (hν : P.map Prod.fst = ν)
    (hi : (planeDraw P).map planeLabels = γ.prod γ) :
    ∀ᵐ p ∂((σ).prod σ),
      twoRowLaw ν p.1 p.2 ≪ (rowLaw ν p.1).prod (rowLaw ν p.2) ∧
      (rowLaw ν p.1).prod (rowLaw ν p.2) ≪ twoRowLaw ν p.1 p.2 := by
  obtain ⟨h₁,h₂⟩ := uniformLabels_equiv hν hi
  exact Measure.ae_tagged_pair_equiv (measurable_planeRow K) h₁ h₂

end PriceEntropy
