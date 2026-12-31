module

public import Application.IdentifyPlaneLaw
public import Application.LiftOffsetFactors

/-!
# Passing from the scalar sections to offset dependence

Keep the form in (3.13) itself. The direction vector is now the
tangent, so the offset is bilinear without conjugation.
-/

public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 780000
open MeasureTheory Matrix RCLike Metric Filter Topology
open scoped ComplexOrder ENNReal
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "σ" => (uniformDirections K : Measure Z)
local notation "R" => (Measure.prod σ (volume : Measure V))
local notation "S" => hopfSection K
local notation "β" => Module.finrank ℝ K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- The section identity of (3.13) implies offset dependence for
Lebesgue-almost every tangent vector. -/
theorem offset_factors_of_labelValue {B : (Y) → Mat} (hm : Measurable B)
    {γ : Measure (Z × V)}
    (h : ∀ᵐ y ∂(volume : Measure Y), ∀ᵐ u ∂σ,
      re (star (S u).val.ofLp ⬝ᵥ (B y *ᵥ (S u).val.ofLp)) =
      labelValue γ y u ^ (-((2 * β : ℕ) : ℝ)⁻¹)) :
    ∀ᵐ u ∂(volume : Measure V), ∃ f : V → ℝ, ∀ᵐ y ∂(volume : Measure Y),
      re (star u.ofLp ⬝ᵥ (B y *ᵥ u.ofLp)) = f (offset u y) := by
  have hv : Continuous (fun t : V × Mat => t.1.ofLp) :=
    (PiLp.continuous_ofLp 2 _).comp continuous_fst
  have hc : Continuous (fun t : V × Mat =>
      re (star t.1.ofLp ⬝ᵥ (t.2 *ᵥ t.1.ofLp))) :=
    RCLike.continuous_re.comp (hv.star.dotProduct (continuous_snd.matrix_mulVec hv))
  have hu : Measurable (fun p : (Y) × Z => (S p.2).val) :=
    measurable_subtype_coe.comp ((measurable_hopfSection K).comp measurable_snd)
  have hs := hc.measurable.comp (hu.prodMk (hm.comp measurable_fst))
  have hp : Measurable (fun p : (Y) × Z => (p.2, planeRow (p.2,p.1))) :=
    measurable_snd.prodMk ((measurable_planeRow K).comp measurable_swap)
  have hg : Measurable (fun p : (Y) × Z =>
      labelValue γ p.1 p.2 ^ (-((2 * β : ℕ) : ℝ)⁻¹)) :=
    ((γ.measurable_rnDeriv R).comp hp).ennreal_toReal.pow_const _
  have h' := (Measure.ae_ae_comm (μ := (volume : Measure Y)) (ν := σ)
    (p := fun y u => re (star (S u).val.ofLp ⬝ᵥ (B y *ᵥ (S u).val.ofLp)) =
      labelValue γ y u ^ (-((2 * β : ℕ) : ℝ)⁻¹)) (measurableSet_eq_fun hs hg)).mp h
  apply ae_offset_factors_of_section
  filter_upwards [h'] with u hu'
  exact ⟨fun z => (γ.rnDeriv R (u,z)).toReal ^ (-((2 * β : ℕ) : ℝ)⁻¹), hu'⟩

end PriceEntropy
