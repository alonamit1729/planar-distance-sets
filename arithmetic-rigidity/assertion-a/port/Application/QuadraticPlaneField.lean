module

public import Application.SectionFactors
public import Application.OffsetParallelogram
public import Application.OffsetInvariance
public import Reusable.Analysis.QuadraticSpace
import Reusable.MeasureTheory.HermitianVersion

/-!
# Removing the exceptional fibres in the rigidity argument

Recover one common quadratic representative by shifted polarization,
then use continuity to get exact translation invariance in every direction.
-/

public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 780000
open Function MeasureTheory Matrix RCLike Metric Filter Topology
open scoped ComplexOrder ENNReal
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "σ" => (uniformDirections K : Measure Z)
local notation "S" => hopfSection K
local notation "β" => Module.finrank ℝ K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Every measurable, almost surely positive definite matrix field with
the a.e. scalar identity in (3.13) has a positive semidefinite polynomial
version satisfying the fibre relation everywhere. -/
theorem quadratic_plane_field {B : (Y) → Mat} (hm : Measurable B)
    (hp : ∀ᵐ y ∂(volume : Measure Y), (B y).PosDef)
    {γ : Measure (Z × V)}
    (h : ∀ᵐ y ∂(volume : Measure Y), ∀ᵐ u ∂σ,
      re (star (S u).val.ofLp ⬝ᵥ (B y *ᵥ (S u).val.ofLp)) =
      labelValue γ y u ^ (-((2 * β : ℕ) : ℝ)⁻¹)) :
    ∃ C : (Y) → Mat, B =ᵐ[(volume : Measure Y)] C ∧ Continuous C ∧
      (∀ i j, (fun y => re (C y i j)) ∈ quadraticAffine (Y) ∧
        (fun y => im (C y i j)) ∈ quadraticAffine (Y)) ∧
      (∀ y, (C y).PosSemidef) ∧
      ∀ (u : V) (y : Y) (a b : K),
        re (star u.ofLp ⬝ᵥ (C (y + (a • u,b • u)) *ᵥ u.ofLp)) =
          re (star u.ofLp ⬝ᵥ (C y *ᵥ u.ofLp)) := by
  have hf := offset_factors_of_labelValue hm h
  have hq := ae_quadratic_offset_form hm hf
  have hv : ∀ᵐ u ∂(volume : Measure V), ∃ f ∈ quadraticAffine (Y),
      ∀ᵐ y ∂(volume : Measure Y), (B y).realForm u.ofLp = f y := by
    filter_upwards [hq] with u hu
    obtain ⟨D,l,b,hD,he⟩ := hu
    exact ⟨fun y => b + l y + D y y, ⟨D,l,b,hD,fun _ => rfl⟩,he⟩
  obtain ⟨C,he,hC⟩ := Matrix.exists_version_of_ae_realForm
    (quadraticAffine (Y)) (hp.mono fun _ hy => hy.isHermitian) hv
  have hc : Continuous C := by
    apply continuous_matrix
    intro i j
    have hr := continuous_of_mem_quadraticAffine (hC i j).1
    have hi := continuous_of_mem_quadraticAffine (hC i j).2
    exact ((RCLike.continuous_ofReal.comp hr).add
      ((RCLike.continuous_ofReal.comp hi).mul continuous_const)).congr
        fun y => RCLike.re_add_im (C y i j)
  refine ⟨C,he,hc,hC,?_,offset_invariant_of_ae_factors hc he hf⟩
  have hd : Dense {y | (C y).PosSemidef} := by
    apply Measure.dense_of_ae (μ := (volume : Measure Y))
    filter_upwards [hp,he] with y hy hye
    exact hye ▸ hy.posSemidef
  have hs : IsClosed {y | (C y).PosSemidef} :=
    isClosed_setOfPred_posSemidef.preimage hc
  intro y
  exact (hs.closure_eq ▸ hd y : y ∈ {y | (C y).PosSemidef})

end PriceEntropy
