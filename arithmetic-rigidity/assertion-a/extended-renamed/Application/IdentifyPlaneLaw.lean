module

public import Application.PointVolume
public import Application.DisintegrateMoment
public import Application.SectionForms
public import Application.ConditionalKernel
import Mathlib.Probability.Kernel.Disintegration.StandardBorel

/-!
# Identification of the conditional matrix and point density

Construct the conditional distribution from the actual joint law.
Conclude that this law is supported on a measurable graph and that
the transformed matrix field has the prescribed scalar sections.
-/

public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 780000
open MeasureTheory ProbabilityTheory Matrix RCLike Metric Filter Topology
open scoped ComplexOrder ENNReal
namespace PriceEntropy
variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "Y" => V × V
local notation "T" => (Y) × PlaneForm K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "R" => (Measure.prod σ (volume : Measure V))
local notation "Λ" => (Measure.prod (Measure.prod σ σ) (volume : Measure Y))
local notation "S" => hopfSection K
local notation "β" => Module.finrank ℝ K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

/-- Formula (3.13) for the joint law behind (3.11). The matrix in that
law is almost surely a function of the point. The scalar and determinant
conclusions hold relative to Lebesgue measure. -/
theorem identify_plane_law {P : Measure T} [IsProbabilityMeasure P]
    {ν : Measure Y} [IsProbabilityMeasure ν]
    {γ : Measure (Z × V)} [IsProbabilityMeasure γ]
    (hP : P.map Prod.fst = ν) (hν : ν ≪ volume) (hv : (volume : Measure Y) ≪ ν)
    (hg : R ≪ γ) (he : (Λ).withDensity (labelMoment γ) =
      ((P.prod ((σ).prod σ)).withDensity formMoment).map forgetForm) :
    ∃ A B : (Y) → Mat, Measurable A ∧ Measurable B ∧
      (∀ᵐ p ∂P, Matrix.of p.2.val = A p.1) ∧
      ∀ᵐ y ∂(volume : Measure Y),
        (A y).PosDef ∧ (A y).det = 1 ∧ (B y).PosDef ∧
        B y = (↑((((β : ℝ) + 1) * pointDensity ν y) ^
          (-((4 * β : ℕ) : ℝ)⁻¹)) : K) • A y ∧
        (∀ᵐ u ∂σ, re (star (S u).val.ofLp ⬝ᵥ (B y *ᵥ (S u).val.ofLp)) =
          labelValue γ y u ^ (-((2 * β : ℕ) : ℝ)⁻¹)) ∧
        pointDensity ν y = ((β : ℝ) + 1)⁻¹ * (re (B y).det ^ (2 * β))⁻¹ := by
  have := standardBorelSpace_planeForm K
  have := nonempty_planeForm K
  let κ := P.condKernel
  have hκ : ν ⊗ₘ κ = P := by
    rw [← hP]
    exact P.disintegrate κ
  have hem := embedding_planeForm K
  let η := κ.map (fun G => Matrix.of G.val)
  have : IsMarkovKernel η := Kernel.IsMarkovKernel.map κ hem.measurable
  have hh : ∀ᵐ y ∂(volume : Measure Y), ∀ᵐ H ∂η y, H.PosDef ∧ H.det = 1 := by
    filter_upwards with y
    rw [show η y = (κ y).map (fun G => Matrix.of G.val) from
      Kernel.map_apply κ hem.measurable y, hem.ae_map_iff]
    exact Eventually.of_forall fun G => G.prop
  have hm := conditional_moment_identity κ hν hv hg (by rw [hκ]; exact he)
  simp only [gramJacSq_eq_dotProduct] at hm
  have hp : ∀ᵐ y ∂(volume : Measure Y), ∀ᵐ u ∂σ, 0 < labelValue γ y u := by
    filter_upwards [hv.ae_le (ae_label_rn_pos_finite hν hg)] with y hy
    exact hy.mono fun _ hu => ENNReal.toReal_pos_iff.mpr hu
  have hf : ∀ᵐ y ∂(volume : Measure Y), 0 < pointDensity ν y := by
    filter_upwards [Measure.rnDeriv_pos' hv, ν.rnDeriv_lt_top volume] with y hy h
    exact ENNReal.toReal_pos_iff.mpr ⟨hy,h⟩
  have := uniformDirections_openPos K
  obtain ⟨A,B,hA,hB,hdir⟩ := conditional_kernel_of_pair_density
    (μ := σ) (ν := (volume : Measure Y)) (d := fun u => (S u).val.ofLp)
    (F := pointDensity ν) (p := labelValue γ) η hh
    continuous_section_form section_ne_zero section_span
    (Eventually.of_forall (measurable_labelValue γ)) hp
    (ν.measurable_rnDeriv volume).ennreal_toReal hf hm
  refine ⟨A,B,hA,hB,?_,?_⟩
  · have hset : MeasurableSet {p : T | Matrix.of p.2.val = A p.1} := by
      have hsm := (Matrix.ofMeasurableEquiv (Fin 2) (Fin 2) K).symm.measurable
      change MeasurableSet {p : T | p.2.val = Matrix.of.symm (A p.1)}
      exact measurableSet_eq_fun measurable_snd.subtype_val (hsm.comp (hA.comp measurable_fst))
    rw [← hκ, Measure.ae_compProd_iff hset]
    filter_upwards [hν.ae_le hdir] with y hy
    have hmap : (κ y).map (fun G => Matrix.of G.val) = Measure.dirac (A y) :=
      (Kernel.map_apply κ hem.measurable y).symm.trans hy.2.2.1
    have h : ∀ᵐ H ∂(κ y).map (fun G => Matrix.of G.val), H = A y := by
      rw [hmap]
      exact ae_eq_dirac id
    exact hem.ae_map_iff.mp h
  · filter_upwards [hdir] with y hy
    exact ⟨hy.1,hy.2.1,hy.2.2.2⟩

end PriceEntropy
