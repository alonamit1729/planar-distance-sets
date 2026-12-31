module

public import Application.QuadraticPlaneField
import Application.DeterminantMinimum

/-!
# Structure of the normalized limit before completing the square

All distributional and regularity conclusions here start directly from
a near-equality array. No conditional kernel is an input.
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
local notation "T" => (Y) × PlaneForm K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "R" => (Measure.prod σ (volume : Measure V))
local notation "S" => hopfSection K
local notation "β" => Module.finrank ℝ K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K

namespace BlockLaw
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {d : ℕ → ℕ} {Q : ∀ n, BlockLaw K (ι n)}

/-- Normalized limit with a deterministic form, a polynomial version
of the rescaling in (3.13), exact fibre invariance for all directions,
and the inverse determinant density of the point law. -/
theorem NearEquality.quadratic_subsequence (h : NearEquality Q W d atTop) :
    ∃ (k : ℕ) (N : ∀ n : ℕ, (Q (n+k)).Normalization) (φ : ℕ → ℕ)
      (ν : ProbabilityMeasure Y) (P : ProbabilityMeasure T) (γ : ProbabilityMeasure (Z × V))
      (A C : (Y) → Mat),
      StrictMono φ ∧
      Tendsto (fun n => (Q (φ n+k)).pointLaw.map
        (affineColumns (N (φ n)).A (N (φ n)).R (N (φ n)).T)) atTop (𝓝 ν) ∧
      (P : Measure T).map Prod.fst = (ν : Measure Y) ∧
      (ν : Measure Y) ≪ volume ∧ (volume : Measure Y) ≪ (ν : Measure Y) ∧
      (planeDraw (P : Measure T)).map Prod.fst = (P : Measure T) ∧
      (planeDraw (P : Measure T)).map planeLabels = (γ : Measure (Z × V)).prod γ ∧
      (γ : Measure (Z × V)) ≪ R ∧ R ≪ (γ : Measure (Z × V)) ∧
      Measurable A ∧ (∀ᵐ p ∂(P : Measure T), Matrix.of p.2.val = A p.1) ∧
      Continuous C ∧ (∀ y, (C y).PosDef) ∧
      (∀ i j, (fun y => re (C y i j)) ∈ quadraticAffine (Y) ∧
        (fun y => im (C y i j)) ∈ quadraticAffine (Y)) ∧
      (∀ (u : V) (y : Y) (a b : K),
        re (star u.ofLp ⬝ᵥ (C (y + (a • u,b • u)) *ᵥ u.ofLp)) =
          re (star u.ofLp ⬝ᵥ (C y *ᵥ u.ofLp))) ∧
      (ν : Measure Y) = (volume : Measure Y).withDensity
        (fun y => ENNReal.ofReal (((β : ℝ) + 1)⁻¹ * (re (C y).det ^ (2 * β))⁻¹)) ∧
      ∀ᵐ y ∂(volume : Measure Y),
        (A y).PosDef ∧ (A y).det = 1 ∧
        C y = (↑((((β : ℝ) + 1) * pointDensity ν y) ^
          (-((4 * β : ℕ) : ℝ)⁻¹)) : K) • A y ∧
        ∀ᵐ u ∂σ, re (star (S u).val.ofLp ⬝ᵥ (C y *ᵥ (S u).val.ofLp)) =
          labelValue γ y u ^ (-((2 * β : ℕ) : ℝ)⁻¹) := by
  obtain ⟨k,N,φ,ν,P,γ,hφ,ht,hP,hν,hv,hdw,hi,hg,hg',he⟩ := h.volume_subsequence
  obtain ⟨A,B,hA,hB,ha,hb⟩ := identify_plane_law hP hν hv hg' he
  obtain ⟨C,heq,hc,hq,hps,hinv⟩ := quadratic_plane_field hB
    (hb.mono fun _ hy => hy.2.2.1) (γ := (γ : Measure (Z × V)))
    (hb.mono fun _ hy => hy.2.2.2.2.1)
  have hd : ∀ᵐ y ∂(volume : Measure Y), (C y).PosDef ∧
      pointDensity ν y = ((β : ℝ) + 1)⁻¹ * (re (C y).det ^ (2 * β))⁻¹ := by
    filter_upwards [hb,heq] with y hy hy'
    rw [← hy']
    exact ⟨hy.2.2.1,hy.2.2.2.2.2⟩
  refine ⟨k,N,φ,ν,P,γ,A,C,hφ,ht,hP,hν,hv,hdw,hi,hg,hg',hA,ha,hc,
    plane_field_posDef hν hc hq hps hd,hq,hinv,?_,?_⟩
  · refine ((ν : Measure Y).withDensity_rnDeriv_eq _ hν).symm.trans
      (withDensity_congr_ae ?_)
    filter_upwards [hd,(ν : Measure Y).rnDeriv_lt_top volume] with y hy hfin
    rw [← hy.2,pointDensity,ENNReal.ofReal_toReal hfin.ne]
  · filter_upwards [hb,heq] with y hy hy'
    rw [← hy']
    exact ⟨hy.1,hy.2.1,hy.2.2.2.1,hy.2.2.2.2.1⟩

end BlockLaw
end PriceEntropy
