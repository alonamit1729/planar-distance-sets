module

public import Application.ProjectiveNull
import Reusable.Analysis.ProjectiveIncidence
import Reusable.MeasureTheory.DiagonalBoundary

/-!
# No singular direction matrix in the joint limiting law, Price §3.4

The observed output directions are independent. The transformed inputs
are independent of the base with law (3.7), which need not be a product.
Actual unit lifts can retain arbitrary additional information.
-/

public section

open MeasureTheory EuclideanGeometry Metric Set

namespace PriceEntropy

variable {K T Ω : Type*} [RCLike K]
  [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [MeasurableSpace Ω]

local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

variable {P : Measure Ω} {μ : Measure T} {t : Ω → T}
  {z z' w w' : Ω → sphere (0 : EuclideanSpace K (Fin 2)) 1}
  {L : T → Matrix (Fin 2) (Fin 2) K}

/-- The input and output laws, homogeneous incidence, nonzero matrix
and centering rule out singularity, even with a diffuse distribution
of the image lines of singular matrices. -/
theorem projective_no_singular_mass
    {ν : Measure Z} [IsProbabilityMeasure ν]
    (hL : Continuous L) (ht : Measurable t)
    (hz : Measurable z) (hz' : Measurable z')
    (hw : Measurable w) (hw' : Measurable w')
    (hnz : ∀ᵐ x ∂P, L (t x) ≠ 0)
    (hin : P.map (fun x => (t x, H (z x), H (z' x))) = μ.prod Π₂)
    (hout : P.map (fun x => (H (w x), H (w' x))) = ν.prod ν)
    (hmean : ∫ u : Z, u.val ∂ν = 0)
    (hi : ∀ᵐ x ∂P, projectiveIncidence (L (t x)) (z x).val (w x).val)
    (hi' : ∀ᵐ x ∂P, projectiveIncidence (L (t x)) (z' x).val (w' x).val) :
    NullSingletonClass ν ∧ ∀ᵐ x ∂P, (L (t x)).det ≠ 0 := by
  obtain ⟨h₁,h₂⟩ := uniform_pair_projections ht hz hz' hin
  have hk := ae_avoid_projective_kernel hL ht hz h₁
  have hk' := ae_avoid_projective_kernel hL ht hz' h₂
  have hfull := prob_singleton_ne_one_of_unit_mean_zero
    (ae_of_all ν fun b => mem_sphere_zero_iff_norm.mp b.2) hmean
  let B := {x | (L (t x)).det = 0}
  have heq : ∀ᵐ x ∂P, x ∈ B → H (w x) = H (w' x) := by
    filter_upwards [hnz,hk,hk',hi,hi'] with x hx hb hc hd he
    exact fun ha => Subtype.ext (hopfCoords_eq_of_det_eq_zero ha (hb hx) (hc hx)
      (mem_sphere_zero_iff_norm.mp (w x).2) (mem_sphere_zero_iff_norm.mp (w' x).2) hd he)
  have hoff (b : Z) : P (Bᶜ ∩ {x | H (w x) = b}) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_avoid_projective_atom hL ht hz h₁ hi b] with x hx
    exact fun h => hx h.1 h.2
  obtain ⟨hn,_,hb⟩ := nullSingletonClass_and_measure_eq_zero_of_prod_map
    (U := fun x => H (w x)) («V» := fun x => H (w' x))
    ((H).continuous.measurable.comp hw) ((H).continuous.measurable.comp hw')
    hout heq hoff hfull
  exact ⟨hn, measure_eq_zero_iff_ae_notMem.mp hb⟩

end PriceEntropy
