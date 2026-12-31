module

public import Application.CenteredRecord
public import Application.OffsetBoundary
import Reusable.Analysis.ClosedIncidence
import Reusable.MeasureTheory.ObservationLimit

/-!
# Passing both incidence identities to joint limits

Both constraints hold everywhere before taking limits, independently
of the posterior weights. Neither equation divides by a matrix determinant
or by the distance to the point boundary.
-/

@[expose] public section

open MeasureTheory EuclideanGeometry Metric Set Filter Topology

set_option synthInstance.maxSize 512

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "Y" => V × V
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K
local notation "Mat" => Matrix (Fin 2) (Fin 2) K
local notation "σ" => (uniformDirections K : Measure Z)
local notation "Π₂" => (uniformDirectionPair K : Measure (Z × Z))

variable {ι : Type*} [Fintype ι] {P : BlockLaw K ι}

local notation "Obs" => X × X × Set.Icc (0:ℝ) 1

variable {T J : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  {l : Filter J} [l.NeBot] {κ : J → Type*} [∀ n, Fintype (κ n)]
  {Q : ∀ n, BlockLaw K (κ n)}

variable (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
  {t : J → EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → T}
  {L : T → Matrix (Fin 2) (Fin 2) K}
  {D : T → EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2)}

/-- Every recorded pair obeys both closed relations in the limit.
The scalar factor in the base representation can depend on the point. -/
theorem Route.limit_incidence [SecondCountableTopology T]
    (hL : Continuous L) (hD : Continuous D)
    (hc : ∀ n y, ∃ c : K, L (t n y) = c • ((N n).A * ((r n).B y)⁻¹))
    (hd : ∀ n y, D (t n y) = (1 + ‖affineColumns (N n).A (N n).R (N n).T y‖)⁻¹ •
        affineColumns (N n).A (N n).R (N n).T y)
    {b : J → FiniteMeasure (T × Obs × Obs)} {τ : FiniteMeasure (T × Obs × Obs)}
    (hp : ∀ n, (b n).Observes (Q n).pointLaw
      (fun y i => (r n).weights y i.1 i.2) ((r n).pairData (N n) (t n)))
    (hb : Tendsto b l (𝓝 τ)) :
    ∀ᵐ x ∂(τ : Measure (T × Obs × Obs)),
      (projectiveIncidence (L x.1) x.2.1.1.val x.2.1.2.1.val ∧
        offsetIncidence (D x.1) x.2.1.2.1.val x.2.1.2.2.val) ∧
      (projectiveIncidence (L x.1) x.2.2.1.val x.2.2.2.1.val ∧
        offsetIncidence (D x.1) x.2.2.2.1.val x.2.2.2.2.val) := by
  let C : Set (T × Obs) := {x |
    projectiveIncidence (L x.1) x.2.1.val x.2.2.1.val ∧
      offsetIncidence (D x.1) x.2.2.1.val x.2.2.2.val}
  have hcl : IsClosed C :=
    (isClosed_projectiveIncidence (hL.comp continuous_fst) continuous_snd.fst.subtype_val
      continuous_snd.snd.fst.subtype_val).inter
      (isClosed_offsetIncidence (hD.comp continuous_fst)
        continuous_snd.snd.fst.subtype_val continuous_snd.snd.snd.subtype_val)
  have hmem (n : J) (y : Y) (i : κ n) :
      (t n y, (r n).datum (N n) y i) ∈ C := by
    obtain ⟨c,he⟩ := hc n y
    change projectiveIncidence (L (t n y)) ((r n).rep y i).val ((N n).rep i).val ∧
      offsetIncidence (D (t n y)) ((N n).rep i).val ((r n).datum (N n) y i).2.2.val
    rw [he,hd,(r n).datum_radius]
    exact ⟨(r n).inverse_incidence (N n) y i c,
      offsetIncidence_of_columns ((N n).rep i).val _⟩
  have hcl' : IsClosed {x : T × Obs × Obs | (x.1,x.2.1) ∈ C ∧ (x.1,x.2.2) ∈ C} :=
    (hcl.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (hcl.preimage (continuous_fst.prodMk continuous_snd.snd))
  exact FiniteMeasure.Observes.ae_mem_of_tendsto hp hb hcl'
    (fun n y i => ⟨hmem n y i.1,hmem n y i.2⟩)

end PriceEntropy.BlockLaw
