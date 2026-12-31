module

public import Application.LiftedObservations
public import Application.GraphProduct
public import Reusable.MeasureTheory.ObservationLimit

/-!
# Two compatible weak limits of the enlarged records

The input law of each limit is the fixed directional target times a
common base law. The output graph law of the pair is an independent
product of copies of the single projection. These identities concern
the same measures.
-/

public section
set_option synthInstance.maxSize 512

open MeasureTheory Real Filter Topology Metric EuclideanGeometry BoundedContinuousFunction

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "X" => (sphere (0 : V) 1)
local notation "Z" => (sphere (0 : WithLp 2 (ℝ × K)) 1)
local notation "I" => Set.Icc (0:ℝ) 1
local notation "H" => hopfProjection K
local notation "D" => X × X × I


variable {J T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [SecondCountableTopology T] {l : Filter J} [l.NeBot] {j : J → ℕ}
  {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- The common base and the one- and two-direction input marginals
of any pair of simultaneous weak limits of lifted observations. -/
theorem NearEquality.lifted_inputs (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {t : J → Y → T} (ht : ∀ n, Measurable (t n))
    {a : J → FiniteMeasure (T × D)} {b : J → FiniteMeasure (T × D × D)}
    {ρ : FiniteMeasure (T × D)} {τ : FiniteMeasure (T × D × D)}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p ((r n).singleData (N n) (t n)))
    (hp : ∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
      ((r n).pairData (N n) (t n)))
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ)) :
    ∃ μ : ProbabilityMeasure T,
      (ρ : Measure (T × D)).map (fun x => (x.1, H x.2.1)) =
        (μ : Measure T).prod (uniformDirections K : Measure Z) ∧
      (τ : Measure (T × D × D)).map (fun x => (x.1, H x.2.1.1, H x.2.2.1)) =
        (μ : Measure T).prod (uniformDirectionPair K : Measure (Z × Z)) := by
  have h₁ : Continuous (fun x : T × D => (x.1, H x.2.1)) := by fun_prop
  have h₂ : Continuous (fun x : T × D × D => (x.1, H x.2.1.1, H x.2.2.1)) := by fun_prop
  exact h.record_marginals r ht
    (fun n => (r n).singleData_record (N n) (t n) (hs n))
    (fun n => (r n).pairData_record (N n) (t n) (hp n))
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous a ρ ha h₁)
    (FiniteMeasure.tendsto_map_of_tendsto_of_continuous b τ hb h₂)

omit [SecondCountableTopology T] in
/-- In the same weak limits, any continuous projection of the output
lift and radius has a product law on the pair, even if the projection
depends on the phase of the lift. -/
theorem NearEquality.lifted_outputs (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {t : J → Y → T}
    {a : J → FiniteMeasure (T × D)} {b : J → FiniteMeasure (T × D × D)}
    {ρ : FiniteMeasure (T × D)} {τ : FiniteMeasure (T × D × D)}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p ((r n).singleData (N n) (t n)))
    (hp : ∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
      ((r n).pairData (N n) (t n)))
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ))
    {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [BorelSpace A]
    [HasOuterApproxClosed A] {F : X × I → A} (hF : Continuous F) :
    let ν := (ρ : Measure (T × D)).map (fun x => F x.2.2)
    (τ : Measure (T × D × D)).map (fun x => (F x.2.1.2, F x.2.2.2)) = ν.prod ν := by
  have hU : Continuous (fun x : T × D × D => F x.2.1.2) := by fun_prop
  have hV : Continuous (fun x : T × D × D => F x.2.2.2) := by fun_prop
  have hT : Continuous (fun x : T × D => F x.2.2) := by fun_prop
  refine h.graph_product r (fun n i => F ∘ (N n).graphData i)
    (fun n i => (hF.comp ((N n).continuous_graphData i)).measurable) hb ha hU hV hT ?_ ?_
  · intro n f g
    let G : (T × D × D) →ᵇ ℝ :=
      f.compContinuous ⟨_,hU⟩ * g.compContinuous ⟨_,hV⟩
    refine ((hp n).integral G).trans (integral_congr_ae (ae_of_all _ fun y => ?_))
    exact Fintype.sum_prod_type _
  · intro n f
    exact (hs n).integral (f.compContinuous ⟨_,hT⟩)

end PriceEntropy.BlockLaw
