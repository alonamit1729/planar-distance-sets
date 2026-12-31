module

public import Reusable.MeasureTheory.ConditionalLimit
public import Reusable.MeasureTheory.CenteredProduct

/-!
# A joint weak limit with asymptotically constant conditional laws

One may record arbitrary auxiliary variables, without selecting pointwise
limits of the conditional measures or any common probability space for
the different rows.
-/

@[expose] public section

open Filter Topology BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

variable {J Ω T Z : Type*} [MeasurableSpace Ω]
  [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
  [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]

/-- Record an auxiliary variable and a draw from a conditional finite
measure. Bounded continuous tensor tests characterize the resulting law. -/
def Records (ξ : FiniteMeasure (T × Z)) (μ : ProbabilityMeasure Ω)
    (t : Ω → T) (ν : Ω → FiniteMeasure Z) : Prop :=
  ∀ (f : T →ᵇ ℝ) (g : Z →ᵇ ℝ),
    (∫ p, f p.1 * g p.2 ∂(ξ : Measure (T × Z))) =
      ∫ y, f (t y) * (∫ z, g z ∂(ν y : Measure Z)) ∂(μ : Measure Ω)

/-- Convergence of the conditional subprobabilities in outer probability
to a fixed probability implies independence of that coordinate from the
recorded auxiliary variable in *any* joint weak limit. -/
theorem Records.eq_prod_of_tendsto [SecondCountableTopology T] [SecondCountableTopology Z]
    {l : Filter J} [l.NeBot] {μ : J → ProbabilityMeasure Ω}
    {ξ : J → FiniteMeasure (T × Z)} {ρ : FiniteMeasure (T × Z)}
    {t : J → Ω → T} {ν : J → Ω → FiniteMeasure Z} {σ : ProbabilityMeasure Z}
    (h : ∀ i, (ξ i).Records (μ i) (t i) (ν i))
    (hm : ∀ i y, (ν i y : Measure Z).real Set.univ ≤ 1)
    (hc : ∀ U ∈ 𝓝 σ.toFiniteMeasure,
      Tendsto (fun i => (μ i : Measure Ω).real {y | ν i y ∉ U}) l (𝓝 0))
    (ht : Tendsto ξ l (𝓝 ρ)) :
    (ρ : Measure (T × Z)) = ((ρ : Measure (T × Z)).map Prod.fst).prod (σ : Measure Z) := by
  apply Measure.eq_map_fst_prod_of_integral_centered
  intro f g hg
  have hz := tendsto_integral_mul_of_centered hm hc (g := g) hg
    (f := fun i y => f (t i y)) (norm_nonneg f) (fun i y => f.norm_coe_le_norm _)
  let F : (T × Z) →ᵇ ℝ :=
    f.compContinuous ⟨Prod.fst,continuous_fst⟩ * g.compContinuous ⟨Prod.snd,continuous_snd⟩
  exact tendsto_nhds_unique (tendsto_iff_forall_integral_tendsto.mp ht F)
    (hz.congr' (Eventually.of_forall fun i => (h i f g).symm))

end MeasureTheory.FiniteMeasure
