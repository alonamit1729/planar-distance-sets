module

public import Reusable.MeasureTheory.AtomicObservations
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Passing a deterministic coordinate of a finite observation to the limit

Suppose the weights sum to one and one projected coordinate is common
to every label. Its law is exactly the pushforward of the base law.
This permits lower bounds on closed sets of that coordinate to persist
under weak convergence of the entire observation.
-/

public section

open Filter Topology Set BoundedContinuousFunction

namespace MeasureTheory.FiniteMeasure

variable {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] [HasOuterApproxClosed Y]

/-- A projection constant across the labels of a normalized observation
has exactly the law of that coordinate of the base. -/
theorem Observes.map_eq_of_forall_eq
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {ξ : FiniteMeasure X} {μ : ProbabilityMeasure Ω}
    {w : Ω → ι → ℝ} {x : Ω → ι → X} {f : X → Y} {g : Ω → Y}
    (h : ξ.Observes μ w x) (hw : ∀ y, ∑ i, w y i = 1)
    (hf : Continuous f) (hg : Measurable g)
    (he : ∀ y i, f (x y i) = g y) :
    (ξ : Measure X).map f = (μ : Measure Ω).map g := by
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro φ
  rw [integral_map hf.measurable.aemeasurable φ.continuous.aestronglyMeasurable,
    integral_map hg.aemeasurable φ.continuous.aestronglyMeasurable]
  have hφ := h.integral (φ.compContinuous ⟨f,hf⟩)
  simpa only [compContinuous_apply, ContinuousMap.coe_mk, he, ← Finset.sum_mul, hw, one_mul] using hφ

/-- A lower bound on mass in a closed set for such a coordinate
passes to the projection of the weak limit. -/
theorem Observes.le_map_of_tendsto
    {J : Type*} {l : Filter J} [l.NeBot]
    {Ω ι : J → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    {ξ : J → FiniteMeasure X} {μ : ∀ n, ProbabilityMeasure (Ω n)}
    {w : ∀ n, Ω n → ι n → ℝ} {x : ∀ n, Ω n → ι n → X}
    {ν : FiniteMeasure X} {f : X → Y} {g : ∀ n, Ω n → Y}
    {s : Set Y} {c : ENNReal}
    (h : ∀ n, (ξ n).Observes (μ n) (w n) (x n))
    (hw : ∀ n y, ∑ i, w n y i = 1)
    (hf : Continuous f) (hg : ∀ n, Measurable (g n))
    (he : ∀ n y i, f (x n y i) = g n y)
    (ht : Tendsto ξ l (𝓝 ν)) (hc : IsClosed s)
    (hm : ∀ᶠ n in l, c ≤ (μ n : Measure (Ω n)) (g n ⁻¹' s)) :
    c ≤ (ν : Measure X).map f s := by
  have hlim := tendsto_map_of_tendsto_of_continuous ξ ν ht hf
  apply le_trans _ (limsup_measure_closed_le_of_tendsto hlim hc)
  refine le_limsup_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards [hm] with n hn
  rw [toMeasure_map, (h n).map_eq_of_forall_eq (hw n) hf (hg n) (he n),
    Measure.map_apply (hg n) hc.measurableSet]
  exact hn

end MeasureTheory.FiniteMeasure
