module

public import Reusable.MeasureTheory.AtomicObservations
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Compactness and closed support of recorded subprobabilities

A common ultrafilter gives joint weak limits even when the source spaces
and finite label sets vary. Portmanteau transfers each closed constraint,
without a joint coupling of the rows.
-/

public section

open Filter Topology Set

namespace MeasureTheory.FiniteMeasure

variable {X J : Type*} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]

/-- On a compact Hausdorff space any ultrafilter of subprobability measures
converges. This applies to each of any number of families at the same
ultrafilter. -/
theorem exists_tendsto_ultrafilter_of_mass_le_one [CompactSpace X] [T2Space X]
    {ξ : J → FiniteMeasure X} (h : ∀ n, (ξ n).mass ≤ 1) (u : Ultrafilter J) :
    ∃ ν : FiniteMeasure X, Tendsto ξ (u : Filter J) (𝓝 ν) := by
  obtain ⟨ν,_,hν⟩ := (isCompact_setOfPred_finiteMeasure_le_of_compactSpace X 1).ultrafilter_le_nhds'
    (Ultrafilter.map ξ u) (Ultrafilter.mem_map.mpr (Ultrafilter.mem_coe.mp
      (Eventually.of_forall h)))
  rw [Ultrafilter.coe_map] at hν
  exact ⟨ν,hν⟩

/-- A closed support condition on each observation persists under a
weak limit, even for vanishing masses and varying source spaces. -/
theorem Observes.ae_mem_of_tendsto [HasOuterApproxClosed X]
    {Ω ι : J → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, Fintype (ι n)]
    {ξ : J → FiniteMeasure X} {μ : ∀ n, ProbabilityMeasure (Ω n)}
    {w : ∀ n, Ω n → ι n → ℝ} {x : ∀ n, Ω n → ι n → X}
    {ν : FiniteMeasure X} {l : Filter J} [l.NeBot] {s : Set X}
    (h : ∀ n, (ξ n).Observes (μ n) (w n) (x n)) (ht : Tendsto ξ l (𝓝 ν))
    (hc : IsClosed s) (hx : ∀ n y i, x n y i ∈ s) :
    ∀ᵐ z ∂(ν : Measure X), z ∈ s := by
  have he (n : J) : (ξ n : Measure X) s = ((ξ n).mass : ENNReal) := by
    rw [ennreal_mass]
    exact measure_congr (ae_eq_univ.mpr
      ((h n).support _ hc.measurableSet (hx n)))
  have hb := limsup_measure_closed_le_of_tendsto ht hc
  simp_rw [he] at hb
  have hz : Tendsto (fun i => ((ξ i).mass : ENNReal)) l (𝓝 (ν.mass : ENNReal)) :=
    (ENNReal.continuous_coe.tendsto _).comp ht.mass
  rw [hz.limsup_eq, ennreal_mass] at hb
  change s ∈ ae (ν : Measure X)
  rw [mem_ae_iff, measure_compl hc.measurableSet (measure_ne_top _ _)]
  exact tsub_eq_zero_of_le hb

end MeasureTheory.FiniteMeasure
