module

public import Application.LiftedLimit
public import Reusable.MeasureTheory.ObservationProjection

/-!
# Compact extraction and base projection

A common ultrafilter gives both limits, with no a priori tightness
assumption on the original point or inverse matrices. The base projection
of the single observation is exactly the recorded point law.
-/

public section
set_option synthInstance.maxSize 512

open MeasureTheory Filter Topology Metric EuclideanGeometry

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
  {κ : J → Type*} [∀ n, Fintype (κ n)]
  {Q : ∀ n, BlockLaw K (κ n)}

/-- Near equality persists on a refinement of the filter, including
at any chosen ultrafilter extending it. -/
theorem NearEquality.mono {l l' : Filter J} {j : J → ℕ} {W : ℕ → Finset (Y → ℝ)}
    (h : NearEquality Q W j l) (hle : l' ≤ l) :
    NearEquality Q W j l' :=
  ⟨h.lists,h.late.mono_left hle,h.cap.mono_left hle,h.separation.mono_left hle,
    fun ε hε => (h.reverse ε hε).filter_mono hle⟩

/-- A simultaneous pair of weak limits of the recorded measures on any
compact auxiliary space, for the ultrafilter extending the given filter. -/
theorem exists_lifted_limits [CompactSpace T] (l : Filter J) [l.NeBot]
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {t : J → Y → T} (ht : ∀ n, Measurable (t n)) :
    ∃ (a : J → FiniteMeasure (T × D)) (b : J → FiniteMeasure (T × D × D))
      (ρ : FiniteMeasure (T × D)) (τ : FiniteMeasure (T × D × D)),
      (∀ n, (a n).Observes (Q n).pointLaw (Q n).p ((r n).singleData (N n) (t n))) ∧
      (∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
        ((r n).pairData (N n) (t n))) ∧
      Tendsto a (Ultrafilter.of l : Filter J) (𝓝 ρ) ∧
      Tendsto b (Ultrafilter.of l : Filter J) (𝓝 τ) := by
  choose a hs using fun n => ((r n).exists_lifted (N n) (t n) (ht n)).1
  choose b hp using fun n => ((r n).exists_lifted (N n) (t n) (ht n)).2
  obtain ⟨ρ,ha⟩ := FiniteMeasure.exists_tendsto_ultrafilter_of_mass_le_one
    (ξ := a) (fun n => (hs n).bound) (Ultrafilter.of l)
  obtain ⟨τ,hb⟩ := FiniteMeasure.exists_tendsto_ultrafilter_of_mass_le_one
    (ξ := b) (fun n => (hp n).bound) (Ultrafilter.of l)
  exact ⟨a,b,ρ,τ,hs,hp,ha,hb⟩

/-- The point law pushed forward by the auxiliary coordinate converges
to the first marginal of the single limit. This applies to the entire
array whenever the single observations converge. -/
theorem lifted_base {l : Filter J}
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {t : J → Y → T} (ht : ∀ n, Measurable (t n))
    {a : J → FiniteMeasure (T × D)} {ρ : FiniteMeasure (T × D)}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p ((r n).singleData (N n) (t n)))
    (ha : Tendsto a l (𝓝 ρ)) :
    Tendsto (fun n => (Q n).pointLaw.toFiniteMeasure.map (t n)) l (𝓝 (ρ.map Prod.fst)) := by
  refine (FiniteMeasure.tendsto_map_of_tendsto_of_continuous a ρ ha continuous_fst).congr'
    (Eventually.of_forall fun n => ?_)
  apply FiniteMeasure.toMeasure_injective
  exact (hs n).map_eq_of_forall_eq (Q n).prob continuous_fst (ht n) (fun _ _ => rfl)

end PriceEntropy.BlockLaw
