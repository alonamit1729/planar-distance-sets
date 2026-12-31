module

public import Application.GraphReading
import Reusable.MeasureTheory.ObservationTest

/-!
# Exact tests on the unbounded vector offsets of the lifted laws
-/

@[expose] public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

open MeasureTheory EuclideanGeometry Metric Set Filter Topology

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
local notation "Base" => RadialBase K
local notation "Sing" => Base × Obs
local notation "Pair" => Base × Obs × Obs
local notation "Graph" => X × V

open BoundedContinuousFunction

variable (r : P.Route) (N : P.Normalization)

private theorem datum_measurable (i : ι) : Measurable (fun y => r.datum N y i) :=
  (r.measurable_rep i).prodMk ((N.continuous_graphData i).measurable.comp
      (continuous_offset (P.u i)).measurable)

/-- The recorded graph projection has the true single expectation, even
though recovering the point is not continuous at the boundary. -/
theorem Route.single_read_test {a : FiniteMeasure Sing}
    (hs : a.Observes P.pointLaw P.p (r.singleData N (r.radial N)))
    (f : Graph →ᵇ ℝ) :
    (∫ x, f x ∂((a.map readGraph) : Measure Graph)) =
      ∫ y, ∑ i, P.p y i * f (N.fullGraph i (offset (P.u i) y)) ∂(P.pointLaw : Measure Y) := by
  rw [FiniteMeasure.toMeasure_map,integral_map (measurable_readGraph K).aemeasurable
    f.continuous.aestronglyMeasurable]
  rw [hs.integral_comp (fun i => (r.measurable_radial N).prodMk (datum_measurable r N i))
    (fun i => P.meas.eval (a := i)) P.nonneg (fun y => (P.prob y).le)
    (measurable_readGraph K) f]
  simp_rw [r.read_single]

/-- The paired tensor expectation is calculated with the subprobability
weights from the route, with no conditional normalization. -/
theorem Route.pair_read_test {b : FiniteMeasure Pair}
    (hp : b.Observes P.pointLaw (fun y i => r.weights y i.1 i.2) (r.pairData N (r.radial N)))
    (f g : Graph →ᵇ ℝ) :
    (∫ x, f x.1 * g x.2 ∂((b.map readGraphs) : Measure (Graph × Graph))) =
      ∫ y, ∑ i, ∑ k, r.weights y i k * (f (N.fullGraph i (offset (P.u i) y)) *
        g (N.fullGraph k (offset (P.u k) y))) ∂(P.pointLaw : Measure Y) := by
  let F : (Graph × Graph) →ᵇ ℝ :=
    f.compContinuous ⟨Prod.fst,continuous_fst⟩ * g.compContinuous ⟨Prod.snd,continuous_snd⟩
  have hb (y : Y) : ∑ i : ι × ι, r.weights y i.1 i.2 ≤ 1 := by
    rw [Fintype.sum_prod_type]
    exact (Finset.sum_le_sum (fun i _ => (r.valid y).feasible.row i)).trans_eq (P.prob y)
  change (∫ x, F x ∂((b.map readGraphs) : Measure (Graph × Graph))) = _
  rw [FiniteMeasure.toMeasure_map,integral_map (measurable_readGraphs K).aemeasurable
    F.continuous.aestronglyMeasurable]
  rw [hp.integral_comp (fun i => (r.measurable_radial N).prodMk
      ((datum_measurable r N i.1).prodMk (datum_measurable r N i.2)))
    (fun i => (r.mγ.eval (a := i.1)).eval (a := i.2)) (fun y _ => (r.valid y).feasible.nonneg _ _)
    hb (measurable_readGraphs K) F]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
  change r.weights y i k * (f (readGraph (r.singleData N (r.radial N) y i)) *
    g (readGraph (r.singleData N (r.radial N) y k))) = _
  rw [r.read_single,r.read_single]

end PriceEntropy.BlockLaw
