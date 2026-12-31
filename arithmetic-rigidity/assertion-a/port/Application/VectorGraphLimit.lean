module

public import Application.GraphReadTests
import Reusable.MeasureTheory.FiniteMapAt

/-!
# Independence of the full graph labels in the limit

Recover the offset vector from the point and the output lift. This
is continuous almost everywhere under the limit thanks to both
boundary exclusions. The proof does not condition on a single direction.
-/

public section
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

variable {J : Type*} {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {l : Filter J} [l.NeBot] {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- For any simultaneous limits of these actual lifted observations, the
two full output graph labels (unit lift, vector offset) are independent
and each has the single output graph law. This establishes independence
in the coupling representation, before computing the density (3.11). -/
theorem NearEquality.vector_graph_independent (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {a : J → FiniteMeasure Sing} {b : J → FiniteMeasure Pair}
    {ρ : FiniteMeasure Sing} {τ : FiniteMeasure Pair}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p
      ((r n).singleData (N n) ((r n).radial (N n))))
    (hp : ∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
      ((r n).pairData (N n) ((r n).radial (N n))))
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ)) :
    (τ : Measure Pair).map readGraphs =
      ((ρ : Measure Sing).map readGraph).prod ((ρ : Measure Sing).map readGraph) := by
  have ht := fun n => (r n).measurable_radial (N n)
  have hbd := (h.lifted_no_boundary r N ht (RadialBase.continuous_L K)
    (RadialBase.continuous_D K) RadialBase.L_ne_zero (fun n => (r n).radial_L (N n))
    (fun n => (r n).radial_D (N n)) hs hp ha hb).2.2
  obtain ⟨μ,h₁,h₂⟩ := h.lifted_inputs r N ht hs hp ha hb
  have hbase : (τ : Measure Pair).map Prod.fst = (ρ : Measure Sing).map Prod.fst := by
    have e₁ := congrArg (Measure.map Prod.fst) h₁
    have e₂ := congrArg (Measure.map Prod.fst) h₂
    have hm : Measurable (fun x : Sing => (x.1, H x.2.1)) := by fun_prop
    have hn : Measurable (fun x : Pair => (x.1, H x.2.1.1, H x.2.2.1)) := by fun_prop
    rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod,measure_univ,one_smul] at e₁
    rw [Measure.map_map measurable_fst hn, Measure.map_fst_prod,measure_univ,one_smul] at e₂
    exact e₂.trans e₁.symm
  have hs' := FiniteMeasure.tendsto_map_of_limit_ae ha (measurable_readGraph K)
    ((ae_of_ae_map measurable_fst.aemeasurable hbd).mono fun _ hx => continuousAt_readGraph hx)
  rw [← hbase] at hbd
  have hp' := FiniteMeasure.tendsto_map_of_limit_ae hb (measurable_readGraphs K)
    ((ae_of_ae_map measurable_fst.aemeasurable hbd).mono fun _ hx => continuousAt_readGraphs hx)
  have he := h.graph_product r (fun n => (N n).fullGraph)
    (fun _ _ => measurable_const.prodMk (Homeomorph.measurable _)) hp' hs'
    continuous_fst continuous_snd continuous_id
    (fun n => (r n).pair_read_test (N n) (hp n))
    (fun n => (r n).single_read_test (N n) (hs n))
  simpa only [Prod.mk.eta,Measure.map_id',Measure.map_id,FiniteMeasure.toMeasure_map] using he

end PriceEntropy.BlockLaw
