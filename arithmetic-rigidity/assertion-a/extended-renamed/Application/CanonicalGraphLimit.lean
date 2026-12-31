module

public import Application.CanonicalGraph
public import Application.VectorGraphLimit

/-!
# Independence of graph observations in a fixed projective section
The Borel change of unit lift is made after taking the limit, so no
continuity of a projective section is required.
-/

@[expose] public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

open MeasureTheory Metric Filter Topology

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "H" => hopfProjection K

local notation "Obs" => X × X × Set.Icc (0:ℝ) 1
local notation "Base" => RadialBase K
local notation "Sing" => Base × Obs
local notation "Pair" => Base × Obs × Obs

/-- Read the graph without retaining the arbitrary phase of its output lift. -/
noncomputable def readCanonicalGraph (x : Sing) : Z × V :=
  canonGraph K (readGraph x)

theorem measurable_readCanonicalGraph (K : Type*) [RCLike K] :
    Measurable (readCanonicalGraph (K := K)) :=
  (measurable_canonGraph K).comp (measurable_readGraph K)

theorem readCanonicalGraph_eq (x : Sing) :
    readCanonicalGraph x =
      (H x.2.2.1, offset (hopfSection K (H x.2.2.1)).val x.1.recover.2) :=
  canonGraph_offset K _ _

variable {J : Type*} {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {l : Filter J} [l.NeBot] {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- Under any simultaneous limits of the lifted laws, the graph labels in
the fixed projective section are independent with their common single law. -/
theorem NearEquality.canonical_graph_independent (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {a : J → FiniteMeasure Sing} {b : J → FiniteMeasure Pair}
    {ρ : FiniteMeasure Sing} {τ : FiniteMeasure Pair}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p
      ((r n).singleData (N n) ((r n).radial (N n))))
    (hp : ∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
      ((r n).pairData (N n) ((r n).radial (N n))))
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ)) :
    (τ : Measure Pair).map (fun x => (readCanonicalGraph (x.1,x.2.1),
        readCanonicalGraph (x.1,x.2.2))) =
      ((ρ : Measure Sing).map readCanonicalGraph).prod
        ((ρ : Measure Sing).map readCanonicalGraph) := by
  have hg := measurable_canonGraph K
  have hk := h.vector_graph_independent r N hs hp ha hb
  have he := congrArg (Measure.map (Prod.map (canonGraph K) (canonGraph K))) hk
  rw [Measure.map_map (hg.prodMap hg) (measurable_readGraphs K),
     ← Measure.map_prod_map _ _ hg hg, Measure.map_map hg (measurable_readGraph K)] at he
  exact he

end PriceEntropy.BlockLaw
