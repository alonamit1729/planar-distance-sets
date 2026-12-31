module

public import Application.RadialLimit
public import Reusable.MeasureTheory.WeakEscape

/-!
# Arbitrary refinements and subsequential limits in §3.4

A compactified limit along any nontrivial filter has zero boundary
mass. We use this for all subsequential limits.
-/

public section
set_option synthInstance.maxSize 512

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

variable {J : Type*} {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {l : Filter J} {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

omit [∀ n, Nonempty (κ n)] in
/-- Reindexing the near-equality data requires only convergence of the indices. -/
theorem NearEquality.reindex {I : Type*} {f : I → J} {l' : Filter I}
    (h : NearEquality Q W j l) (hf : Tendsto f l' l) :
    NearEquality (ι := fun i => κ (f i)) (fun i => Q (f i)) W (j ∘ f) l' :=
  ⟨h.lists,h.late.comp hf,h.cap.comp hf,h.separation.comp hf,
    fun r hr => hf.eventually (h.reverse r hr)⟩

/-- Every compact base limit is concentrated on nonsingular directions
and interior points, even when no other observations are assumed to converge. -/
theorem NearEquality.base_interior [l.NeBot] (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {μ : FiniteMeasure (RadialBase K)}
    (ht : Tendsto (fun n => (Q n).pointLaw.toFiniteMeasure.map ((r n).radial (N n)))
      l (𝓝 μ)) :
    IsProbabilityMeasure (μ : Measure (RadialBase K)) ∧
    ∀ᵐ u ∂(μ : Measure (RadialBase K)), u.L.det ≠ 0 ∧ ‖u.D‖ ≠ 1 := by
  obtain ⟨m,_,hm,hm',hbd,_⟩ := h.radial_limits r N
  have he : m = μ := tendsto_nhds_unique hm' (ht.mono_left (Ultrafilter.of_le l))
  exact he ▸ And.intro hm hbd

/-- The bound for a base law uses measurability of both normalizations. -/
theorem Route.radial_mass_le (r : P.Route) (N : P.Normalization) :
    (P.pointLaw.toFiniteMeasure.map (r.radial N)).mass ≤ 1 :=
  (FiniteMeasure.mass_map_le (r.measurable_radial N).aemeasurable).trans_eq
    P.pointLaw.mass_toFiniteMeasure

end PriceEntropy.BlockLaw
