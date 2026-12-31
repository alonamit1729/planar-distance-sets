module

public import Application.ConditionalPlanes
public import Application.RadialLimit
import Application.BlockCompactness
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# First limiting independence condition in Price §3.4

Given the reverse-bound array alone we construct a genuine joint
point-form law. Its point marginal is the nondegenerate subsequential
limit. Drawing directions by (3.11) and reading the two offsets gives
exactly the product of a single graph law with itself.
-/

public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

open MeasureTheory Filter Topology Metric

namespace PriceEntropy.BlockLaw

variable {K : Type*} [RCLike K]
local notation "V" => EuclideanSpace K (Fin 2)
local notation "Y" => V × V
local notation "X" => (sphere (0 : V) 1)
local notation "E" => WithLp 2 (ℝ × K)
local notation "Z" => (sphere (0 : E) 1)
local notation "T" => (Y) × PlaneForm K
local notation "Base" => RadialBase K
local notation "Sing" => Base × X × X × Set.Icc (0:ℝ) 1

variable {J : Type*} {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {l : Filter J} [l.NeBot] {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- Identification for any prescribed normalization, along the same
refinement as the weak limit of the recovered point. -/
theorem NearEquality.plane_limit (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization) :
    ∃ (ν : ProbabilityMeasure Y) (P : ProbabilityMeasure T) (γ : ProbabilityMeasure (Z × V)),
      Tendsto (fun n => (Q n).pointLaw.map (affineColumns (N n).A (N n).R (N n).T))
        (Ultrafilter.of l : Filter J) (𝓝 ν) ∧
      (P : Measure T).map Prod.fst = (ν : Measure Y) ∧
      (∀ v : V, v ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂(ν : Measure Y), columnOperator y v = z) ∧
      (planeDraw (P : Measure T)).map Prod.fst = (P : Measure T) ∧
      (planeDraw (P : Measure T)).map planeLabels = (γ : Measure (Z × V)).prod γ := by
  have ht := fun n => (r n).measurable_radial (N n)
  have hd := fun n => (r n).radial_D (N n)
  obtain ⟨a,b,ρ,τ,hs,hp,ha,hb⟩ := exists_lifted_limits l r N ht
  have h' := h.mono (Ultrafilter.of_le l)
  obtain ⟨hρ,_,hbd⟩ := h'.lifted_no_boundary r N ht
    (RadialBase.continuous_L K) (RadialBase.continuous_D K) RadialBase.L_ne_zero
    (fun n => (r n).radial_L (N n)) hd hs hp ha hb
  obtain ⟨μ,hμ,heq⟩ := h'.projective_graph_product r N hs hp ha hb
  rw [← hμ] at hbd
  obtain ⟨ν,he,hν,hv⟩ := Normalization.point_limit (P := (μ : Measure Base))
    (t := id) (u := Prod.fst) N (RadialBase.continuous_D K) continuous_fst hs
    (fun n y _ => hd n y) ha measurable_id (by rw [Measure.map_id, hμ]) (hbd.mono fun _ h' => h'.2)
  have hγ : IsProbabilityMeasure ((ρ : Measure Sing).map readCanonicalGraph) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_readCanonicalGraph K).aemeasurable).mpr hρ
  have hs' := RadialBase.measurable_state K
  have hP : IsProbabilityMeasure ((μ : Measure Base).map RadialBase.state) :=
    (Measure.isProbabilityMeasure_map_iff hs'.aemeasurable).mpr inferInstance
  refine ⟨ν,⟨_,hP⟩,⟨_,hγ⟩,hν,?_,hv,RadialBase.planeDraw_fst _,?_⟩
  · change ((μ : Measure Base).map RadialBase.state).map Prod.fst = _
    rw [Measure.map_map measurable_fst hs']
    exact he.symm
  · exact (RadialBase.planeDraw_labels _).trans heq

section
variable {ι : ℕ → Type*} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
  {d : ℕ → ℕ} {P₀ : ∀ n, BlockLaw K (ι n)}

/-- The first limiting independence condition of §3.4, including the
uninformative-phase quotient, as an ordinary subsequence theorem. -/
theorem NearEquality.plane_subsequence (h : NearEquality P₀ W d atTop) :
    ∃ (k : ℕ) (N : ∀ n : ℕ, (P₀ (n+k)).Normalization) (φ : ℕ → ℕ)
      (ν : ProbabilityMeasure Y) (P : ProbabilityMeasure T) (γ : ProbabilityMeasure (Z × V)),
      StrictMono φ ∧
      Tendsto (fun n => (P₀ (φ n+k)).pointLaw.map
        (affineColumns (N (φ n)).A (N (φ n)).R (N (φ n)).T)) atTop (𝓝 ν) ∧
      (P : Measure T).map Prod.fst = (ν : Measure Y) ∧
      (∀ v : V, v ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂(ν : Measure Y), columnOperator y v = z) ∧
      (planeDraw (P : Measure T)).map Prod.fst = (P : Measure T) ∧
      (planeDraw (P : Measure T)).map planeLabels = (γ : Measure (Z × V)).prod γ := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp h.normalizations
  let N (n : ℕ) := Classical.choice (hk (n+k) (Nat.le_add_left k n))
  let r := fun n => Classical.choice (P₀ (n+k)).route_nonempty
  have ht := h.reindex (tendsto_add_atTop_nat k)
  obtain ⟨ν,P,γ,hν,he⟩ := ht.plane_limit r N
  obtain ⟨φ,hφ,hφ'⟩ := (hν.mapClusterPt.mono (Ultrafilter.of_le atTop)).tendsto_subseq
  exact ⟨k,N,φ,ν,P,γ,hφ,hφ',he⟩

end

end PriceEntropy.BlockLaw
