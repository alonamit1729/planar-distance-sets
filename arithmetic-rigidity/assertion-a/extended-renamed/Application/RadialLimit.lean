module

public import Application.LiftedCompact
public import Application.JointBoundary
public import Application.RecoveredPoint
public import Application.RadialBase

/-!
# Compactness and nondegeneracy for a varying near-equality array

The compactification is constructed on the original laws. Both boundary
events are null in the same joint limit, and undoing the radial map yields
a genuine probability limit of the normalized point matrices.
-/

public section
set_option synthInstance.maxSize 512
set_option maxHeartbeats 450000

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
  {l : Filter J} [l.NeBot] {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- For any prescribed common normalizations and routes, the compact joint
base has a limit with invertible direction matrix and finite point. The point
laws themselves converge along the same refinement and have no constant
nonzero column evaluation. -/
theorem NearEquality.radial_limits (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization) :
    ∃ (μ : FiniteMeasure (RadialBase K)) (ν : ProbabilityMeasure Y),
      IsProbabilityMeasure (μ : Measure (RadialBase K)) ∧
      Tendsto (fun n => (Q n).pointLaw.toFiniteMeasure.map ((r n).radial (N n)))
        (Ultrafilter.of l : Filter J) (𝓝 μ) ∧
      (∀ᵐ u ∂(μ : Measure (RadialBase K)), u.L.det ≠ 0 ∧ ‖u.D‖ ≠ 1) ∧
      (ν : Measure Y) = (μ : Measure (RadialBase K)).map (fun u => (1 - ‖u.D‖)⁻¹ • u.D) ∧
      Tendsto (fun n => (Q n).pointLaw.map (affineColumns (N n).A (N n).R (N n).T))
        (Ultrafilter.of l : Filter J) (𝓝 ν) ∧
      ∀ v : V, v ≠ 0 → ∀ z : V, ¬ ∀ᵐ y ∂(ν : Measure Y), columnOperator y v = z := by
  have ht := fun n => (r n).measurable_radial (N n)
  have hd := fun n => (r n).radial_D (N n)
  obtain ⟨a,b,ρ,τ,hs,hp,ha,hb⟩ := exists_lifted_limits l r N ht
  obtain ⟨hρ,_,hbd⟩ := (h.mono (Ultrafilter.of_le l)).lifted_no_boundary r N ht
    (RadialBase.continuous_L K) (RadialBase.continuous_D K) RadialBase.L_ne_zero
    (fun n => (r n).radial_L (N n)) hd hs hp ha hb
  let μ := ρ.map Prod.fst
  have hμ : IsProbabilityMeasure (μ : Measure (RadialBase K)) :=
    (Measure.isProbabilityMeasure_map_iff measurable_fst.aemeasurable).mpr hρ
  obtain ⟨ν,he,hν,hv⟩ := Normalization.point_limit (P := (μ : Measure (RadialBase K)))
    (t := id) (u := Prod.fst) N (RadialBase.continuous_D K) continuous_fst hs
    (fun n y _ => hd n y) ha measurable_id (Measure.map_id) (hbd.mono fun _ h' => h'.2)
  exact ⟨μ,ν,hμ,lifted_base r N ht hs ha,hbd,he,hν,hv⟩

end PriceEntropy.BlockLaw
