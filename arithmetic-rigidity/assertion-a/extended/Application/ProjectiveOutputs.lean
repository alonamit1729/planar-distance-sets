module

public import Application.CanonicalGraphLimit
public import Application.RecoveredMatrix
public import Application.ProjectiveChange

/-!
# Resolving both limiting output directions on the same base

Both projective incidences hold almost everywhere in the pair coupling.
The scalar relation for the recovered determinant-one matrix transfers
from the single law because both observations have the same base marginal.
-/

public section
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

variable {J : Type*} {κ : J → Type*} [∀ n, Fintype (κ n)] [∀ n, Nonempty (κ n)]
  {l : Filter J} [l.NeBot] {j : J → ℕ}
  {W : ℕ → Finset (EuclideanSpace K (Fin 2) × EuclideanSpace K (Fin 2) → ℝ)}
  {Q : ∀ n, BlockLaw K (κ n)}

/-- The two outputs in the limit are the projective images of their
respective inputs under one and the same recovered matrix. -/
theorem NearEquality.ae_projective_outputs (h : NearEquality Q W j l)
    (r : ∀ n, (Q n).Route) (N : ∀ n, (Q n).Normalization)
    {a : J → FiniteMeasure Sing} {b : J → FiniteMeasure Pair}
    {ρ : FiniteMeasure Sing} {τ : FiniteMeasure Pair}
    (hs : ∀ n, (a n).Observes (Q n).pointLaw (Q n).p
      ((r n).singleData (N n) ((r n).radial (N n))))
    (hp : ∀ n, (b n).Observes (Q n).pointLaw (fun y i => (r n).weights y i.1 i.2)
      ((r n).pairData (N n) ((r n).radial (N n))))
    (ha : Tendsto a l (𝓝 ρ)) (hb : Tendsto b l (𝓝 τ)) :
    ∀ᵐ p ∂(τ : Measure Pair),
      projectiveChange p.1.det_sl (H p.2.1.1) = H p.2.1.2.1 ∧
      projectiveChange p.1.det_sl (H p.2.2.1) = H p.2.2.2.1 := by
  have ht := fun n => (r n).measurable_radial (N n)
  obtain ⟨μ,h₁,h₂⟩ := h.lifted_inputs r N ht hs hp ha hb
  have hbase : (τ : Measure Pair).map Prod.fst = (ρ : Measure Sing).map Prod.fst := by
    have e₁ := congrArg (Measure.map Prod.fst) h₁
    have e₂ := congrArg (Measure.map Prod.fst) h₂
    have hm : Measurable (fun x : Sing => (x.1, H x.2.1)) := by fun_prop
    have hn : Measurable (fun x : Pair => (x.1, H x.2.1.1, H x.2.2.1)) := by fun_prop
    rw [Measure.map_map measurable_fst hm, Measure.map_fst_prod,measure_univ,one_smul] at e₁
    rw [Measure.map_map measurable_fst hn, Measure.map_fst_prod,measure_univ,one_smul] at e₂
    exact e₂.trans e₁.symm
  have he := h.ae_sl r N hs hp ha hb
  rw [← hbase] at he
  have hi := Route.limit_incidence r N (RadialBase.continuous_L K)
    (RadialBase.continuous_D K) (fun n => (r n).radial_L (N n))
    (fun n => (r n).radial_D (N n)) hp hb
  filter_upwards [ae_of_ae_map measurable_fst.aemeasurable he, hi] with p hsl hp'
  obtain ⟨_, _, hrep⟩ := hsl
  exact ⟨projectiveChange_incident p.1.det_sl hrep hp'.1.1,
    projectiveChange_incident p.1.det_sl hrep hp'.2.1⟩

end PriceEntropy.BlockLaw
