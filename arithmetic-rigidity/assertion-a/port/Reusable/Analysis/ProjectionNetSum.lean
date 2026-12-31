module

public import Reusable.Analysis.GraphProjection
public import Reusable.Analysis.ProjectionNet
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Projection nets respecting an orthogonal decomposition

The ambient dimension in the volume estimate is the sum of the squares
of the block dimensions. Quantization in the sup norm on operators gives
the same accuracy in operator norm on the Euclidean direct sum.
-/

public section
open Finset Module WithLp
namespace Submodule

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  {ε : ℝ}

section Inner
variable {𝕜 : Type*} [RCLike 𝕜] [∀ i, InnerProductSpace 𝕜 (E i)]
  {P Q : Submodule 𝕜 (PiLp 2 E)} {U V : ∀ i, Submodule 𝕜 (E i)}
  [∀ i, (U i).HasOrthogonalProjection] [∀ i, (V i).HasOrthogonalProjection]

private theorem piLp_approx_of_projection
    (hp : ∀ x, x ∈ P ↔ ∀ i, x i ∈ U i)
    (hq : ∀ x, x ∈ Q ↔ ∀ i, x i ∈ V i) (hε : 0 ≤ ε)
    (h : ∀ i, ‖(U i).starProjection - (V i).starProjection‖ ≤ ε) (x : PiLp 2 E)
    (hx : x ∈ P) : ∃ y ∈ Q, ‖x - y‖ ≤ ε * ‖x‖ := by
  let y := toLp 2 (fun i => (V i).starProjection (x i))
  refine ⟨y, (hq y).mpr (fun i => (V i).starProjection_apply_mem _), ?_⟩
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, mul_sum]
  refine sum_le_sum fun i _ => ?_
  change ‖x i - (V i).starProjection (x i)‖ ^ 2 ≤ ε ^ 2 * ‖x i‖ ^ 2
  rw [← mul_pow]
  have hi := ((U i).starProjection - (V i).starProjection).le_of_opNorm_le (h i) (x i)
  rw [sub_apply, starProjection_eq_self_iff.mpr ((hp x).mp hx i)] at hi
  exact pow_le_pow_left₀ (norm_nonneg _) hi 2

/-- An operator norm bound for blockwise projection differences extends
with the same constant to the orthogonal sum. -/
theorem norm_starProjection_sub_le_of_piLp
    [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (hp : ∀ x, x ∈ P ↔ ∀ i, x i ∈ U i)
    (hq : ∀ x, x ∈ Q ↔ ∀ i, x i ∈ V i) (hε : 0 ≤ ε)
    (h : ∀ i, ‖(U i).starProjection - (V i).starProjection‖ ≤ ε) :
    ‖P.starProjection - Q.starProjection‖ ≤ ε :=
  norm_starProjection_sub_le_of_approx P Q hε (piLp_approx_of_projection hp hq hε h)
    (piLp_approx_of_projection hq hp hε fun i => (norm_sub_rev _ _).trans_le (h i))

end Inner
variable [∀ i, InnerProductSpace ℝ (E i)] [∀ i, FiniteDimensional ℝ (E i)]

/-- A simultaneous code for a finite family of subspaces split over the
same orthogonal blocks. Equal codes give projections within `ε`, and the
cardinality estimate uses only the spaces of block endomorphisms. -/
theorem exists_piLp_projection_code {α : Type*} [Fintype α] [DecidableEq α]
    (P : α → Submodule ℝ (PiLp 2 E)) (U : α → ∀ i, Submodule ℝ (E i))
    (hp : ∀ a x, x ∈ P a ↔ ∀ i, x i ∈ U a i) (hε : 0 < ε) :
    ∃ c : α → α, ((univ.image c).card : ℝ) ≤ (1 + 4 / ε) ^ (∑ i, (finrank ℝ (E i)) ^ 2) ∧
      ∀ a b, c a = c b → ‖(P a).starProjection - (P b).starProjection‖ ≤ ε := by
  let F := ∀ i, E i →L[ℝ] E i
  let x : α → F := fun a i => (U a i).starProjection
  have hx (a : α) : ‖x a‖ ≤ 1 :=
    (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => (U a i).starProjection_norm_le
  obtain ⟨c,hc,_,hs⟩ := Metric.exists_code_of_norm_le x zero_le_one hε hx
  have he : finrank ℝ F = ∑ i, (finrank ℝ (E i)) ^ 2 := by
    unfold F
    rw [finrank_pi_fintype]
    refine sum_congr rfl fun i _ => ?_
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E i) (F' := E i)).finrank_eq,
      finrank_linearMap, sq]
  rw [he,mul_one] at hc
  refine ⟨c,hc,fun a b h => norm_starProjection_sub_le_of_piLp (hp a) (hp b) hε.le ?_⟩
  have h' := hs a b h
  rw [dist_eq_norm] at h'
  exact fun i => (norm_le_pi_norm (x a - x b) i).trans h'

end Submodule

