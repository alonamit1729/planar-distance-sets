module

public import Mathlib.Analysis.InnerProductSpace.Spectrum
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Orthogonal transport between nearby subspaces

Normalize images of a right singular basis to approximate a linear map
by an isometric embedding. Apply this to the two restrictions of the
target projections to the source subspace and its orthogonal complement.
-/

public section

open scoped RealInnerProductSpace
open Finset

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] {ε : ℝ}

omit [FiniteDimensional ℝ E] in
private lemma norm_sum_sq {ι : Type*} [Fintype ι] {b : ι → E} (hb : Orthonormal ℝ b)
    (c : ι → ℝ) : ‖∑ i, c i • b i‖ ^ 2 = ∑ i, c i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hb.inner_sum]
  simp [sq]

namespace LinearMap

/-- In finite-dimensional real inner product spaces a map distorting all
norms by at most a relative error `ε < 1` lies within `ε` of a linear isometry. -/
theorem exists_linearIsometry_of_norm_sub_le (T : E →ₗ[ℝ] F)
    (hε : 0 ≤ ε) (h₁ : ε < 1) (h : ∀ x, |‖T x‖ - ‖x‖| ≤ ε * ‖x‖) :
    ∃ U : E →ₗᵢ[ℝ] F, ∀ x, ‖U x - T x‖ ≤ ε * ‖x‖ := by
  have hA : (T.adjoint.comp T).IsSymmetric := by
    intro x y
    rw [comp_apply, comp_apply, adjoint_inner_left, adjoint_inner_right]
  let I := Fin (Module.finrank ℝ E)
  let b := hA.eigenvectorBasis rfl
  let d := fun i : I => ‖T (b i)‖
  have hd (i : I) : |d i - 1| ≤ ε := by
    simpa only [b.orthonormal.1, mul_one] using h (b i)
  have hd' (i : I) : 0 < d i := by linarith [(abs_le.mp (hd i)).1]
  let v := fun i : I => (d i)⁻¹ • T (b i)
  have hv : Orthonormal ℝ v := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · change ‖(d i)⁻¹ • T (b i)‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hd' i))]
      exact inv_mul_cancel₀ (hd' i).ne'
    · change ⟪(d i)⁻¹ • T (b i), (d j)⁻¹ • T (b j)⟫ = 0
      rw [real_inner_smul_left, real_inner_smul_right, ← adjoint_inner_left,
        ← comp_apply, hA.apply_eigenvectorBasis rfl i, real_inner_smul_left,
        b.orthonormal.inner_eq_zero hij, mul_zero, mul_zero, mul_zero]
  let U := b.toBasis.constr ℝ v
  have hU (i : I) : U (b i) = v i := by
    simp [U]
  have hT (i : I) : T (b i) = d i • v i := by
    unfold v
    rw [smul_smul, mul_inv_cancel₀ (hd' i).ne', one_smul]
  have heq (x : E) : ‖x‖ ^ 2 = ∑ i, (b.repr x i) ^ 2 := by
    rw [← norm_sum_sq b.orthonormal (fun i => b.repr x i), b.sum_repr]
  have hsum (x : E) : U x = ∑ i, b.repr x i • v i := by
    simpa only [map_sum, map_smul, hU] using congrArg U (b.sum_repr x).symm
  have hnorm (x : E) : ‖U x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hsum, norm_sum_sq hv, heq]
  refine ⟨⟨U, hnorm⟩, fun x => ?_⟩
  change ‖U x - T x‖ ≤ _
  have hsum' : T x = ∑ i, (b.repr x i * d i) • v i := by
    simpa only [map_sum, map_smul, hT, smul_smul] using congrArg T (b.sum_repr x).symm
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  rw [hsum, hsum', ← sum_sub_distrib]
  simp_rw [← sub_smul]
  rw [norm_sum_sq hv, mul_pow, heq, mul_sum]
  refine sum_le_sum fun i _ => ?_
  have hai : (d i - 1) ^ 2 ≤ ε ^ 2 := sq_le_sq' (abs_le.mp (hd i)).1 (abs_le.mp (hd i)).2
  exact le_trans (by ring_nf; exact le_rfl) (mul_le_mul_of_nonneg_right hai (sq_nonneg (b.repr x i)))

end LinearMap

namespace Submodule

private theorem exists_small_correction (K L : Submodule ℝ E)
    (h₁ : ε < 1) (h : ‖K.starProjection - L.starProjection‖ ≤ ε) :
    ∃ U : K →ₗᵢ[ℝ] L, ∀ x : K, ‖U x - L.orthogonalProjectionOnto x‖ ≤ ε * ‖x‖ := by
  let T := L.orthogonalProjectionOnto.toLinearMap.comp K.subtype
  apply T.exists_linearIsometry_of_norm_sub_le ((norm_nonneg _).trans h) h₁
  intro x
  change |‖L.starProjection ↑x‖ - ‖(x : E)‖| ≤ ε * ‖(x : E)‖
  apply (abs_norm_sub_norm_le _ _).trans
  rw [norm_sub_rev]
  have hv := ContinuousLinearMap.le_of_opNorm_le _ h (x : E)
  rwa [_root_.sub_apply, starProjection_mem_subspace_eq_self] at hv

omit [FiniteDimensional ℝ E] in
private lemma norm_sq_split {K : Submodule ℝ E} (x : K) (y : Kᗮ) :
    ‖(x : E) + (y : E)‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  rw [norm_add_sq_real, (K.mem_orthogonal _).mp y.property x x.property,
    mul_zero, add_zero]
  rfl

/-- If the operator distance between two orthogonal projections is at most
`ε < 1`, there is a linear isometric automorphism intertwining the projections
and moving every unit vector by at most `2 * ε`. No rank hypothesis is needed. -/
theorem exists_linearIsometryEquiv_of_close_starProjection (K L : Submodule ℝ E)
    (h₁ : ε < 1) (h : ‖K.starProjection - L.starProjection‖ ≤ ε) :
    ∃ U : E ≃ₗᵢ[ℝ] E, (∀ x, U (K.starProjection x) = L.starProjection (U x)) ∧
      (∀ x, ‖U x - x‖ ≤ 2 * ε * ‖x‖) := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans h
  obtain ⟨A, hA⟩ := exists_small_correction K L h₁ h
  obtain ⟨B, hB⟩ := exists_small_correction Kᗮ Lᗮ h₁ (by
    rw [starProjection_orthogonal, starProjection_orthogonal, sub_sub_sub_cancel_left, norm_sub_rev]
    exact h)
  let T : E →ₗ[ℝ] E :=
    L.subtype.comp (A.toLinearMap.comp K.orthogonalProjectionOnto.toLinearMap) +
    Lᗮ.subtype.comp (B.toLinearMap.comp Kᗮ.orthogonalProjectionOnto.toLinearMap)
  have hT (x : E) : T x = (A (K.orthogonalProjectionOnto x) : E) +
      (B (Kᗮ.orthogonalProjectionOnto x) : E) := rfl
  have hnorm (x : E) : ‖T x‖ = ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hT, norm_sq_split, A.norm_map, B.norm_map, ← norm_sq_eq_add_norm_sq_projection]
  let S : E →ₗᵢ[ℝ] E := ⟨T, hnorm⟩
  refine ⟨LinearIsometryEquiv.ofSurjective S
    (LinearMap.surjective_of_injective (f := T) S.injective), ?_, ?_⟩
  · intro x
    change T (K.starProjection x) = L.starProjection (T x)
    rw [hT, hT, map_add, starProjection_mem_subspace_eq_self,
      (L.starProjection_apply_eq_zero_iff).mpr (B _).property, add_zero,
      orthogonalProjectionOnto_orthogonal_apply_eq_zero (K.starProjection_apply_mem x),
      map_zero, coe_zero, add_zero, starProjection_apply, orthogonalProjectionOnto_mem_subspace_eq_self]
  · intro x
    change ‖T x - x‖ ≤ _
    let u := K.orthogonalProjectionOnto x
    let v := Kᗮ.orthogonalProjectionOnto x
    have hs : (u : E) + (v : E) = x := starProjection_add_starProjection_orthogonal (K := K) x
    have hs' : ‖(u : E) - (v : E)‖ = ‖x‖ := by
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sub_sq_real, (K.mem_orthogonal _).mp v.property u u.property, mul_zero, sub_zero]
      exact (norm_sq_eq_add_norm_sq_projection x K).symm
    let y := L.starProjection u + Lᗮ.starProjection v
    have hy : ‖y - x‖ ≤ ε * ‖x‖ := by
      have hv := ContinuousLinearMap.le_of_opNorm_le _ h ((u : E) - (v : E))
      rw [hs', _root_.sub_apply, map_sub, map_sub,
        starProjection_mem_subspace_eq_self, (K.starProjection_apply_eq_zero_iff).mpr v.property,
        sub_zero] at hv
      rw [norm_sub_rev, show x - y = (u : E) - (L.starProjection u - L.starProjection v) by
        unfold y
        rw [starProjection_orthogonal_val, ← hs]
        abel]
      exact hv
    have hty : ‖T x - y‖ ≤ ε * ‖x‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
      rw [hT, mul_pow, norm_sq_eq_add_norm_sq_projection x K, mul_add]
      unfold y
      rw [add_sub_add_comm, starProjection_apply, starProjection_apply, ← L.coe_sub, ← Lᗮ.coe_sub,
        norm_sq_split]
      exact add_le_add
        ((pow_le_pow_left₀ (norm_nonneg _) (hA u) 2).trans_eq (mul_pow _ _ _))
        ((pow_le_pow_left₀ (norm_nonneg _) (hB v) 2).trans_eq (mul_pow _ _ _))
    rw [← sub_add_sub_cancel (T x) y x]
    exact (norm_add_le _ _).trans ((add_le_add hty hy).trans_eq (by ring))

end Submodule
