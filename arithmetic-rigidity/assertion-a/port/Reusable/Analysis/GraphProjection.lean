module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Operator distance of the orthogonal projections onto two graphs

Two subspaces admitting mutual approximations with relative error ε have
projections at operator distance at most ε. Split the output orthogonally
and apply the two approximation estimates to complementary components of
the input. For graphs in common coordinates one can keep the first coordinate
fixed when constructing the approximating points.
-/

@[expose] public section

open scoped InnerProductSpace

variable {𝕜 E X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] {ε : ℝ}

namespace Submodule

variable (P Q : Submodule 𝕜 E) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]

omit [P.HasOrthogonalProjection] in
private theorem norm_orthogonal_of_approx
    (h : ∀ x ∈ P, ∃ y ∈ Q, ‖x - y‖ ≤ ε * ‖x‖) {x : E} (hx : x ∈ P) :
    ‖Qᗮ.starProjection x‖ ≤ ε * ‖x‖ := by
  obtain ⟨y, hy, he⟩ := h x hx
  have hh := Qᗮ.norm_starProjection_apply_le (x - y)
  rw [map_sub, starProjection_orthogonal_apply_eq_zero hy, sub_zero] at hh
  exact hh.trans he

omit [P.HasOrthogonalProjection] in
private theorem norm_on_orthogonal_of_approx (hε : 0 ≤ ε)
    (h : ∀ x ∈ Q, ∃ y ∈ P, ‖x - y‖ ≤ ε * ‖x‖) {x : E} (hx : x ∈ Pᗮ) :
    ‖Q.starProjection x‖ ≤ ε * ‖x‖ := by
  let u := Q.starProjection x
  have hu : u ∈ Q := Q.starProjection_apply_mem x
  by_cases hz : u = 0
  · exact (show ‖u‖ = 0 by rw [hz, norm_zero]).trans_le (mul_nonneg hε (norm_nonneg _))
  obtain ⟨y, hy, he⟩ := h u hu
  have hi : ⟪x, u - y⟫_𝕜 = ⟪u, u⟫_𝕜 := by
    rw [inner_sub_right, (P.mem_orthogonal' x).mp hx y hy, sub_zero]
    exact ((Q.inner_starProjection_left_eq_right x u).trans
      (by rw [starProjection_eq_self_iff.mpr hu])).symm
  have hb := (norm_inner_le_norm (𝕜 := 𝕜) x (u - y)).trans
    (mul_le_mul_of_nonneg_left he (norm_nonneg x))
  rw [hi, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), sq, ← mul_assoc, mul_comm ‖x‖ ε] at hb
  exact le_of_mul_le_mul_right hb (norm_pos_iff.mpr hz)

/-- A two-sided relative approximation of subspaces bounds the operator norm
of the difference of their orthogonal projections with constant one. -/
theorem norm_starProjection_sub_le_of_approx (hε : 0 ≤ ε)
    (hPQ : ∀ x ∈ P, ∃ y ∈ Q, ‖x - y‖ ≤ ε * ‖x‖)
    (hQP : ∀ x ∈ Q, ∃ y ∈ P, ‖x - y‖ ≤ ε * ‖x‖) :
    ‖P.starProjection - Q.starProjection‖ ≤ ε := by
  refine ContinuousLinearMap.opNorm_le_bound _ hε fun x => ?_
  have h₁ := norm_orthogonal_of_approx P Q hPQ (P.starProjection_apply_mem x)
  have h₂ := norm_on_orthogonal_of_approx P Q hε hQP (Pᗮ.starProjection_apply_mem x)
  have he : Q.starProjection (P.starProjection x - Q.starProjection x) =
      -Q.starProjection (Pᗮ.starProjection x) := by
    rw [map_sub, starProjection_eq_self_iff.mpr (Q.starProjection_apply_mem x),
      starProjection_orthogonal_val, map_sub, neg_sub]
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hε (norm_nonneg _))).mp
  rw [sub_apply, norm_sq_eq_add_norm_sq_starProjection _ Q,
    he, norm_neg, map_sub, starProjection_orthogonal_apply_eq_zero (Q.starProjection_apply_mem x),
    sub_zero, mul_pow, norm_sq_eq_add_norm_sq_starProjection x P, mul_add,
    ← mul_pow, ← mul_pow, add_comm]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h₁ 2)
    (pow_le_pow_left₀ (norm_nonneg _) h₂ 2)

omit [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection] in
private theorem approx_graph (e : E ≃ₗᵢ[𝕜] WithLp 2 (X × Y)) {A B : X →L[𝕜] Y}
    (hP : ∀ v, v ∈ P ↔ (e v).snd = A (e v).fst)
    (hQ : ∀ v, v ∈ Q ↔ (e v).snd = B (e v).fst)
    (h : ‖A - B‖ ≤ ε) (v : E) (hv : v ∈ P) :
    ∃ w ∈ Q, ‖v - w‖ ≤ ε * ‖v‖ := by
  let x := (e v).fst
  refine ⟨e.symm (WithLp.toLp 2 (x, B x)), (hQ _).mpr ?_, ?_⟩
  · rw [e.apply_symm_apply]
    rfl
  have hx : ‖x‖ ≤ ‖v‖ := (WithLp.norm_fst_le X (e v)).trans_eq (e.norm_map _)
  have he : e v - WithLp.toLp 2 (x, B x) = WithLp.toLp 2 ((0 : X), (A - B) x) := by
    apply WithLp.ofLp_injective
    change ((x, (e v).snd) - (x, B x)) = ((0 : X), A x - B x)
    rw [(hP v).mp hv, Prod.mk_sub_mk, sub_self]
  rw [← e.norm_map (v - _), map_sub, e.apply_symm_apply, he, WithLp.norm_toLp_snd]
  exact ((A - B).le_of_opNorm_le h x).trans
    (mul_le_mul_of_nonneg_left hx ((norm_nonneg _).trans h))

/-- In arbitrary common orthogonal coordinates, graphs of linear maps at
operator distance at most ε have projections at distance at most ε.
The estimate is independent of both slopes. -/
theorem norm_starProjection_sub_le_of_graph
    (e : E ≃ₗᵢ[𝕜] WithLp 2 (X × Y)) {A B : X →L[𝕜] Y}
    (hP : ∀ v, v ∈ P ↔ (e v).snd = A (e v).fst)
    (hQ : ∀ v, v ∈ Q ↔ (e v).snd = B (e v).fst)
    (h : ‖A - B‖ ≤ ε) :
    ‖P.starProjection - Q.starProjection‖ ≤ ε :=
  norm_starProjection_sub_le_of_approx P Q ((norm_nonneg _).trans h)
    (approx_graph P Q e hP hQ h) (approx_graph Q P e hQ hP ((norm_sub_rev _ _).trans_le h))

omit [P.HasOrthogonalProjection] in
/-- The dimension of a graph in orthogonal coordinates is the dimension
of its first factor. -/
theorem finrank_eq_of_graph (e : E ≃ₗᵢ[𝕜] WithLp 2 (X × Y)) {A : X →L[𝕜] Y}
    (hP : ∀ v, v ∈ P ↔ (e v).snd = A (e v).fst) :
    Module.finrank 𝕜 P = Module.finrank 𝕜 X := by
  let F : P →ₗ[𝕜] X := (WithLp.fstL 2 𝕜 X Y).toLinearMap.comp
    (e.toLinearEquiv.toLinearMap.comp P.subtype)
  have hi : Function.Injective F := by
    intro v w hvw
    apply Subtype.ext
    apply e.injective
    apply WithLp.ofLp_injective
    refine Prod.ext hvw ?_
    exact ((hP v).mp v.property).trans
      ((congrArg A hvw).trans ((hP w).mp w.property).symm)
  have hs : Function.Surjective F := by
    intro x
    let v := e.symm (WithLp.toLp 2 (x, A x))
    have hv : e v = WithLp.toLp 2 (x, A x) := e.apply_symm_apply _
    have h : v ∈ P := (hP v).mpr (by rw [hv]; rfl)
    exact ⟨⟨v, h⟩, congrArg (fun z : WithLp 2 (X × Y) => z.fst) hv⟩
  exact (LinearEquiv.ofBijective F ⟨hi,hs⟩).finrank_eq

end Submodule
