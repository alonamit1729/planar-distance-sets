module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Small balls under expansion and Euclidean bounds from row tests

The scalar functional test under a change of norm needs only a
contractive inverse. The forward operator estimate uses the square root
of the output dimension. Neither test needs a choice of extremal vector.
-/

public section

open Real Finset

/-- An expanding linear equivalence preserves a uniform upper bound for
the mass of closed balls in all unit scalar projections. The sample may
have repeated values. -/
theorem Finset.card_scalar_ball_le_of_expanding_equiv
    {𝕜 E F Y : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]
    [NormedSpace 𝕜 E] [NormedSpace 𝕜 F] (S : Finset Y) (w : Y → E)
    (A : E ≃L[𝕜] F) (ha : ∀ x, ‖A.symm x‖ ≤ ‖x‖) {r K : ℝ} (hr : 0 ≤ r)
    (hs : ∀ f : E →L[𝕜] 𝕜, ‖f‖ = 1 → ∀ c : 𝕜,
      ((S.filter fun y => ‖f (w y)-c‖ ≤ r).card:ℝ) ≤ K)
    (g : F →L[𝕜] 𝕜) (hg : ‖g‖ = 1) (b : 𝕜) :
    ((S.filter fun y => ‖g (A (w y))-b‖ ≤ r).card:ℝ) ≤ K := by
  let f := g.comp A.toContinuousLinearMap
  have hge : 1 ≤ ‖f‖ := by
    rw [← hg]
    apply g.opNorm_le_bound (norm_nonneg _)
    intro x
    have h := (f.le_opNorm (A.symm x)).trans (mul_le_mul_of_nonneg_left (ha x) (norm_nonneg _))
    change ‖g (A (A.symm x))‖ ≤ _ at h
    rwa [A.apply_symm_apply] at h
  have hp := zero_lt_one.trans_le hge
  let u : 𝕜 := (‖f‖:𝕜)⁻¹
  have hu : ‖u‖ = ‖f‖⁻¹ := by
    unfold u
    rw [norm_inv, RCLike.norm_ofReal, abs_of_nonneg hp.le]
  have hun : ‖u • f‖ = 1 := by rw [norm_smul, hu, inv_mul_cancel₀ hp.ne']
  refine le_trans ?_ (hs (u • f) hun (u • b))
  refine Nat.cast_le.mpr (card_le_card (fun x hx => ?_))
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨h₁,?_⟩
  rw [smul_apply, ← smul_sub, norm_smul, hu, inv_mul_le_iff₀ hp]
  exact h₂.trans (le_mul_of_one_le_left hr hge)

namespace EuclideanSpace

variable {ι κ 𝕜 : Type*} [Fintype ι] [Fintype κ] [RCLike 𝕜]

/-- The inverse change from Euclidean coordinates to the sup norm is contractive. -/
theorem norm_equiv_le_sup_bound (x : EuclideanSpace 𝕜 ι) : ‖equiv ι 𝕜 x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (PiLp.norm_apply_le x)

/-- A uniform pointwise bound controls the Euclidean norm. -/
theorem norm_le_sqrt_card_mul_of_coord_le (x : EuclideanSpace 𝕜 ι) {C : ℝ}
    (hC : 0 ≤ C) (hc : ∀ i, ‖x i‖ ≤ C) : ‖x‖ ≤ √(Fintype.card ι) * C := by
  refine ((basisFun ι 𝕜).norm_le_card_mul_iSup_norm_inner x).trans
    (mul_le_mul_of_nonneg_left (Real.iSup_le (fun i => ?_) hC) (sqrt_nonneg _))
  rw [basisFun_inner]
  exact hc i

/-- Transfer bounds for the individual rows in the sup norm to an operator
between two Euclidean spaces. The input dimension does not enter. -/
theorem opNorm_le_sqrt_card_mul_of_rows
    (A : (ι → 𝕜) →L[𝕜] (κ → 𝕜)) {C : ℝ} (hC : 0 ≤ C)
    (hrow : ∀ i, ‖(ContinuousLinearMap.proj i : (κ → 𝕜) →L[𝕜] 𝕜).comp A‖ ≤ C) :
    ‖(equiv κ 𝕜).symm.toContinuousLinearMap.comp
      (A.comp (equiv ι 𝕜).toContinuousLinearMap)‖ ≤ √(Fintype.card κ) * C := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (sqrt_nonneg _) hC)
  intro x
  rw [mul_assoc]
  apply norm_le_sqrt_card_mul_of_coord_le _ (mul_nonneg hC (norm_nonneg _))
  intro i
  let f := (ContinuousLinearMap.proj i : (κ → 𝕜) →L[𝕜] 𝕜).comp A
  exact (f.le_opNorm (equiv ι 𝕜 x)).trans
    (mul_le_mul (hrow i) (norm_equiv_le_sup_bound x) (norm_nonneg _) hC)

end EuclideanSpace
