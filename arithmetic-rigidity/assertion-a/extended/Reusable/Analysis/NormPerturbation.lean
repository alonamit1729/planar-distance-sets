module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Tactic.Linarith

/-!
# Stability of two-sided norm estimates

Two-sided norm estimates on each component give the same estimates on a
finite Euclidean sum, even for components with differing norms. An operator
with these estimates in finite dimension remains invertible under a
perturbation smaller than the lower bound, with sharp norm control.
-/

@[expose] public section

/-- Combine simultaneous upper and lower bounds with no dimensional loss. -/
theorem PiLp.norm_bounds_of_forall_coord {ι : Type*} [Fintype ι]
    {E F : ι → Type*} [∀ i, SeminormedAddCommGroup (E i)] [∀ i, SeminormedAddCommGroup (F i)]
    {c C : ℝ} (hc : 0 ≤ c) (hC : 0 ≤ C) {x : PiLp 2 E} {y : PiLp 2 F}
    (h : ∀ i, c * ‖x i‖ ≤ ‖y i‖ ∧ ‖y i‖ ≤ C * ‖x i‖) :
    c * ‖x‖ ≤ ‖y‖ ∧ ‖y‖ ≤ C * ‖x‖ := by
  constructor
  · rw [← sq_le_sq₀ (mul_nonneg hc (norm_nonneg _)) (norm_nonneg _), mul_pow,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hc (norm_nonneg _)) (h i).1 _
  · rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _)), mul_pow,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (h i).2 _

/-- A small perturbation of an endomorphism bounded above and below
is invertible, with explicit estimates on both operator norms. -/
theorem ContinuousLinearMap.exists_equiv_of_norm_sub_le
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    {A B : E →L[𝕜] E} {c C ε : ℝ} (hc : ε < c) (hC : 0 ≤ C)
    (hA : ∀ x, c * ‖x‖ ≤ ‖A x‖ ∧ ‖A x‖ ≤ C * ‖x‖) (hB : ‖B - A‖ ≤ ε) :
    ∃ e : E ≃L[𝕜] E, e.toContinuousLinearMap = B ∧
      ‖B‖ ≤ C + ε ∧ ‖e.symm.toContinuousLinearMap‖ ≤ (c - ε)⁻¹ := by
  have hp := sub_pos.mpr hc
  have h (x : E) : (c - ε) * ‖x‖ ≤ ‖B x‖ ∧ ‖B x‖ ≤ (C + ε) * ‖x‖ := by
    have hd : ‖B x - A x‖ ≤ ε * ‖x‖ :=
      ((B - A).le_opNorm x).trans (mul_le_mul_of_nonneg_right hB (norm_nonneg _))
    have ht := norm_sub_norm_le (A x) (B x)
    rw [norm_sub_rev] at ht
    constructor
    · linarith only [(hA x).1, ht, hd]
    · linarith only [(hA x).2, norm_sub_norm_le (B x) (A x), hd]
  have hi : Function.Injective B.toLinearMap := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    change B x = 0 at hx
    by_contra hne
    have hu := (h x).1
    rw [hx, norm_zero] at hu
    exact (mul_pos hp (norm_pos_iff.mpr hne)).not_ge hu
  let e := (LinearEquiv.ofInjectiveEndo B.toLinearMap hi).toContinuousLinearEquiv
  refine ⟨e, rfl, B.opNorm_le_bound (add_nonneg hC ((norm_nonneg _).trans hB))
    (fun x => (h x).2), ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hp.le)
  intro y
  rw [le_inv_mul_iff₀ hp]
  exact (h (e.symm y)).1.trans_eq (congrArg norm (e.apply_symm_apply y))
