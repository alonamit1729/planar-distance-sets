module

public import Reusable.Analysis.NormPerturbation

/-!
# Simultaneous changes of coordinates on a finite sum

When each change of coordinates is expanding with a common upper bound,
the same is true for the resulting change on a Euclidean sum. This
also gives estimates for a family of lower triangular operators with
a specified approximation to each conjugated diagonal block.
-/

public section

open WithLp PiLp Finset

namespace LinearIsometryEquiv

variable {𝕜 ι E : Type*} [NontriviallyNormedField 𝕜]
  [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {A : ι → Type*} [∀ i, NormedAddCommGroup (A i)] [∀ i, NormedSpace 𝕜 (A i)]
  {X : ι → Type*} [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace 𝕜 (X i)]

set_option maxHeartbeats 900000 in
/-- Combine the coordinate maps `S` after an isometric decomposition `U`.
This one choice transports all operators `N` that are lower triangular
in `U`. If the diagonal blocks agree with `D` after transport up to
error `δ`, the approximation on each diagonal block retains that same
error, independently of the upper norm bound `C` and the number of blocks. -/
theorem exists_block_transport (U : E ≃ₗᵢ[𝕜] PiLp 2 A)
    (S : ∀ i, A i ≃ₗ[𝕜] X i) {C : ℝ} (hC : 0 ≤ C)
    (hs : ∀ i x, ‖x‖ ≤ ‖S i x‖ ∧ ‖S i x‖ ≤ C * ‖x‖) :
    ∃ R : E ≃L[𝕜] PiLp 2 X,
      (∀ x i, R x i = S i (U x i)) ∧
      (∀ x, ‖x‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ C * ‖x‖) ∧
      ∀ (N : E →L[𝕜] E) (B : ∀ i j, A j →L[𝕜] A i)
        (D : ∀ i, X i →L[𝕜] X i) {δ : ℝ},
        0 ≤ δ → (∀ i j, i < j → B i j = 0) →
        (∀ x i, U (N x) i = ∑ j, B i j (U x j)) →
        (∀ i x, ‖S i (B i i x) - D i (S i x)‖ ≤ δ * ‖S i x‖) →
        ∃ M P : PiLp 2 X →L[𝕜] PiLp 2 X,
          (∀ x, M (R x) = R (N x)) ∧
          (∀ x i, P x i = D i (x i)) ∧
          ‖M‖ ≤ C * ‖N‖ ∧
          (∀ i j v, M (single 2 j v) i = S i (B i j ((S j).symm v))) ∧
          (∀ i j, j < i → ∀ v, ‖(M-P) (single 2 j v) i‖ ≤ C * ‖N‖ * ‖v‖) ∧
          (∀ i j, i ≤ j → ∀ v, ‖(M-P) (single 2 j v) i‖ ≤ δ * ‖v‖) := by
  let e := U.toLinearEquiv.trans ((WithLp.linearEquiv 2 𝕜 _).trans
    ((LinearEquiv.piCongrRight S).trans (WithLp.linearEquiv 2 𝕜 _).symm))
  have he (x : E) : ‖x‖ ≤ ‖e x‖ ∧ ‖e x‖ ≤ C * ‖x‖ := by
    have h := norm_bounds_of_forall_coord (x := U x) (y := e x) zero_le_one hC
      (fun i => ⟨(one_mul _).le.trans (hs i (U x i)).1, (hs i (U x i)).2⟩)
    rwa [one_mul, U.norm_map] at h
  have hei (y : PiLp 2 X) : ‖e.symm y‖ ≤ 1 * ‖y‖ := by
    rw [one_mul]
    exact (he (e.symm y)).1.trans_eq (by rw [e.apply_symm_apply])
  let R := e.toContinuousLinearEquivOfBounds C 1 (fun x => (he x).2) hei
  have hR (x : E) (i) : R x i = S i (U x i) := rfl
  have hb (x : E) : ‖x‖ ≤ ‖R x‖ ∧ ‖R x‖ ≤ C * ‖x‖ := he x
  refine ⟨R,hR,hb,?_⟩
  intro N B D δ hδ htri hact herr
  let M := R.toContinuousLinearMap.comp (N.comp R.symm.toContinuousLinearMap)
  let P := (continuousLinearEquiv 2 𝕜 X).symm.toContinuousLinearMap.comp
    (.pi fun i => (D i).comp (proj 2 X i))
  have hP (x : PiLp 2 X) (i) : P x i = D i (x i) := rfl
  have hM (x : E) : M (R x) = R (N x) := by
    change R (N (R.symm (R x))) = _
    rw [R.symm_apply_apply]
  have hnorm : ‖M‖ ≤ C * ‖N‖ := by
    apply M.opNorm_le_bound (mul_nonneg hC (norm_nonneg _))
    intro y
    obtain ⟨x,rfl⟩ := R.surjective y
    rw [hM, mul_assoc]
    exact (hb _).2.trans (mul_le_mul_of_nonneg_left ((N.le_opNorm x).trans
      (mul_le_mul_of_nonneg_left (hb x).1 (norm_nonneg _))) hC)
  have hcol (i j : ι) (v : X j) : M (single 2 j v) i = S i (B i j ((S j).symm v)) := by
    let y := single 2 (β := X) j v
    have hy (k : ι) : U (R.symm y) k = (S k).symm (y k) := by
      apply (S k).injective
      rw [(S k).apply_symm_apply, ← hR, R.apply_symm_apply]
    change R (N (R.symm y)) i = _
    rw [hR, hact, sum_eq_single_of_mem j (mem_univ j)]
    · rw [hy, show y j = v from single_eq_same _ _ _]
    · intro k _ hk
      rw [hy, show y k = 0 from single_eq_of_ne _ hk _, _root_.map_zero, _root_.map_zero]
  refine ⟨M,P,hM,hP,hnorm,hcol,?_,?_⟩
  · intro i j hij v
    rw [_root_.sub_apply, PiLp.sub_apply, hP, single_eq_of_ne _ hij.ne', _root_.map_zero, sub_zero]
    refine (norm_apply_le _ _).trans ((M.le_opNorm _).trans ?_)
    rw [norm_single]
    exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)
  · intro i j hij v
    rw [_root_.sub_apply, PiLp.sub_apply, hP, hcol]
    rcases hij.eq_or_lt with rfl | h
    · rw [single_eq_same]
      simpa only [LinearEquiv.apply_symm_apply] using herr i ((S i).symm v)
    · rw [single_eq_of_ne _ h.ne, _root_.map_zero, htri i j h, _root_.zero_apply, _root_.map_zero,
        sub_zero, norm_zero]
      exact mul_nonneg hδ (norm_nonneg _)

end LinearIsometryEquiv
