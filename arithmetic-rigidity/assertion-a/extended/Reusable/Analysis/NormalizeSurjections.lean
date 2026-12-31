module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Compactness of finite-dimensional surjections modulo output coordinates

On inner product spaces, use the orthogonal complement of the kernel to
write a surjection in coordinates where both it and a right inverse have
norm at most one. Compactness of the pair preserves the right inverse in
the limit. Fixed coordinate changes then give the normed-space result.
-/

public section

open Filter Topology Module

namespace LinearMap

variable {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedAddCommGroup F]

section Inner
variable [InnerProductSpace 𝕜 E] [InnerProductSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

private theorem surjection_as_projection (L : E →ₗ[𝕜] F) (hs : Function.Surjective L) :
    ∃ (A : F →ₗ[𝕜] F) (T : E →L[𝕜] F) (S : F →L[𝕜] E),
      ‖T‖ ≤ 1 ∧ ‖S‖ ≤ 1 ∧ T.comp S = ContinuousLinearMap.id 𝕜 F ∧
        (A.comp L).toContinuousLinearMap = T := by
  have hr := LinearMap.range_eq_top.mpr hs
  have hd : finrank 𝕜 L.kerᗮ = finrank 𝕜 F := by
    have h₁ := L.ker.finrank_add_finrank_orthogonal
    have h₂ := L.finrank_range_add_finrank_ker
    rw [hr, finrank_top] at h₂
    omega
  let e : L.kerᗮ ≃ₗᵢ[𝕜] F :=
    ((stdOrthonormalBasis 𝕜 L.kerᗮ).reindex (finCongr hd)).repr.trans
      (stdOrthonormalBasis 𝕜 F).repr.symm
  let P := L.kerᗮ.orthogonalProjectionOnto
  let T := e.toContinuousLinearEquiv.toContinuousLinearMap.comp P
  let S := L.kerᗮ.subtypeL.comp e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  obtain ⟨M,hM⟩ := L.exists_rightInverse_of_surjective hr
  refine ⟨T.toLinearMap.comp M,T,S,?_,?_,?_,?_⟩
  · apply T.opNorm_le_bound zero_le_one
    intro x
    change ‖e (P x)‖ ≤ _
    rw [e.norm_map, one_mul]
    exact L.kerᗮ.norm_orthogonalProjectionOnto_apply_le x
  · apply S.opNorm_le_bound zero_le_one
    intro y
    change ‖e.symm y‖ ≤ _
    rw [e.symm.norm_map, one_mul]
  · ext y
    change e (P (e.symm y : E)) = y
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self, e.apply_symm_apply]
  · ext x
    change e (P (M (L x))) = e (P x)
    congr 1
    apply sub_eq_zero.mp
    rw [← map_sub]
    exact Submodule.orthogonalProjectionOnto_orthogonal_apply_eq_zero
      (LinearMap.sub_mem_ker_iff.mpr (LinearMap.congr_fun hM (L x)))

private theorem exists_normalized_subsequence_inner (L : ℕ → E →ₗ[𝕜] F)
    (hs : ∀ n, Function.Surjective (L n)) :
    ∃ (φ : ℕ → ℕ) (A : ℕ → F →ₗ[𝕜] F) (X : E →L[𝕜] F), StrictMono φ ∧
      Function.Surjective X ∧
      Tendsto (fun n => ((A n).comp (L (φ n))).toContinuousLinearMap) atTop (𝓝 X) := by
  choose A T S hT hS hid he using fun n => surjection_as_projection (L n) (hs n)
  have := FiniteDimensional.proper 𝕜 (E →L[𝕜] F)
  have := FiniteDimensional.proper 𝕜 (F →L[𝕜] E)
  have hc := (isCompact_closedBall (0 : E →L[𝕜] F) 1).prod
    (isCompact_closedBall (0 : F →L[𝕜] E) 1)
  obtain ⟨p,_,φ,hφ,hlim⟩ := hc.tendsto_subseq (x := fun n => (T n,S n)) (fun n => by
    exact ⟨Metric.mem_closedBall.mpr (by simpa using hT n),
      Metric.mem_closedBall.mpr (by simpa using hS n)⟩)
  refine ⟨φ,A ∘ φ,p.1,hφ,?_,?_⟩
  · have cm : Continuous (fun q : (E →L[𝕜] F) × (F →L[𝕜] E) => q.1.comp q.2) :=
      continuous_fst.clm_comp continuous_snd
    have hi : p.1.comp p.2 = ContinuousLinearMap.id 𝕜 F := by
      refine tendsto_nhds_unique ((cm.tendsto p).comp hlim) ?_
      simpa only [Function.comp_def, hid] using
        (tendsto_const_nhds (x := ContinuousLinearMap.id 𝕜 F) (f := (atTop : Filter ℕ)))
    exact fun y => ⟨p.2 y, DFunLike.congr_fun hi y⟩
  · simpa only [Function.comp_def, he] using (continuous_fst.tendsto p).comp hlim

end Inner

variable [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
  [FiniteDimensional 𝕜 E] [FiniteDimensional 𝕜 F]

/-- A sequence of surjective linear maps between fixed finite-dimensional
real or complex normed spaces has a subsequence which, after a change of
output coordinates at each index, converges in norm to a surjection.
No bound on the norms of the original maps or their sections is needed. -/
theorem exists_normalized_subsequence (L : ℕ → E →ₗ[𝕜] F)
    (hs : ∀ n, Function.Surjective (L n)) :
    ∃ (φ : ℕ → ℕ) (A : ℕ → F →ₗ[𝕜] F) (X : E →L[𝕜] F), StrictMono φ ∧
      Function.Surjective X ∧
      Tendsto (fun n => ((A n).comp (L (φ n))).toContinuousLinearMap) atTop (𝓝 X) := by
  let H := EuclideanSpace 𝕜 (Fin (finrank 𝕜 E))
  let G := EuclideanSpace 𝕜 (Fin (finrank 𝕜 F))
  let e : E ≃L[𝕜] H := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let f : F ≃L[𝕜] G := ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  let L' (n : ℕ) : H →ₗ[𝕜] G := f.toLinearEquiv.toLinearMap.comp
    ((L n).comp e.symm.toLinearEquiv.toLinearMap)
  have hs' (n : ℕ) : Function.Surjective (L' n) :=
    f.surjective.comp ((hs n).comp e.symm.surjective)
  obtain ⟨φ,A,X,hφ,hX,hl⟩ := exists_normalized_subsequence_inner L' hs'
  let B (n : ℕ) := f.symm.toLinearEquiv.toLinearMap.comp
    ((A n).comp f.toLinearEquiv.toLinearMap)
  let C (T : H →L[𝕜] G) := f.symm.toContinuousLinearMap.comp (T.comp e.toContinuousLinearMap)
  have hc : Continuous C := continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  refine ⟨φ,B,C X,hφ,f.symm.surjective.comp (hX.comp e.surjective),?_⟩
  refine ((hc.tendsto X).comp hl).congr' (Eventually.of_forall ?_)
  intro n
  ext x
  change f.symm (A n (f (L (φ n) (e.symm (e x))))) = f.symm (A n (f (L (φ n) x)))
  rw [e.symm_apply_apply]

end LinearMap
