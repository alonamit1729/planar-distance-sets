module

public import Reusable.Analysis.TwoPlaneProjection

/-!
# Simultaneous splitting from a single spectral gap

The subspaces carry the induced norm, so restriction to either one
costs no further factor in the norm of the operator.
-/

public section
open RCLike
open scoped ComplexConjugate
namespace LinearEquiv

variable {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [RCLike K]

private theorem first_proj (M : E →L[ℝ] E) (e : E ≃ₗ[ℝ] K × K)
    {z w : K} (h : ∀ x, e (M x) = (z * (e x).1, w * (e x).2))
    {A : ℝ} (hM : ‖M‖ ≤ A) (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ A)
    (hd : 1 ≤ A * |‖z‖ - ‖w‖|) (x : E) :
    ‖e.symm ((e x).1, 0)‖ ≤ 48*A^8*‖x‖ := by
  have hA := (norm_nonneg M).trans hM
  apply M.norm_two_summand_projection_le e h hM hz hw _ _ x
  · exact hd.trans (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) hA)
  · have hh := abs_norm_sub_norm_le z (conj w)
    rw [norm_conj] at hh
    exact hd.trans (mul_le_mul_of_nonneg_left hh hA)

private theorem split_restrict (P : Submodule ℝ E) (f : P ≃ₗ[ℝ] K)
    (N : E →L[ℝ] E) (u : K)
    (h : ∀ x : P, (f.symm (u*f x) : E) = N x) :
    ∃ B : P →L[ℝ] P, ‖B‖ ≤ ‖N‖ ∧ ∀ x, f (B x) = u*f x := by
  let b := N.toLinearMap.comp P.subtype
  have hb : ∀ x, b x ∈ P := fun x => by
    change N x ∈ P
    rw [← h x]
    exact Submodule.coe_mem _
  let c := b.codRestrict P hb
  have hc : ∀ x, ‖c x‖ ≤ ‖N‖*‖x‖ := fun x => N.le_opNorm (x:E)
  refine ⟨c.mkContinuous ‖N‖ hc, LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _, ?_⟩
  intro x
  apply f.eq_symm_apply.mp
  exact Subtype.ext (h x).symm

/-- If one operator separates the moduli of the two scalar actions,
split the coordinates into actual invariant subspaces with a controlled
norm bound. Every diagonal action in the same coordinates restricts
with no further norm loss. This includes real lines and complex planes. -/
theorem exists_controlled_prod_decomposition (e : E ≃ₗ[ℝ] K × K)
    (M : E →L[ℝ] E) {z w : K}
    (h : ∀ x, e (M x) = (z * (e x).1, w * (e x).2))
    {A : ℝ} (hM : ‖M‖ ≤ A) (hz : ‖z‖ ≤ A) (hw : ‖w‖ ≤ A)
    (hd : 1 ≤ A * |‖z‖ - ‖w‖|) :
    ∃ (P Q : Submodule ℝ E) (s : E ≃ₗ[ℝ] P × Q) (f : P ≃ₗ[ℝ] K) (g : Q ≃ₗ[ℝ] K),
      (∀ x, e x = (f (s x).1, g (s x).2)) ∧
      (∀ x, ((s x).1 : E) + ((s x).2 : E) = x) ∧
      (∀ x, ‖s x‖ ≤ 48*A^8*‖x‖) ∧
      ∀ (N : E →L[ℝ] E) (u v : K), (∀ x, e (N x) = (u * (e x).1, v * (e x).2)) →
        ∃ (B : P →L[ℝ] P) (C : Q →L[ℝ] Q), ‖B‖ ≤ ‖N‖ ∧ ‖C‖ ≤ ‖N‖ ∧
          (∀ x, f (B x) = u*f x) ∧ (∀ y, g (C y) = v*g y) ∧
          ∀ x, s (N x) = (B (s x).1, C (s x).2) := by
  let i := e.symm.toLinearMap.comp (LinearMap.inl ℝ K K)
  let j := e.symm.toLinearMap.comp (LinearMap.inr ℝ K K)
  let a := LinearEquiv.ofInjective i (e.symm.injective.comp LinearMap.inl_injective)
  let b := LinearEquiv.ofInjective j (e.symm.injective.comp LinearMap.inr_injective)
  let s := e.trans (a.prodCongr b)
  have ha (x : K) : e (a x) = (x,0) := e.apply_symm_apply _
  have hb (x : K) : e (b x) = (0,x) := e.apply_symm_apply _
  refine ⟨i.range,j.range,s,a.symm,b.symm,?_,?_,?_,?_⟩
  · intro x
    change e x = (a.symm (a (e x).1), b.symm (b (e x).2))
    rw [a.symm_apply_apply, b.symm_apply_apply]
  · intro x
    apply e.injective
    change e ((a (e x).1:E) + (b (e x).2:E)) = _
    rw [map_add,ha,hb]
    simp
  · intro x
    refine norm_prod_le_iff.mpr ⟨first_proj M e h hM hz hw hd x,?_⟩
    let r := e.trans (LinearEquiv.prodComm ℝ K K)
    have hr (y : E) : r (M y) = (w*(r y).1,z*(r y).2) := by
      simp only [r, trans_apply, prodComm_apply, h, Prod.swap_prod_mk, Prod.fst_swap,
        Prod.snd_swap]
    rw [abs_sub_comm] at hd
    exact first_proj M r hr hM hw hz hd x
  · intro N u v hn
    obtain ⟨B,hB,hf⟩ := split_restrict i.range a.symm N u (by
      intro x
      apply e.injective
      have hx := ha (a.symm x)
      rw [a.apply_symm_apply] at hx
      change e (a _) = _
      rw [ha,hn,hx,mul_zero])
    obtain ⟨C,hC,hg⟩ := split_restrict j.range b.symm N v (by
      intro x
      apply e.injective
      have hx := hb (b.symm x)
      rw [b.apply_symm_apply] at hx
      change e (b _) = _
      rw [hb,hn,hx,mul_zero])
    refine ⟨B,C,hB,hC,hf,hg,?_⟩
    intro x
    apply (a.symm.prodCongr b.symm).injective
    apply Prod.ext
    · change a.symm (a (e (N x)).1) = a.symm (B (a (e x).1))
      rw [hf,a.symm_apply_apply,a.symm_apply_apply,hn]
    · change b.symm (b (e (N x)).2) = b.symm (C (b (e x).2))
      rw [hg,b.symm_apply_apply,b.symm_apply_apply,hn]

end LinearEquiv
