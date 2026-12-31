module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A projection obstruction for a union of translates of a zonotope
-/

public section
open Finset
open scoped RealInnerProductSpace


/-- If every unit projection requires more intervals than the number of
centers, the generators of a thickened zonotope cover must span a
definite width in at least one coordinate for every nonzero functional.
The coefficients may be real and their representation need not be unique. -/
theorem Set.exists_generator_of_no_projected_cover {E α ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype α] [Fintype ι] (X : Set E)
    (a : α → E) (N : ι → ℝ) (β : ι → E) {ρ ε r : ℝ}
    (hd : ρ + Fintype.card ι * ε ≤ r)
    (hc : ∀ x ∈ X, ∃ b : α, ∃ c : ι → ℝ, (∀ i, |c i| ≤ N i) ∧
      ‖x - (a b + ∑ i, c i • β i)‖ ≤ ρ)
    (hX : ∀ v : E, ‖v‖ = 1 → ∀ S : Finset ℝ, S.card ≤ Fintype.card α →
      ∃ x ∈ X, ∀ t ∈ S, r < |⟪v, x⟫ - t|) (u : E) (hu : ‖u‖ ≠ 0) :
    ∃ i, ε * ‖u‖ ≤ N i * |⟪u, β i⟫| := by
  classical
  let v := ‖u‖⁻¹ • u
  have hp := (norm_nonneg u).lt_of_ne (Ne.symm hu)
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖u‖⁻¹ • u from rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hu]
  obtain ⟨x,hx,hfar⟩ := hX v hv (Finset.univ.image fun b => ⟪v, a b⟫)
    (Finset.card_image_le.trans_eq Finset.card_univ)
  obtain ⟨b,c,hc',he⟩ := hc x hx
  have hf := hfar _ (Finset.mem_image_of_mem (fun b => ⟪v, a b⟫) (Finset.mem_univ b))
  have hsmall := abs_real_inner_le_norm v (x - (a b + ∑ i, c i • β i))
  rw [hv,one_mul] at hsmall
  by_contra! h
  have hsum : |∑ i, c i * ⟪v, β i⟫| ≤ Fintype.card ι * ε := by
    apply (abs_sum_le_sum_abs ..).trans
    have hh (i : ι) : |c i * ⟪v, β i⟫| ≤ ε := by
      rw [abs_mul]
      apply (mul_le_mul_of_nonneg_right (hc' i) (abs_nonneg _)).trans
      dsimp only [v]
      rw [real_inner_smul_left,abs_mul,abs_of_pos (inv_pos.mpr hp),
        inv_mul_eq_div,←mul_div_assoc,div_le_iff₀ hp]
      exact (h i).le
    simpa only [sum_const,card_univ,nsmul_eq_mul] using sum_le_sum (s := Finset.univ) (fun i _ => hh i)
  apply hf.not_ge
  apply le_trans _ hd
  have hrepr : ⟪v, x⟫ - ⟪v, a b⟫ =
      ⟪v, x - (a b + ∑ i, c i • β i)⟫ + ∑ i, c i * ⟪v, β i⟫ := by
    rw [inner_sub_right, inner_add_right, inner_sum]
    simp_rw [real_inner_smul_right]
    rw [←sub_sub,sub_add_cancel]
  rw [hrepr]
  exact (abs_add_le _ _).trans (add_le_add (hsmall.trans he) hsum)

