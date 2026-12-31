module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# A basis of bounded coordinates from a finite spanning set

Maximizing the determinant over columns of a finite spanning set gives a
basis in which every vector of the set has coordinates of norm at most one.
In a real inner product space this simultaneously preserves the absolute
width in all directions up to a factor of the dimension.
-/

public section

open Module Submodule
open scoped RealInnerProductSpace

namespace Finset

/-- A finite spanning set over a normed field contains a basis in whose
coordinates every member of the set lies in the closed unit polydisc. -/
theorem exists_basis_norm_repr_le_one {𝕜 E : Type*} [NormedField 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [FiniteDimensional 𝕜 E] {d : ℕ} (V : Finset E)
    (hd : finrank 𝕜 E = d) (h : span 𝕜 (V : Set E) = ⊤) :
    ∃ β : Basis (Fin d) 𝕜 E, (∀ i, β i ∈ V) ∧ ∀ x ∈ V, ∀ i, ‖β.repr x i‖ ≤ 1 := by
  classical
  obtain ⟨t, ht, hsp, hli⟩ := exists_linearIndependent 𝕜 (V : Set E)
  have htop : ⊤ ≤ span 𝕜 (Set.range ((↑) : t → E)) := by
    rw [Subtype.range_coe, hsp, h]
  let b := Basis.mk hli htop
  let := FiniteDimensional.fintypeBasisIndex b
  let e := b.reindex (Fintype.equivFinOfCardEq ((finrank_eq_card_basis b).symm.trans hd))
  have he (i : Fin d) : e i ∈ V := by
    simp only [e, Basis.reindex_apply, b, Basis.coe_mk]
    exact ht (Subtype.property _)
  let col : (Fin d → V) → Fin d → E := fun a i => a i
  let e₀ : Fin d → V := fun i => ⟨e i, he i⟩
  obtain ⟨a, -, ha⟩ := exists_max_image univ (fun q => ‖e.det (col q)‖)
    ⟨e₀, mem_univ _⟩
  have hpos : 0 < ‖e.det (col a)‖ := by
    refine lt_of_lt_of_le ?_ (ha e₀ (mem_univ _))
    change 0 < ‖e.det e‖
    rw [Basis.det_self, norm_one]
    exact zero_lt_one
  obtain ⟨hi, hs⟩ := e.is_basis_iff_det.mpr (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hpos))
  refine ⟨Basis.mk hi hs.ge, ?_, ?_⟩
  · intro i
    rw [Basis.coe_mk]
    exact (a i).property
  intro x hx i
  have hu : col (Function.update a i ⟨x, hx⟩) = Function.update (col a) i x := by
    funext j
    by_cases hj : j = i
    · simp [hj, col]
    · simp [Function.update_of_ne hj, col]
  have hc := ha (Function.update a i ⟨x, hx⟩) (mem_univ _)
  rw [hu] at hc
  have hd' := LinearMap.congr_fun (e.det_smul_mk_coord_eq_det_update hi hs.ge i) x
  rw [LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply,
    MultilinearMap.toLinearMap_apply] at hd'
  apply le_of_mul_le_mul_left _ hpos
  rw [mul_one, ← norm_mul, hd']
  exact hc

/-- A finite set with absolute projection at least `w` in every unit direction
contains a basis whose absolute projection in each direction is at least
`w` divided by the dimension. -/
theorem exists_basis_of_projection_width {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {d : ℕ} (V : Finset E)
    (hd : finrank ℝ E = d) {w : ℝ} (hw : 0 < w)
    (h : ∀ u : E, ‖u‖ = 1 → ∃ v ∈ V, w ≤ |⟪u, v⟫|) :
    ∃ β : Basis (Fin d) ℝ E, (∀ i, β i ∈ V) ∧
      ∀ u : E, ‖u‖ = 1 → ∃ i, w ≤ (d : ℝ) * |⟪u, β i⟫| := by
  have hsp : span ℝ (V : Set E) = ⊤ := by
    apply orthogonal_eq_bot_iff.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra hx'
    have he : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx')]
    obtain ⟨v, hv, hv'⟩ := h _ he
    have hz := (mem_orthogonal' _ x).mp hx v (subset_span hv)
    rw [real_inner_smul_left, hz, mul_zero, abs_zero] at hv'
    exact hw.not_ge hv'
  obtain ⟨β, hβ, hc⟩ := V.exists_basis_norm_repr_le_one hd hsp
  refine ⟨β, hβ, ?_⟩
  intro u hu
  obtain ⟨v, hv, hp⟩ := h u hu
  have hm : w ≤ ∑ i, |⟪u, β i⟫| := by
    refine hp.trans ?_
    conv_lhs => rw [← β.sum_repr v, inner_sum]
    refine (abs_sum_le_sum_abs ..).trans (sum_le_sum ?_)
    intro i _
    rw [real_inner_smul_right, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) ((Real.norm_eq_abs _).symm.le.trans (hc v hv i))
  have hn : (univ : Finset (Fin d)).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hm
    exact hw.not_ge hm
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun j => |⟪u, β j⟫|) hn
  refine ⟨i, hm.trans ((sum_le_sum hi).trans_eq ?_)⟩
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

end Finset
