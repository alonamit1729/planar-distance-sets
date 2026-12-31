module

public import Reusable.Analysis.MaximalBasis

/-!
# Wide differences within color classes

If the directions of a sample avoid covers by few short intervals,
approximating the sample and then partitioning the approximants into
few classes leaves a simultaneous, linearly independent set of wide
differences of approximants within classes.
-/

public section

open Module
open scoped RealInnerProductSpace
namespace Finset

/-- Suppose that for each unit vector, the projection of `Z` cannot
be covered by as many intervals of radius `ε + δ` as there are colors
on `X`. If the translated image of `X` under `z` approximates every point
of `Z` to within `δ`, then same-color pairs in `X` can be chosen with
independent image differences and absolute projection at least
`ε` divided by the dimension in every direction. -/
theorem exists_wide_pairs_of_no_projected_cover {E G κ : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq κ]
    {d : ℕ} (X : Finset G) (Z : Finset E) (z : G → E) (c : G → κ) (o : E)
    (hd : finrank ℝ E = d) {ε δ : ℝ} (hε : 0 < ε)
    (hclose : ∀ t ∈ Z, ∃ x ∈ X, ‖t - (o + z x)‖ ≤ δ)
    (h : ∀ u : E, ‖u‖ = 1 → ∀ S : Finset ℝ, S.card ≤ (X.image c).card →
      ∃ t ∈ Z, ∀ a ∈ S, ε + δ < |⟪u, t⟫ - a|) :
    ∃ x y : Fin d → G, (∀ i, x i ∈ X ∧ y i ∈ X ∧ c (x i) = c (y i)) ∧
      LinearIndependent ℝ (fun i => z (x i) - z (y i)) ∧
      ∀ u : E, ‖u‖ = 1 → ∃ i, ε ≤ (d : ℝ) * |⟪u, z (x i) - z (y i)⟫| := by
  classical
  let C := X.image c
  have hf (j : C) : ∃ x ∈ X, c x = j.val := mem_image.mp j.property
  choose f hfx hfc using hf
  let P := (X ×ˢ X).filter fun q => c q.1 = c q.2
  let V := P.image (fun q => z q.1 - z q.2)
  have hv (u : E) (hu : ‖u‖ = 1) : ∃ v ∈ V, ε ≤ |⟪u, v⟫| := by
    let g (j : C) := ⟪u, o + z (f j)⟫
    obtain ⟨t, ht, hc⟩ := h u hu (C.attach.image g) (card_image_le.trans_eq card_attach)
    obtain ⟨x, hx, hx'⟩ := hclose t ht
    let j : C := ⟨c x, mem_image_of_mem c hx⟩
    have hj : (x, f j) ∈ P :=
      mem_filter.mpr ⟨mem_product.mpr ⟨hx, hfx j⟩, (hfc j).symm⟩
    refine ⟨_, mem_image_of_mem _ hj, ?_⟩
    have hl := hc (g j) (mem_image_of_mem g (mem_attach C j))
    have he : ⟪u, t⟫ - g j = ⟪u, t - (o + z x)⟫ + ⟪u, z x - z (f j)⟫ := by
      unfold g
      rw [← inner_sub_right, ← inner_add_right,
        ← add_sub_add_left_eq_sub (z x) (z (f j)) o, sub_add_sub_cancel]
    have hb := abs_real_inner_le_norm u (t - (o + z x))
    rw [hu, one_mul] at hb
    rw [he, add_comm ε δ] at hl
    by_contra! hh
    exact hl.not_ge ((abs_add_le _ _).trans (add_le_add (hb.trans hx') hh.le))
  obtain ⟨β, hβ, hu⟩ := V.exists_basis_of_projection_width hd hε hv
  have hpair (i) : ∃ x y, (x ∈ X ∧ y ∈ X ∧ c x = c y) ∧ z x - z y = β i := by
    obtain ⟨⟨x,y⟩,hp,he⟩ := mem_image.mp (hβ i)
    obtain ⟨hxy,hc⟩ := mem_filter.mp hp
    exact ⟨x,y,⟨(mem_product.mp hxy).1,(mem_product.mp hxy).2,hc⟩,he⟩
  choose x y hp he using hpair
  refine ⟨x, y, hp, ?_, ?_⟩
  · simp_rw [he]
    exact β.linearIndependent
  · simp_rw [he]
    exact hu

end Finset
