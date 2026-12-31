module

public import Reusable.Analysis.AnchorScale
public import Reusable.Analysis.ComplexGrid
import Mathlib.Tactic.Linarith

/-!
# Quantizing a complex number at relative precision

Keep the dyadic level of the modulus, then use a square grid of side
`ε/8` times the lower endpoint of its dyadic range. A relative disk of
radius `ε/128` intersects at most three levels and at most sixteen cells
per level. Any nonzero representative of an intersected cell determines
the centre of the disk to relative precision `ε`.
-/

public section
open Finset
open AnchorScale (index index_bounds)

namespace Complex

/-- A dyadic modulus level and the square grid index at that scale.
The label of zero is defined but no approximation is required there. -/
@[expose] noncomputable def relativeGrid (ε : ℝ) (z : ℂ) : ℤ × (Fin 2 → ℤ) :=
  (index ‖z‖, Real.gridIndex 0 (ε/8 * (2 : ℝ)^index ‖z‖) (planeCoords z))

private theorem level_le_add_one {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (h : x ≤ 2*y) :
    index x ≤ index y + 1 := by
  by_contra hn
  have hpow := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 from one_le_two)
    (show index y + 2 ≤ index x by omega)
  rw [zpow_add₀ two_ne_zero, zpow_two] at hpow
  linarith only [h, hpow, (index_bounds hx).1, (index_bounds hy).2]

private theorem relative_bounds {z u : ℂ} {ε : ℝ} (he' : ε ≤ 1) (hu : u ≠ 0)
    (h : ‖z-u‖ ≤ ε/128 * ‖u‖) :
    index ‖z‖ ∈ Icc (index ‖u‖ - 1) (index ‖u‖ + 1) ∧
      ‖u‖ ≤ 4 * (2 : ℝ)^index ‖z‖ := by
  have h₀ := norm_pos_iff.mpr hu
  have hs := mul_le_mul_of_nonneg_right he' h₀.le
  have hm := norm_le_norm_sub_add u z
  rw [norm_sub_rev u z] at hm
  have h₁ : ‖u‖ ≤ 2 * ‖z‖ := by linarith only [h,hm,hs,h₀]
  have h₂ : ‖z‖ ≤ 2 * ‖u‖ := by linarith only [h,hs,h₀,norm_le_norm_sub_add z u]
  have hz : 0 < ‖z‖ := by linarith only [h₁,h₀]
  refine ⟨mem_Icc.mpr ⟨?_,level_le_add_one hz h₀ h₂⟩,?_⟩
  · exact sub_le_iff_le_add.mpr (level_le_add_one h₀ hz h₁)
  · linarith only [h₁,(index_bounds hz).2]

/-- A nonzero point in the same relative cell as a point of the small
disk can be used as the denominator in the relative approximation. -/
theorem norm_div_sub_one_le_of_relativeGrid_eq {u z c : ℂ} {ε : ℝ}
    (he : 0 < ε) (he' : ε ≤ 1) (hu : u ≠ 0) (hc : c ≠ 0)
    (h : ‖z-u‖ ≤ ε/128 * ‖u‖) (heq : relativeGrid ε z = relativeGrid ε c) :
    ‖u/c - 1‖ ≤ ε := by
  have h₀ := norm_pos_iff.mpr hc
  have hscale := (relative_bounds he' hu h).2
  unfold relativeGrid at heq
  obtain ⟨hi,hg⟩ := Prod.mk.inj heq
  rw [hi] at hg hscale
  have hδ : 0 < ε/8 * (2 : ℝ)^index ‖c‖ := by positivity
  have hd := norm_sub_le_of_gridIndex_eq hδ hg
  rw [div_sub_one hc, norm_div, div_le_iff₀ h₀]
  refine (norm_sub_le_norm_sub_add_norm_sub u z c).trans ?_
  rw [norm_sub_rev u z]
  linarith only [h,hd,mul_le_mul_of_nonneg_left hscale he.le,
    mul_le_mul_of_nonneg_left (index_bounds h₀).1 he.le,mul_pos he h₀]

private theorem plane_sub_le (z w : ℂ) (i : Fin 2) : |planeCoords z i - planeCoords w i| ≤ ‖z-w‖ := by
  by_cases hi : i = 0
  · simpa only [planeCoords,ite_eq_left hi,sub_re] using abs_re_le_norm (z-w)
  · simpa only [planeCoords,ite_eq_right hi,sub_im] using abs_im_le_norm (z-w)

/-- The number of distinct relative labels in a small relative disk
is bounded independently of its centre, the precision, and the sample. -/
theorem card_image_relativeGrid_le {X : Type*} (A : Finset X) (f : X → ℂ)
    {u : ℂ} {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) (hu : u ≠ 0)
    (h : ∀ p ∈ A, ‖f p-u‖ ≤ ε/128 * ‖u‖) :
    (A.image fun p => relativeGrid ε (f p)).card ≤ 48 := by
  let S := A.image fun p => relativeGrid ε (f p)
  let K := Icc (index ‖u‖ - 1) (index ‖u‖ + 1)
  have hk : K.card = 3 := by
    unfold K
    rw [Int.card_Icc]
    omega
  have hs : Set.MapsTo Prod.fst (S : Set (ℤ × (Fin 2 → ℤ))) (K : Set ℤ) := by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    exact (relative_bounds he' hu (h p hp)).1
  have hb (k : ℤ) : (S.filter fun v => v.1 = k).card ≤ 16 := by
    let B := A.filter fun p => index ‖f p‖ = k
    let δ := ε/8 * (2 : ℝ)^k
    have hδ : 0 < δ := by unfold δ; positivity
    have hd (p) (hp : p ∈ B) (q) (hq : q ∈ B) (i : Fin 2) :
        |planeCoords (f p) i - planeCoords (f q) i| ≤ 1 * δ := by
      obtain ⟨hp',hpk⟩ := mem_filter.mp hp
      have hscale := (relative_bounds he' hu (h p hp')).2
      rw [hpk] at hscale
      refine (plane_sub_le _ _ _).trans
        ((norm_sub_le_norm_sub_add_norm_sub (f p) u (f q)).trans ?_)
      rw [norm_sub_rev u (f q)]
      unfold δ at hδ ⊢
      linarith only [h p hp',h q (mem_filter.mp hq).1,
        mul_le_mul_of_nonneg_left hscale he.le,hδ]
    have hgrid := card_image_gridIndex_le_of_diam B (fun p => planeCoords (f p))
      0 hδ zero_le_one hd
    have hg : (B.image fun p => Real.gridIndex 0 δ (planeCoords (f p))).card ≤ 16 := by
      exact_mod_cast hgrid.trans (by norm_num : (2 * (1 : ℝ) + 2) ^ Fintype.card (Fin 2) ≤ 16)
    refine (card_le_card_of_injOn Prod.snd ?_ ?_).trans hg
    · intro v hv
      obtain ⟨hv,hk'⟩ := mem_filter.mp hv
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
      change index ‖f p‖ = k at hk'
      refine mem_image.mpr ⟨p,mem_filter.mpr ⟨hp,hk'⟩,?_⟩
      simp only [relativeGrid,δ,hk']
    · intro v hv w hw heq
      exact Prod.ext ((mem_filter.mp hv).2.trans (mem_filter.mp hw).2.symm) heq
  change S.card ≤ _
  rw [card_eq_sum_card_fiberwise hs]
  refine (sum_le_sum (g := fun _ => 16) fun k _ => hb k).trans ?_
  rw [sum_const,hk]
  decide

end Complex
