module

public import Erdos89.TagCount

@[expose] public section

/-!
# From dispersion to a bound on the size of a slope part
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

variable {E : Finset ℂ} {a : Coordinate P} {u : ℂ} {n M : ℕ}
    {g : Motion} {D : ℝ} {p q : Segment}


theorem Spread.row_pos {N : ℕ} (h : Spread E z M D N) : 0 < rowCount E z :=
  Nat.cast_pos.mpr (card_pos.mpr (h.nonempty.image _))

theorem Spread.tag_size {N : ℕ} (h : Spread E z M D N) (hn : 1 ≤ n) (hm : 4*n ≤ M)
    (u : ℂ) (c : Tag) :
    rowCount E z * n * (part (E ×ˢ E) (tag z u n) c).card ≤
      D*N*freq E (grid (output z u)) c.1 := by
  let S := part (E ×ˢ E) (tag z u n) c
  let A := E.filter fun y => grid (output z u) y = c.1
  have hs : ∀ p ∈ S, p.2 ∈ A := by
    intro p hp
    obtain ⟨hx,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp hx).2,congrArg Prod.fst he⟩
  change _ * _ * (S.card:ℝ) ≤ D * N * (A.card:ℝ)
  rw [card_eq_sum_card_fiberwise hs,Nat.cast_sum,mul_sum,mul_comm (D*N),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y _
  let B := S.filter fun p => p.2 = y
  have hi : Set.InjOn Prod.fst (B : Set Segment) :=
    fun _ hp _ hq eq => Prod.ext eq ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
  rw [← card_image_iff.mpr hi]
  apply h.bound n hn hm
  · intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
  intro x hx x' hx'
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  obtain ⟨q,hq,rfl⟩ := mem_image.mp hx'
  obtain ⟨hp',ep⟩ := mem_filter.mp hp
  obtain ⟨hq',eq⟩ := mem_filter.mp hq
  exact tag_sep ((mem_filter.mp hp').2.trans (mem_filter.mp hq').2.symm) (ep.trans eq.symm)

theorem Spread.tag_load (h : Spread E z M D P.card) (hn : 1 ≤ n) (hm : 4*n ≤ M)
    (hd : 0 < δ) (hδ : D ≤ δ^2*n) (hH : 2 ≤ H) (hr : rowCount E z ≤ δ*H)
    (u : ℂ) (c : Tag) :
    loadPart P H (part (E ×ˢ E) (tag z u n) c) ≤
      3*δ*((P.card:ℝ)/rowCount E z + freq E (grid (output z u)) c.1) := by
  let W := freq E (grid (output z u)) c.1
  let V := (P.card:ℝ)/rowCount E z
  let A := part (E ×ˢ E) (tag z u n) c
  have hp := h.row_pos
  have hv : 0 ≤ V := by unfold V; positivity
  have hw : 0 ≤ W := freq_nonneg ..
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : (A.card:ℝ) ≤ δ^2 * (V*W) := by
    have h₁ : rowCount E z * n * A.card ≤ D*P.card*W := h.tag_size hn hm u c
    have h₂ := h₁.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hδ (Nat.cast_nonneg _)) hw)
    apply le_of_mul_le_mul_left _ (show 0 < rowCount E z * n by positivity)
    apply h₂.trans_eq
    unfold V
    field_simp
  have hb : √(A.card:ℝ) ≤ δ * (V+W) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,ha.trans ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
  have hh : (P.card:ℝ)/H ≤ δ*V := by
    have hh' : 0 < H := by linarith
    unfold V
    rw [← mul_div_assoc,div_le_div_iff₀ hh' hp]
    linarith [mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) P.card)]
  change √(A.card:ℝ)+2*(P.card/H) ≤ 3*δ*(V+W)
  linarith [mul_nonneg hd.le hw]

theorem Spread.total_load (h : Spread E a.val M D P.card) (he : E ⊆ P)
    (hn : 1 ≤ n) (hm : 4*n ≤ M) (hd : 0 < δ) (hδ : D ≤ δ^2*n)
    (hH : 2 ≤ H) (hr : rowCount E a.val ≤ δ*H) (hg : Close a u n g) :
    ∑ c ∈ visible E g a.val u n, loadPart P H (part (E ×ˢ E) (tag a.val u n) c) ≤
      (50000*δ)*P.card := by
  apply (sum_le_sum fun c _ => h.tag_load hn hm hd hδ hH hr u c).trans
  rw [← mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
  have hc := hg.visible_count hn he
  have hs := hg.visible_sum hn he
  have hp := h.row_pos
  have he' := mul_le_mul_of_nonneg_right hc (show 0 ≤ (P.card:ℝ)/rowCount E a.val by positivity)
  rw [show rowCount E a.val * 14641 * ((P.card:ℝ)/rowCount E a.val) = 14641 * P.card by field_simp] at he'
  apply (mul_le_mul_of_nonneg_left (add_le_add he' hs) (by positivity : 0 ≤ 3*δ)).trans
  linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) P.card)]

end Erdos89.Scale
