module

public import Erdos89.BadCells

@[expose] public section

/-!
# Uniform comparison cost for regularizing cells
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Motion

/-- Change the order of targets. Both motions are direct. -/
def opposite (z : Comparison) : Comparison := (z.1,z.2.swap)

/-- Change the order on both segments. -/
def backwards (z : Comparison) : Comparison := (z.1.swap,z.2.swap)

theorem opposite_mem {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    opposite z ∈ all P := by
  obtain ⟨ha,hb,he⟩ := mem_comparisons.mp h
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp hb
  exact mem_comparisons.mpr ⟨ha,mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,he.trans (dist_comm _ _)⟩

theorem backwards_mem {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    backwards z ∈ all P := by
  obtain ⟨ha,hb,he⟩ := mem_comparisons.mp (opposite_mem h)
  obtain ⟨hx,hy,hn⟩ := mem_offDiag.mp ha
  exact mem_comparisons.mpr ⟨mem_offDiag.mpr ⟨hy,hx,hn.symm⟩,hb,(dist_comm _ _).trans he⟩

theorem backwards_motion {P : Finset ℂ} {z : Comparison} (h : z ∈ all P) :
    ofPair (backwards z) = ofPair z := by
  apply eq_of_agree (mem_offDiag.mp (mem_comparisons.mp h).1).2.2
  · exact (second (vec_ne_zero (mem_comparisons.mp (backwards_mem h)).1)).trans (first z).symm
  · exact (first (backwards z)).trans (second (vec_ne_zero (mem_comparisons.mp h).1)).symm

theorem opposite_injective : Function.Injective opposite :=
  Function.LeftInverse.injective (f := opposite) (g := opposite) (fun _ => rfl)

theorem backwards_injective : Function.Injective backwards :=
  Function.LeftInverse.injective (f := backwards) (g := backwards) (fun _ => rfl)

end Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

/-- Eligibility for the one-motion estimate. -/
def Ready (P : Finset ℂ) (b T : ℝ) (g : Motion) : Prop :=
  d.Valence b g ∧ b*d.rows.card*T ≤ mass P g

def Good (P : Finset ℂ) (T : ℝ) (z : Comparison) :=
  d.Regular P T (ofPair z) (d.labels (left z))

variable {d} {S : Finset Comparison}

theorem rejected (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (he : ∀ z ∈ S, d.Ready P b T (ofPair z))
    (hr : ∀ z ∈ S, ¬d.Good P T z) :
    (S.card:ℝ) * T ≤ 96 * b * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono hd) _)
  have hg := image_scale hs'
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g h => (hg g h).1
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have h := motion_fibers hs' (G:=G) (fun _ h => mem_image_of_mem _ h)
    (d.rejects P T) (fun _ => P ×ˢ P)
    (fun _ h => mem_filter.mpr ⟨left_mem (hs h),hr _ h⟩)
    (fun _ h => (mem_matchesOf.mp (right_mem (hs' h))).1)
  simp_rw [pop_full] at h
  apply (mul_le_mul_of_nonneg_right h ht'.le).trans
  rw [sum_mul]
  apply le_trans (b := ∑ g ∈ G, (4*b*(mass P g)^2 + P.card*d.cost g))
  · apply sum_le_sum
    intro g h
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (hg g h).2
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    obtain ⟨hv,hh⟩ := he z hz
    apply le_trans _ (rejects_le ht hb hn hd hk hv hh)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_filter_le _ _)) hk.le) ht'.le
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := log_scale_nonneg P.card
  have ht₁ := hC.second hc hu (fun g h => (hg g h).2)
  have ht₂ := d.cost_bound hC hc hd hu
  have hx := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4*b by positivity)
  have hy := mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg P.card)
  have hz := mul_le_mul_of_nonneg_right hb (show 0 ≤ C*L P.card*P.card^3 by positivity)
  linarith

end Cells
end Erdos89
