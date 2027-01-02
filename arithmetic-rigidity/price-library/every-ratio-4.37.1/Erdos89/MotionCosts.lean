module

public import Erdos89.Selective

@[expose] public section

/-!
# Costs of exceptional comparisons

The input S can be an arbitrary subfamily of equal-length comparisons.
The estimates charge a comparison once through its motion and the
specified match.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

abbrev all (P : Finset ℂ) := comparisons P.offDiag lengthOf

def left (z : Comparison) := (z.1.1,z.2.1)

def right (z : Comparison) := (z.1.2,z.2.2)

variable {P : Finset ℂ} {S : Finset Comparison} {G : Finset Motion} {C H : ℝ}

theorem left_mem {z : Comparison} (h : z ∈ all P) :
    left z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).1,(mem_offDiag.mp h₂).1⟩,first z⟩

theorem right_mem {z : Comparison} (h : z ∈ all P) :
    right z ∈ matchesOf (P ×ˢ P) (ofPair z) := by
  obtain ⟨h₁,h₂,-⟩ := mem_comparisons.mp h
  exact mem_matchesOf.mpr ⟨mem_product.mpr ⟨(mem_offDiag.mp h₁).2.1,(mem_offDiag.mp h₂).2.1⟩,
    second (vec_ne_zero h₁)⟩

theorem motion_fibers (hs : S ⊆ all P) (hg : ∀ z ∈ S, ofPair z ∈ G)
    (E F : Motion → Finset Segment) (he : ∀ z ∈ S, left z ∈ E (ofPair z))
    (hf : ∀ z ∈ S, right z ∈ F (ofPair z)) :
    (S.card:ℝ) ≤ ∑ g ∈ G, pop (E g) g * pop (F g) g := by
  rw [card_eq_sum_card_fiberwise (s:=S) (t:=G) (f:=ofPair) hg,Nat.cast_sum]
  apply sum_le_sum
  intro g _
  unfold pop
  rw [← Nat.cast_mul,← card_product]
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun z => (left z,right z))
  · intro z hz
    obtain ⟨hz',rfl⟩ := mem_filter.mp hz
    have hz : z ∈ S := hz'
    exact mem_product.mpr ⟨mem_matchesOf.mpr ⟨he z hz,(mem_matchesOf.mp (left_mem (hs hz))).2⟩,
      mem_matchesOf.mpr ⟨hf z hz,(mem_matchesOf.mp (right_mem (hs hz))).2⟩⟩
  · intro z _ w _ h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    obtain ⟨ha,hb⟩ := Prod.mk.inj h₁
    obtain ⟨hc,hd⟩ := Prod.mk.inj h₂
    exact Prod.ext (Prod.ext ha hc) (Prod.ext hb hd)

theorem count_motions (hs : S ⊆ all P) :
    (S.card:ℝ) ≤ ∑ g ∈ S.image ofPair, mass P g ^ 2 := by
  have h := motion_fibers hs (G:=S.image ofPair) (fun _ hz => mem_image_of_mem _ hz)
    (fun _ => P ×ˢ P) (fun _ => P ×ˢ P)
    (fun _ hz => (mem_matchesOf.mp (left_mem (hs hz))).1)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hs hz))).1)
  simpa only [pop_full,sq] using h

theorem SparseCount.marked (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, Middle P H (ofPair z))
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι)
    (hm : ∀ z ∈ S, mark (ofPair z) ∈ I ∧ left z ∈ E (mark (ofPair z)))
    (hsize : ∑ i ∈ I, (E i).card ≤ P.card^2)
    {δ : ℝ} (hd : 1/H ≤ δ^2) (hd' : 0 ≤ δ) (he : ∀ i ∈ I, ((E i).card:ℝ) ≤ (δ^2*P.card)^2) :
    (S.card:ℝ) ≤ 32*δ*C*P.card^3*L P.card := by
  let G := S.image ofPair
  have hG (g) (h : g ∈ G) : Middle P H g ∧ mark g ∈ I := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp h
    exact ⟨hg z hz,(hm z hz).1⟩
  have h := motion_fibers hs (G:=G) (fun _ hz => mem_image_of_mem _ hz)
    (fun g => E (mark g)) (fun _ => P ×ˢ P) (fun z hz => (hm z hz).2)
    (fun _ hz => (mem_matchesOf.mp (right_mem (hs hz))).1)
  simp_rw [pop_full] at h
  have h₁ := hC.small_parts hc hH (fun g hg => (hG g hg).1) E hE mark
    (fun g hg => (hG g hg).2) hsize hd he
  have h₂ := hC.second hc (G:=G) (P:=P) (fun g hg => (hG g hg).1.unit)
    (fun g hg => (show 2 ≤ H^2 by nlinarith).trans (hG g hg).1.2.1)
  have hl := log_scale_nonneg P.card
  apply (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (by positivity) (by decide : (2:ℕ) ≠ 0)).mp
  apply (pow_le_pow_left₀ (Nat.cast_nonneg _) h 2).trans
  apply (sum_mul_sq_le_sq_mul_sq G (fun g => pop (E (mark g)) g) (mass P)).trans
  exact (mul_le_mul h₁ h₂ (sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity)).trans_eq (by ring)

theorem image_scale (hs : S ⊆ all P) (g) (hg : g ∈ S.image ofPair) :
    ‖g.u‖ = 1 ∧ 2 ≤ mass P g := by
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hg
  exact ⟨unit (hs hz),by unfold mass; exact_mod_cast k_ge_two (hs hz)⟩

theorem SparseCount.energy_le (hC : SparseCount C) (hc : 0 ≤ C) (P : Finset ℂ) :
    (energy P:ℝ) ≤ 16*C*P.card^3*L P.card := by
  have ht := image_scale (Subset.refl (all P))
  exact (count_motions (Subset.refl (all P))).trans
    (hC.second hc (fun _ h => (ht _ h).1) (fun _ h => (ht _ h).2))

theorem SparseCount.cost_band (hC : SparseCount C) (hc : 0 ≤ C)
    (hs : S ⊆ all P) {l u : ℝ} (hl : 2 ≤ l) (hu : l ≤ u)
    (hg : ∀ z ∈ S, l ≤ mass P (ofPair z) ∧ mass P (ofPair z) ≤ u) :
    (S.card:ℝ) ≤ 8*(C*P.card^3)*(1+Real.log u-Real.log l) := by
  apply (count_motions hs).trans
  apply (hC.full_band hc (fun g h => (image_scale hs g h).1) hl hu _).1
  intro g h
  obtain ⟨z,hz,rfl⟩ := mem_image.mp h
  exact hg z hz

theorem SparseCount.outside (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hs : S ⊆ all P) (hg : ∀ z ∈ S, ¬Middle P H (ofPair z)) :
    (S.card:ℝ) ≤ 64*C*P.card^3*Real.log H := by
  have hh : 0 < H := by linarith
  have hl := (Real.log_two_gt_d9.trans_le (Real.log_le_log (by norm_num) hH))
  obtain he|⟨z,hz⟩ := S.eq_empty_or_nonempty
  · have : 0 ≤ Real.log H := by linarith
    rw [he,card_empty,Nat.cast_zero]
    positivity
  have hk (w) (hw : w ∈ S) : 2 ≤ mass P (ofPair w) := by
    unfold mass
    exact_mod_cast k_ge_two (hs hw)
  have hn := (hk z hz).trans (mass_le ..)
  have hn' : 0 < (P.card:ℝ) := by linarith
  let B (w : Comparison) := mass P (ofPair w) < H^2
  let l := max 2 ((P.card:ℝ)/H^2)
  have hl' : 2 ≤ l := le_max_left ..
  have hln : l ≤ P.card := max_le hn (div_le_self hn'.le (by nlinarith))
  have h1 := hC.cost_band hc ((filter_subset B S).trans hs) le_rfl
    (show 2 ≤ H^2 by nlinarith) (fun w h => ⟨hk w (mem_filter.mp h).1,(mem_filter.mp h).2.le⟩)
  have h2 := hC.cost_band hc ((filter_subset (fun w => ¬B w) S).trans hs) hl' hln (by
    intro w hw
    obtain ⟨hw',hb⟩ := mem_filter.mp hw
    refine ⟨max_le (hk _ hw') (le_of_not_ge fun he => ?_),mass_le ..⟩
    exact hg w hw' ⟨unit (hs hw'),le_of_not_gt hb,he⟩)
  have h3 := Real.log_le_log (show 0 < (P.card:ℝ)/H^2 by positivity)
    (show (P.card:ℝ)/H^2 ≤ l from le_max_right ..)
  rw [Real.log_div hn'.ne' (by positivity),Real.log_pow] at h3
  rw [Real.log_pow] at h1
  push_cast at h1 h3
  rw [← card_filter_add_card_filter_not (s:=S) B,Nat.cast_add]
  apply (add_le_add h1 h2).trans
  have h4 : (1+2*Real.log H-Real.log 2)+(1+Real.log P.card-Real.log l) ≤ 8*Real.log H :=
    by linarith [Real.log_two_gt_d9]
  linarith only [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8*(C*P.card^3))]

end Erdos89.Motion
