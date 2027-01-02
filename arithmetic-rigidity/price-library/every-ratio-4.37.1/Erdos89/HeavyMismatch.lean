module

public import Erdos89.Rejected

@[expose] public section

/-!
# Comparisons of large and small cells

There is no bound on the number of tiny cells. A singleton is
charged to the larger marginal whenever that marginal is large
enough relative to the motion multiplicity.
-/
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}


def Skew (P : Finset ℂ) (T : ℝ) (g : Motion) (c : ι × κ) :=
  P.card*T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2) ∧
    ¬(d.sizeX c.1 ≤ T^4 * d.sizeY c.2 ∧ d.sizeY c.2 ≤ T^4 * d.sizeX c.1)

def skewed (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => d.Skew P T g (d.labels a)

variable {d}

theorem skew_one (ht : 1 ≤ T) (hn : 0 < P.card) (hk : 0 < mass P g)
    (he : c ∈ d.edges g) (h : d.Skew P T g c) :
    d.count g c * mass P g * T ≤
      (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        P.card * charge (d.src c.1) (d.tgt c.2) g := by
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  have ht' : 0 < T := by linarith
  have hc := charge_nonneg (d.src c.1) (d.tgt c.2) g
  obtain ⟨hx,hy⟩ := d.pos_of_edge he
  by_cases ha : d.count g c * P.card * T ≤ mass P g * (d.sizeX c.1 + d.sizeY c.2)
  · apply le_add_of_le_of_nonneg _ (by positivity)
    rw [div_mul_eq_mul_div,le_div_iff₀ hp]
    linarith [mul_le_mul_of_nonneg_left ha hk.le]
  have hm : 1 < d.count g c := by
    by_contra! hl
    exact ha ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hp.le) ht'.le).trans
      (by rw [one_mul]; exact h.1))
  have hm' : 2 ≤ d.count g c := by
    unfold count pop at hm ⊢
    have hh : 1 < (matchesOf (d.rect c) g).card := by exact_mod_cast hm
    exact_mod_cast hh
  have hi : mass P g*T*Real.sqrt (d.area c) < d.count g c*P.card := by
    by_contra! hh
    have hu := Regular.compare_of_bounds hk hx hy ht (n:=(P.card:ℝ)) (l:=d.count g c)
      (by nlinarith) (by nlinarith) hh
    exact h.2 ⟨hu.1,hu.2.1⟩
  apply le_add_of_nonneg_of_le (by positivity)
  change _ ≤ (P.card:ℝ) * ((if 2 ≤ d.count g c then d.count g c ^ 2 else 0) / Real.sqrt (d.area c))
  rw [if_pos hm',← mul_div_assoc,le_div_iff₀ (Real.sqrt_pos.mpr (show 0 < d.area c from mul_pos hx hy))]
  linarith [mul_le_mul_of_nonneg_left hi.le (d.count_nonneg g c)]

theorem skewed_le (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hk : 0 < mass P g) (h : d.Valence b g) :
    ((d.skewed P T g).card:ℝ) * mass P g * T ≤
      4*b*(mass P g)^2 + P.card * d.cost g := by
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have hp : (0:ℝ) < P.card := by exact_mod_cast hn
  let E := d.skewed P T g
  have he : ∀ a ∈ E, d.labels a ∈ d.edges g :=
    fun _ ha => mem_image_of_mem _ (mem_filter.mp ha).1
  let v := fun c : ι × κ => (mass P g)^2/P.card * (d.sizeX c.1 + d.sizeY c.2) +
        P.card * charge (d.src c.1) (d.tgt c.2) g
  have hh : ∀ c ∈ d.edges g, ∑ _a ∈ E with d.labels _a = c, mass P g * T ≤ v c := by
    intro c hc
    obtain ⟨hx,hy⟩ := d.pos_of_edge hc
    have hch := charge_nonneg (d.src c.1) (d.tgt c.2) g
    rcases eq_empty_or_nonempty (E.filter fun a => d.labels a = c) with hf | ⟨a,ha⟩
    · rw [hf,sum_empty]
      unfold v
      positivity
    obtain ⟨ha',rfl⟩ := mem_filter.mp ha
    rw [sum_const,nsmul_eq_mul,← mul_assoc]
    have hu : E.filter (fun x => d.labels x = d.labels a) ⊆ matchesOf (d.rect (d.labels a)) g := by
      rw [← hits_fiber]
      exact filter_subset_filter _ (filter_subset _ _)
    apply le_trans _ (skew_one ht hn hk hc (mem_filter.mp ha').2)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hu)) hk.le) ht'.le
  have hs := sum_fiber_bound he hh
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hs
  apply hs.trans
  unfold v
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_add_distrib]
  apply add_le_add_left
  have h' := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hd)) hb'.le
  apply (mul_le_mul_of_nonneg_left
    (add_le_add (h.sizeX.trans h') (h.sizeY.trans h')) (by positivity : 0 ≤ mass P g^2/P.card)).trans
  field_simp
  nlinarith

theorem skewed_count {S : Finset Comparison} (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hs : S ⊆ all d.U) (he : ∀ z ∈ S, d.Valence b (ofPair z))
    (hr : ∀ z ∈ S, d.Skew P T (ofPair z) (d.labels (left z))) :
    (S.card:ℝ) * T ≤ 96 * b * C * L P.card * P.card^3 := by
  let G := S.image ofPair
  have hs' : S ⊆ all P := hs.trans (comparisons_mono (offDiag_mono hd) _)
  have hg := image_scale hs'
  have hu : ∀ g ∈ G, ‖g.u‖ = 1 := fun g h => (hg g h).1
  have ht' : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  have h := motion_fibers hs' (G:=G) (fun _ h => mem_image_of_mem _ h)
    (d.skewed P T) (fun _ => P ×ˢ P)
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
    have hv := he z hz
    apply le_trans _ (skewed_le ht hb hn hd hk hv)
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
