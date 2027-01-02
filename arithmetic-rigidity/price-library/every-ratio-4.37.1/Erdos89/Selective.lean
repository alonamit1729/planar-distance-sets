module

public import Erdos89.Dyadic

@[expose] public section

/-!
# Second moments on a marked part of the match space

These estimates apply to an arbitrary family of sparse parts. A motion
may choose its own part. The contribution of small intersections is
summed over the motions before decomposing by part.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Motion

variable {C H : ℝ} {P : Finset ℂ} {G : Finset Motion}

def Middle (P : Finset ℂ) (H : ℝ) (g : Motion) : Prop :=
  ‖g.u‖ = 1 ∧ H^2 ≤ mass P g ∧ mass P g ≤ P.card/H^2

theorem Middle.unit {g : Motion} (h : Middle P H g) : ‖g.u‖ = 1 := h.1

theorem middle_num {g : Motion} (hH : 2 ≤ H) (h : Middle P H g) :
    H ≤ H^2 ∧ H^2 ≤ (P.card:ℝ) ∧ (P.card:ℝ)/H^2 ≤ P.card/H ∧
    (P.card:ℝ)/H ≤ P.card := by
  have hh : H ≤ H^2 := by nlinarith
  exact ⟨hh,h.2.1.trans (mass_le ..),
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hh,
    div_le_self (Nat.cast_nonneg _) (by linarith)⟩

theorem SparseCount.middle_first (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g) :
    (∑ g ∈ G, mass P g)*H^2 ≤ 4*(C*P.card^3) := by
  obtain he|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he,sum_empty,zero_mul]
    positivity
  obtain ⟨hh,hn,-⟩ := middle_num hH (hg _ hg')
  exact (hC.full_band hc (fun g h => (hg g h).unit) (hH.trans hh) hn
    (fun g h => ⟨(hg g h).2.1,mass_le ..⟩)).2

theorem log_scale {n : ℕ} (hn : (1:ℝ) ≤ n) : 1/2 ≤ L n := by
  rw [L,Real.log_mul (by norm_num) (by linarith : (n:ℝ) ≠ 0)]
  linarith [Real.log_nonneg hn,Real.log_two_gt_d9]

theorem log_scale_nonneg (n : ℕ) : 0 ≤ L n := by
  by_cases hn : n = 0
  · simp [L,hn]
  exact le_trans (by norm_num) (log_scale (by exact_mod_cast Nat.pos_of_ne_zero hn))

theorem SparseCount.middle_high (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {E : Finset Segment} (hE : E ⊆ P ×ˢ P) (he : ∀ g ∈ G, H ≤ pop E g) :
    (∑ g ∈ G, pop E g ^ 2) ≤
      16*C*L P.card * (Real.sqrt E.card + 2*(P.card/H)) * E.card := by
  have hl := log_scale_nonneg P.card
  have hh : 0 < H := by linarith
  obtain he'|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he',sum_empty]
    positivity
  obtain ⟨h₁,h₂,h₃,h₄⟩ := middle_num hH (hg _ hg')
  have hup (g) (h : g ∈ G) := (pop_le_mass hE g).trans ((hg _ h).2.2.trans h₃)
  have hn := (he g hg').trans (hup g hg')
  have hu := hh.trans_le hn
  have h := (hC.band hc hE (fun g h => (hg g h).unit) hH hn
    (fun g h => ⟨he g h,hup g h⟩)).1
  have hlog : 1+Real.log (P.card/H)-Real.log H ≤ 2*L P.card := by
    rw [L,Real.log_mul (by norm_num) (hu.trans_le h₄).ne']
    linarith [Real.log_two_gt_d9,Real.log_le_log hu h₄,Real.log_nonneg (show 1 ≤ H by linarith),
      Real.log_nonneg (show (1:ℝ) ≤ P.card by linarith)]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left hlog (by positivity)).trans_eq
  ring

theorem SparseCount.selected (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι) (hm : ∀ g ∈ G, mark g ∈ I) :
    (∑ g ∈ G, pop (E (mark g)) g ^ 2) ≤
      4*(C*P.card^3)/H + 16*C*L P.card *
        ∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H)) * (E i).card := by
  have hh : 0 < H := by linarith
  let Y := G.filter fun g => H ≤ pop (E (mark g)) g
  let Z := G.filter fun g => ¬H ≤ pop (E (mark g)) g
  have hlo : ∑ g ∈ Z, pop (E (mark g)) g ^ 2 ≤ 4*(C*P.card^3)/H := by
    have h₁ := hC.middle_first hc hH (fun g h => hg g ((filter_subset _ _ : Z ⊆ G) h))
    calc
      _ ≤ ∑ g ∈ Z, mass P g * H := by
        apply sum_le_sum
        intro g h
        obtain ⟨ha,hb⟩ := mem_filter.mp h
        rw [sq]
        exact mul_le_mul (pop_le_mass (hE _ (hm g ha)) g) (le_of_not_ge hb)
          (pop_nonneg ..) (mass_nonneg ..)
      _ ≤ _ := by rw [← sum_mul,le_div_iff₀ hh,mul_assoc,← sq]; exact h₁
  have hhi : ∑ g ∈ Y, pop (E (mark g)) g ^ 2 ≤
      16*C*L P.card * ∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H))*(E i).card := by
    rw [← sum_fiberwise_of_maps_to (g:=mark) (t:=I)
      (fun g h => hm g (mem_filter.mp h).1),mul_sum]
    apply sum_le_sum
    intro i hi
    let U := Y.filter fun g => mark g = i
    have hU (g) (h : g ∈ U) : g ∈ Y ∧ mark g = i := mem_filter.mp h
    calc
      _ = ∑ g ∈ U, pop (E i) g ^ 2 :=
        sum_congr rfl fun g h => by rw [(hU g h).2]
      _ ≤ _ := by
        rw [← mul_assoc]
        apply hC.middle_high hc hH (fun g h => hg g (mem_filter.mp (hU g h).1).1) (hE i hi)
        intro g h
        rw [← (hU g h).2]
        exact (mem_filter.mp (hU g h).1).2
  rw [← sum_filter_add_sum_filter_not G (fun g => H ≤ pop (E (mark g)) g),add_comm]
  exact add_le_add hlo hhi

theorem SparseCount.small_parts (hC : SparseCount C) (hc : 0 ≤ C)
    (hH : 2 ≤ H) (hg : ∀ g ∈ G, Middle P H g)
    {ι : Type*} [DecidableEq ι] {I : Finset ι} (E : ι → Finset Segment)
    (hE : ∀ i ∈ I, E i ⊆ P ×ˢ P) (mark : Motion → ι) (hm : ∀ g ∈ G, mark g ∈ I)
    (hsize : ∑ i ∈ I, (E i).card ≤ P.card^2)
    {δ : ℝ} (hd : 1/H ≤ δ) (he : ∀ i ∈ I, ((E i).card:ℝ) ≤ (δ*P.card)^2) :
    (∑ g ∈ G, pop (E (mark g)) g ^ 2) ≤ 64*δ*C*P.card^3*L P.card := by
  have hh : 0 < H := by linarith
  have hδ : 0 ≤ δ := le_trans (by positivity) hd
  have hl := log_scale_nonneg P.card
  obtain he'|⟨g,hg'⟩ := G.eq_empty_or_nonempty
  · rw [he',sum_empty]
    positivity
  have hn : 1/2 ≤ L P.card := log_scale (by linarith [(middle_num hH (hg _ hg')).2.1,
    (middle_num hH (hg _ hg')).1])
  have ht : (P.card:ℝ)/H ≤ δ*P.card := by
    simpa [div_eq_mul_inv,mul_comm] using mul_le_mul_of_nonneg_right hd
      (Nat.cast_nonneg (α:=ℝ) P.card)
  have hm' : (∑ i ∈ I, (Real.sqrt (E i).card + 2*(P.card/H))*(E i).card) ≤
      (3*(δ*P.card))*P.card^2 := by
    have hct : ∑ i ∈ I, ((E i).card:ℝ) ≤ (P.card:ℝ)^2 := by exact_mod_cast hsize
    apply le_trans _ (mul_le_mul_of_nonneg_left hct (by positivity : 0 ≤ 3*(δ*P.card)))
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have he' := Real.sqrt_le_sqrt (he _ hi)
    rw [Real.sqrt_sq (by positivity)] at he'
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hh' : 4*(C*P.card^3)/H ≤ 16*δ*C*P.card^3*L P.card := by
    have hδ' : 1/H ≤ 4*δ*L P.card := by nlinarith
    rw [one_div] at hδ'
    rw [div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_right hδ' (by positivity : 0 ≤ 4*(C*P.card^3))]
  apply (hC.selected hc hH hg E hE mark hm).trans
  linarith only [hh',mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ 16*C*L P.card)]

end Erdos89.Motion
