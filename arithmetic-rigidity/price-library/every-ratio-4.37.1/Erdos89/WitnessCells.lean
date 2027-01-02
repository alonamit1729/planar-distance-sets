module

public import Erdos89.FrameAction

@[expose] public section

/-!
# A popular set of matches meets a substantial fraction of the cells
-/
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

def neighborhood (Y : Finset ℂ) := d.U.filter fun x => d.X x ∈ Y.image d.X

omit [DecidableEq κ] in
theorem neighborhood_size (Y : Finset ℂ) :
    ((d.neighborhood Y).card:ℝ) = ∑ i ∈ Y.image d.X, d.sizeX i := by
  have hm : Set.MapsTo d.X ↑(d.neighborhood Y) ↑(Y.image d.X) :=
    fun _ hx => (mem_filter.mp hx).2
  rw [card_eq_sum_card_fiberwise hm,Nat.cast_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : (d.neighborhood Y).filter (fun x => d.X x = i) = d.src i := by
    ext x
    simp only [src,neighborhood,mem_filter]
    exact ⟨fun ⟨h,h'⟩ => ⟨h.1,h'⟩,fun ⟨h,e⟩ => ⟨⟨h,e.symm ▸ hi⟩,e⟩⟩
  rw [he];rfl

variable {d} {Y : Finset ℂ}

theorem regular_hits (ht : 1 ≤ T) (hk : 0 < mass P g)
    (hv : d.Valence b g) (hy : Y ⊆ d.U) {R : Finset Segment} (hr : R ⊆ d.hits g)
    (hg : ∀ r ∈ R, r.1 ∈ Y ∧ d.Regular P T g (d.labels r)) :
    (R.card:ℝ) * P.card ≤ mass P g * T^3 * (b * (d.neighborhood Y).card) := by
  let A := R.image d.labels
  have ha : A ⊆ d.edges g := image_mono _ hr
  have hs : Y.image d.X ⊆ d.rows := image_mono _ hy
  have hm : ∀ c ∈ A, c.1 ∈ Y.image d.X := by
    intro c hc
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
    exact mem_image_of_mem _ (hg _ hr).1
  have hl : ∑ c ∈ A, d.sizeX c.1 ≤ b * (d.neighborhood Y).card := by
    rw [neighborhood_size]
    apply sum_weight_le (f:=Prod.fst) hm _ _ (fun i hi => (d.sizeX_pos (hs hi)).le)
    exact fun i hi => (Nat.cast_le.mpr
      (card_le_card (filter_subset_filter _ ha))).trans (hv.row i (hs hi))
  have h₀ : 0 ≤ T := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_left hl (by positivity))
  rw [card_eq_sum_card_fiberwise (s:=R) (t:=A) (f:=d.labels) (fun _ h => mem_image_of_mem _ h),
    Nat.cast_sum,sum_mul,mul_sum]
  apply sum_le_sum
  intro c hc
  have hh : ((R.filter fun r => d.labels r = c).card:ℝ) ≤ d.count g c := by
    unfold count pop
    rw [← hits_fiber]
    exact Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hr))
  apply (mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)).trans
  have he := ha hc
  obtain ⟨r,hr,rfl⟩ := mem_image.mp hc
  exact ((hg _ hr).2.compare hk ht he).2.2.1

theorem seen (ht : 1 ≤ T) (hk : 0 < mass P g) (hv : d.Valence b g)
    (hy : Y ⊆ d.U) {M : ℝ} (hm : 0 < M)
    (he : 2*M*(d.rejects P T g).card ≤ mass P g)
    {R : Finset Segment} (hr : R ⊆ d.hits g) (hr' : mass P g ≤ M*R.card)
    (hh : ∀ r ∈ R, r.1 ∈ Y) :
    (P.card:ℝ) ≤ 2*M*T^3*b*(d.neighborhood Y).card := by
  let A := R \ d.rejects P T g
  have h₁ : mass P g ≤ 2*M*A.card := by
    have h₂ : (R.card:ℝ) ≤ A.card + ((d.rejects P T g).card:ℝ) := by
      exact_mod_cast (card_le_card_sdiff_add_card (s:=R) (t:=d.rejects P T g))
    linarith [mul_le_mul_of_nonneg_left h₂ hm.le]
  have hu : A ⊆ R := sdiff_subset
  have h₃ := regular_hits ht hk hv hy (hu.trans hr) (fun r h =>
    ⟨hh _ (hu h),by
      by_contra hn
      exact (mem_sdiff.mp h).2 (mem_filter.mpr ⟨hr (hu h),hn⟩)⟩)
  apply le_of_mul_le_mul_left _ hk
  linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg P.card : (0:ℝ) ≤ _),
    mul_le_mul_of_nonneg_left h₃ hm.le]


theorem reject_cost (hC : SparseCount C) (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b)
    (hn : 0 < P.card) (hd : d.U ⊆ P)
    (hg : ∀ g ∈ G, ‖g.u‖ = 1 ∧ 2 ≤ mass P g ∧ d.Ready P b T g) :
    ∑ g ∈ G, ((d.rejects P T g).card:ℝ) * mass P g * T ≤
      96 * b * C * L P.card * P.card^3 := by
  apply le_trans (b := ∑ g ∈ G, (4*b*(mass P g)^2 + P.card*d.cost g))
  · apply sum_le_sum
    intro g h
    have hk : 0 < mass P g := lt_of_lt_of_le (by norm_num) (hg g h).2.1
    exact rejects_le ht hb hn hd hk (hg g h).2.2.1 (hg g h).2.2.2
  rw [sum_add_distrib,← mul_sum,← mul_sum]
  have hl := log_scale_nonneg P.card
  have hb' : 0 ≤ b := by linarith
  have hu := fun g hg' => (hg g hg').1
  have ht₁ := hC.second hc hu (fun g h => (hg g h).2.1)
  have ht₂ := d.cost_bound hC hc hd hu
  have hx := mul_le_mul_of_nonneg_left ht₁ (show 0 ≤ 4*b by positivity)
  have hy := mul_le_mul_of_nonneg_left ht₂ (Nat.cast_nonneg P.card)
  have hz := mul_le_mul_of_nonneg_right hb (show 0 ≤ C*L P.card*P.card^3 by positivity)
  linarith

end Cells
end Erdos89
