module

public import Erdos89.GridCover
public import Erdos89.Unequal

@[expose] public section

/-!
# One error budget for the two grid operations
-/
noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable {H B N : ℝ} {E : Finset Segment} [Add ι]

def test (P : Finset ℂ) (H T : ℝ) (E : Finset Segment) :=
  (d.U.offDiag \ E).filter fun p => d.Unequal P H T p

def unequalPairs (P : Finset ℂ) (H T : ℝ) :=
  (d.U ×ˢ d.U).filter fun p => d.Unequal P H T p

variable {d}

theorem Cover.unequal_estimate (h : d.Cover P b 0 E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) (hH : 2 ≤ H) :
    ((comparisons (d.test P H T E) lengthOf).card : ℝ) * T ≤
      (N + 128*C*P.card^3*Real.log H) * T + B * (192 * b * C * L P.card * P.card^3) := by
  obtain ⟨J,A,F,hJ,hF,hA,hcov⟩ := h.witness
  let S := comparisons (d.test P H T E) lengthOf
  obtain ⟨F₀,hF₀,hh⟩ := end_cost (P:=P) hC hc hH
  let R := fun y => A y ∩ (S \ F₀)
  have hsub : S ⊆ (F ∪ F₀) ∪ J.biUnion R := by
    intro z hz
    by_cases he : z ∈ F₀
    · exact mem_union_left _ (mem_union_right _ he)
    have h' := hcov (comparisons_mono (filter_subset _ _) _ hz)
    rcases mem_union.mp h' with h|h
    · exact mem_union_left _ (mem_union_left _ h)
    obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz',mem_sdiff.mpr ⟨hz,he⟩⟩⟩)
  have he := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  have ht' : 0 < T := by linarith
  have he' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he) ht'.le
  push_cast at he'
  apply he'.trans
  rw [add_mul,sum_mul]
  have hv := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le F F₀)
  rw [Nat.cast_add] at hv
  apply add_le_add (mul_le_mul_of_nonneg_right (hv.trans (add_le_add hF hF₀)) ht'.le)
  have hl := log_scale_nonneg P.card
  have hb' : 0 < b := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hJ (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  have hs : R y ⊆ all d.U := inter_subset_left.trans (hA y hy).subset
  have hm (x) (hx : x ∈ R y) := hh x (comparisons_mono (offDiag_mono hd) _ (hs hx))
    (mem_sdiff.mp (mem_inter.mp hx).2).2
  apply unequal_cost (H:=H) (d:=Cells.mk d.U d.X y) (S:=R y) hC hc ht hb hn hd hs
    (fun x hx => ⟨((hA y hy).ready x (mem_inter.mp hx).1).1,(hm x hx).1⟩)
    (fun x hx => ⟨((hA y hy).rev x (mem_inter.mp hx).1).1,(hm x hx).2⟩)
  intro z hz
  have hmem : z ∈ S := (mem_sdiff.mp (mem_inter.mp hz).2).1
  exact (mem_filter.mp (mem_comparisons.mp hmem).1).2

theorem Cover.unequal (h : d.Cover P b 0 E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) (hH : 2 ≤ H) :
    ((d.unequalPairs P H T).card:ℝ) ≤ P.card + (E.card:ℝ) +
      Real.sqrt ((distinctDistances P:ℝ) * (N + 128*C*P.card^3*Real.log H +
        B * (192*b*C*L P.card*P.card^3) / T)) := by
  have hu : d.unequalPairs P H T ⊆ (d.U.diag ∪ E) ∪ d.test P H T E := by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    rw [← diag_union_offDiag] at h
    by_cases h' : p ∈ E
    · exact mem_union_left _ (mem_union_right _ h')
    rcases mem_union.mp h with he|he
    · exact mem_union_left _ (mem_union_left _ he)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,h'⟩,hh⟩)
  have he := h.unequal_estimate hC hc ht hb hn hd hH
  have ht' : 0 < T := by linarith
  have hsub : d.test P H T E ⊆ P.offDiag :=
    (filter_subset _ _).trans (sdiff_subset.trans (offDiag_mono hd))
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (((card_le_card hu).trans (card_union_le _ _)).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  rw [diag_card] at hp
  push_cast at hp
  apply hp.trans
  apply add_le_add (add_le_add_left (Nat.cast_le.mpr (card_le_card hd)) _)
  apply Real.le_sqrt_of_sq_le
  apply (poor_via_CS hsub).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  rw [← sub_le_iff_le_add',le_div_iff₀ ht']
  linarith

end Cells
end Erdos89
