module

public import Erdos89.SmallDoubling

@[expose] public section

/-!
# Recovering exceptional segments from exceptional comparisons

The comparison cost can be summed over a finite list of target systems.
The source test is unchanged when the target labeling is changed.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

theorem poor_via_CS {P : Finset ℂ} {R : Finset Segment}
    (h : R ⊆ P.offDiag) :
    (R.card:ℝ)^2 ≤ (distinctDistances P : ℝ) * (comparisons R lengthOf).card := by
  have hc := comparisons_cs (S:=R) (f:=lengthOf) (B:=distanceSet P)
    (fun _ hx => mem_image_of_mem (fun p => dist p.1 p.2) (h hx))
  exact_mod_cast hc

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

variable [Add ι]

def restricted (P : Finset ℂ) (T : ℝ) (E : Finset Segment) :=
  (d.U.offDiag \ E).filter fun p => ¬d.Frequent P T p

omit [DecidableEq κ] in
theorem poor_sub (P : Finset ℂ) (T : ℝ) (E : Finset Segment) :
    (d.poor P T).card ≤ d.U.card + E.card + (d.restricted P T E).card := by
  apply le_trans (b := ((d.U.diag ∪ E) ∪ d.restricted P T E).card)
  · apply card_le_card
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    rw [← diag_union_offDiag] at h
    by_cases h' : p ∈ E
    · exact mem_union_left _ (mem_union_right _ h')
    rcases mem_union.mp h with he|he
    · exact mem_union_left _ (mem_union_left _ he)
    exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨he,h'⟩,hh⟩)
  apply (card_union_le _ _).trans
  have he := card_union_le d.U.diag E
  rw [diag_card] at he
  exact Nat.add_le_add_right he _

/-- The covering theorem is stated for the input comparison set. It is
applied below to the subfamily coming from non-frequent segments. -/
structure Cover (P : Finset ℂ) (b T : ℝ) (E : Finset Segment) (B N : ℝ) : Prop where
  witness : ∃ (J : Finset (ℂ → κ)) (A : (ℂ → κ) → Finset Comparison)
      (F : Finset Comparison), (J.card:ℝ) ≤ B ∧ (F.card:ℝ) ≤ N ∧
      (∀ y ∈ J, (Cells.mk d.U d.X y).Qualified P b T (A y)) ∧
      comparisons (d.U.offDiag \ E) lengthOf ⊆ F ∪ J.biUnion A

variable {d} {E : Finset Segment} {B N : ℝ}

theorem Cover.estimate (h : d.Cover P b T E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) :
    ((comparisons (d.restricted P T E) lengthOf).card : ℝ) * T ≤
      N * T + B * (304 * b^3 * C * L P.card * P.card^3) := by
  obtain ⟨J,A,F,hJ,hF,hA,hcov⟩ := h.witness
  let S := comparisons (d.restricted P T E) lengthOf
  let R := fun y => A y ∩ S
  have hsub : S ⊆ F ∪ J.biUnion R := by
    intro z hz
    have h' := hcov (comparisons_mono (filter_subset _ _) _ hz)
    rcases mem_union.mp h' with h|h
    · exact mem_union_left _ h
    obtain ⟨y,hy,hz'⟩ := mem_biUnion.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨y,hy,mem_inter.mpr ⟨hz',hz⟩⟩)
  have he := ((card_le_card hsub).trans (card_union_le _ _)).trans
    (Nat.add_le_add_left card_biUnion_le _)
  have ht' : 0 < T := by linarith
  have he' := mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr he) ht'.le
  push_cast at he'
  apply he'.trans
  rw [add_mul,sum_mul]
  apply add_le_add (mul_le_mul_of_nonneg_right hF ht'.le)
  have hl := log_scale_nonneg P.card
  have hb' : 0 < b := by linarith
  apply le_trans _ (mul_le_mul_of_nonneg_right hJ (by positivity))
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro y hy
  apply comparison_cost (d:=Cells.mk d.U d.X y) (S:=R y) hC hc ht hb hn hd
    ((hA y hy).mono inter_subset_left)
  intro z hz
  have hmem : z ∈ S := (mem_inter.mp hz).2
  exact (mem_filter.mp (mem_comparisons.mp hmem).1).2

theorem Cover.poor_le (h : d.Cover P b T E B N) (hC : SparseCount C)
    (hc : 0 ≤ C) (ht : 1 ≤ T) (hb : 1 ≤ b) (hn : 0 < P.card) (hd : d.U ⊆ P) :
    ((d.poor P T).card : ℝ) ≤ P.card + (E.card:ℝ) +
      Real.sqrt ((distinctDistances P:ℝ) * (N + B * (304 * b^3 * C * L P.card * P.card^3) / T)) := by
  have he := h.estimate hC hc ht hb hn hd
  have ht' : 0 < T := by linarith
  have hsub : d.restricted P T E ⊆ P.offDiag :=
    (filter_subset _ _).trans (sdiff_subset.trans (offDiag_mono hd))
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (d.poor_sub P T E)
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
