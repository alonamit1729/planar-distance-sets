module

public import Erdos89.SlopeBins
public import Erdos89.IndexCover

@[expose] public section

/-!
# The grid cover for a single coordinate
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}


open scoped Pointwise

def planeCells (U : Finset ℂ) (z : ℂ → ℂ) (s : ℝ) :=
  Axes.plane.data U (scaleBy s z) (scaleBy s z)

theorem plane_count : gridCount Bool 12 = 625 := by norm_num [gridCount]

theorem indices_card {J : Finset ℤ} {B : ℝ} (hj : (J.card:ℝ) ≤ B) :
    ((indices J).card:ℝ) ≤ B^2 * 5 := by
  have hh := Nat.cast_le (α:=ℝ) |>.mpr
      ((card_add_le (s:=J-J) (t:=Icc (-2:ℤ) 2)).trans
        (Nat.mul_le_mul_right _ card_sub_le))
  rw [show (Icc (-2:ℤ) 2).card = 5 by decide] at hh
  push_cast at hh
  rw [← sq] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hj 2) (by norm_num))

theorem Coordinate.cover {a : Coordinate P} {B N T : ℝ} {U : Finset ℂ} (s : ℝ)
    (hl : Listed P a.val B N)
    (hC : SparseCount C) (hc : 0 ≤ C) (hH : 2 ≤ H) (hu : U ⊆ P)
    (hr : 625 * ((planeCells U a.val s).rows.card:ℝ) * T ≤ H^2) :
    ∃ E : Finset Segment, (E.card:ℝ) ≤ N ∧
      (planeCells U a.val s).Cover P 625 T E (B^2*5) (128*C*P.card^3*Real.log H) := by
  obtain ⟨E,J,he,hj,h⟩ := hl.witness
  obtain ⟨F,hF,hf⟩ := end_cost (P:=P) hC hc hH
  let S := comparisons (U.offDiag \ E) lengthOf \ F
  have hs : S ⊆ all P := sdiff_subset.trans
    (comparisons_mono (sdiff_subset.trans (offDiag_mono hu)) _)
  have hd : ∀ p ∈ U.offDiag \ E, bin (length a.val p) ∈ J := by
    intro p hp
    exact h p (mem_sdiff.mpr ⟨offDiag_mono hu (mem_sdiff.mp hp).1,(mem_sdiff.mp hp).2⟩)
  refine ⟨E,he,Cells.Cover.by_index hF (indices_card hj)
    (fun i => grid (target a.val s i)) (fun g => bin ‖a.slope g‖) ?_ ?_⟩
  · intro x hx
    obtain ⟨hx₁,hx₂,_⟩ := mem_comparisons.mp (mem_sdiff.mp hx).1
    exact Coordinate.index_mem (a:=a) (hs hx) (hd _ hx₁) (hd _ hx₂)
  intro i _
  let A := S.filter fun x => bin ‖a.slope (ofPair x)‖ = i
  have ha : A ⊆ all U := (filter_subset _ _).trans (sdiff_subset.trans
    (comparisons_mono sdiff_subset _))
  rw [← plane_count]
  change (Axes.plane.data U (scaleBy s a.val) (target a.val s i)).Qualified P (gridCount Bool 12) T A
  apply Axes.grid_qualified (m:=12) (K:=4) (P:=P) (T:=T) (z:=scaleBy s a.val) (w:=target a.val s i) ha
    (fun g => times (scaledSlope (a.slope g) i)) _ Axes.plane (by norm_num)
  · intro x hx g hg
    rw [plane_count]
    have hm := hf _ (hs (mem_filter.mp hx).1) (mem_sdiff.mp (mem_filter.mp hx).1).2
    rcases mem_insert.mp hg with rfl|hg
    · exact hr.trans hm.1.2.1
    rw [mem_singleton] at hg
    exact hg.symm ▸ hr.trans hm.2.2.1
  intro x hx
  obtain ⟨hx',hi⟩ := mem_filter.mp hx
  exact ⟨a.acts hu _ (a.nonzero (hs hx')) hi,a.opposite_acts hu _ (hs hx') hi⟩

end Erdos89.Scale
