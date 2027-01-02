module

public import Erdos89.LabelWeights
public import Erdos89.Rejected

@[expose] public section

/-!
# A bound on the sums possible at one motion

For fixed g a cell touched by the motion with swapped targets has a list
of possible sums. We weight each entry on its list by the entire area of
the cell. This avoids decomposition by population size.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89
open Motion

namespace Cells

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (d : Cells ι κ)
variable {P : Finset ℂ} {C b T : ℝ} {G : Finset Motion} {g : Motion} {c : ι × κ}

def total [Add ι] (p : Segment) : ι := d.X p.1 + d.X p.2
def conv [Add ι] (s : ι) := freq (d.U ×ˢ d.U) d.total s

/-- A list of candidates at each cell, for each fixed original motion. -/
def allowance (L : ι × κ → Finset ι) (s : ι) : ℝ :=
  ∑ c ∈ d.rows ×ˢ d.cols, if s ∈ L c then d.area c else 0

theorem allowance_le {L : ι × κ → Finset ι} (hl : ∀ c ∈ d.rows ×ˢ d.cols, ((L c).card:ℝ) ≤ b)
    (Z : Finset ι) :
    (∑ s ∈ Z, d.allowance L s) ≤ b * (d.U.card:ℝ)^2 := by
  unfold allowance
  rw [sum_comm,← sum_area,mul_sum]
  apply sum_le_sum
  intro c h
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hc : (Z.filter fun s => s ∈ L c) ⊆ L c := fun _ h => (mem_filter.mp h).2
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hc)).trans (hl c h))
    (d.area_nonneg c)

theorem volume_le_allowance {L : ι × κ → Finset ι} {s : ι}
    (h : ∀ c ∈ d.edges g, s ∈ L c) : d.volume g ≤ d.allowance L s := by
  unfold allowance
  rw [← sum_filter]
  apply sum_le_sum_of_subset_of_nonneg _ (fun c _ _ => d.area_nonneg c)
  exact fun c hc => mem_filter.mpr ⟨d.edges_sub g hc,h c hc⟩

def kept (P : Finset ℂ) (T : ℝ) (g : Motion) :=
  (d.hits g).filter fun a => d.Regular P T g (d.labels a)

def rowLabel (a : Segment) := d.X a.1

variable {d}

theorem rowLabel_mem {a : Segment} (ha : a ∈ d.kept P T g) : d.rowLabel a ∈ d.rows :=
  mem_image_of_mem _ (mem_product.mp (mem_matchesOf.mp (mem_filter.mp ha).1).1).1

theorem kept_count_le (ht : 1 ≤ T) (hk : 0 < mass P g) (h : d.Valence b g)
    (i : ι) (hi : i ∈ d.rows) :
    freq (d.kept P T g) d.rowLabel i * P.card ≤ b * mass P g * T^3 * d.sizeX i := by
  let A := (d.kept P T g).filter fun a => d.rowLabel a = i
  let B := (d.edges g).filter fun c => c.1 = i
  have hp := d.sizeX_pos hi
  have hh : ∀ x ∈ A, d.labels x ∈ B := by
    intro x hx
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp h₁).1,h₂⟩
  have ht' : 0 < T := by linarith
  change (A.card:ℝ)*_ ≤ _
  rw [← freq_sum hh, sum_mul]
  apply le_trans (b := ∑ _ ∈ B, mass P g * T^3 * d.sizeX i)
  · apply sum_le_sum
    intro c hc
    obtain ⟨he,hi⟩ := mem_filter.mp hc
    by_cases hr : d.Regular P T g c
    · apply le_trans _ (hi ▸ (hr.compare hk ht he).2.2.1 :
        d.count g c * P.card ≤ mass P g * T^3 * d.sizeX i)
      apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
      unfold count pop
      rw [← hits_fiber]
      apply Nat.cast_le.mpr
      apply card_le_card
      intro a ha
      obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp h₁).1).1,h₂⟩
    · have he' : A.filter (fun a => d.labels a = c) = ∅ := by
        apply eq_empty_of_forall_notMem
        intro a ha
        have hai : a ∈ A := (mem_filter.mp ha).1
        have hkept : a ∈ d.kept P T g := (mem_filter.mp hai).1
        exact hr ((mem_filter.mp ha).2 ▸ (mem_filter.mp hkept).2)
      rw [freq,he',card_empty,Nat.cast_zero,zero_mul]
      positivity
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right (h.row _ hi) (by positivity :
    0 ≤ mass P g * T^3 * d.sizeX i)).trans_eq (by ring)

theorem kept_sum_bound [Add ι] (ht : 1 ≤ T) (hb : 1 ≤ b) (hk : 0 < mass P g) (h : d.Valence b g)
    (s : ι) :
    freq (d.kept P T g ×ˢ d.kept P T g)
      (fun p => d.rowLabel p.1 + d.rowLabel p.2) s * (P.card:ℝ)^2 ≤
      (b * mass P g * T^3)^2 * d.conv s := by
  have hp : 0 < T := by linarith
  have hb' : 0 < b := by linarith
  exact freq_pair_bound (fun _ => rowLabel_mem) (fun _ hx => mem_image_of_mem d.X hx)
    (Nat.cast_nonneg _) (by positivity) (kept_count_le ht hk h) (fun p => p.1 + p.2) s

end Cells
end Erdos89
