module

public import Erdos89.Coordinates

@[expose] public section

/-!
# Regular segments for one normalized embedding
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Scale
open Motion Real

variable {P : Finset ℂ} {z : ℂ → ℂ} {ρ C H δ : ℝ}

open Erdos89.Additive
variable {q p y : ℝ} {N d : ℕ}


variable {S U : Finset ℂ} {G G' : Motion → Prop} {u v u' v' : ℝ}

def Band (q : ℝ) (c : ℂ) : Prop :=
  ‖c‖ ≤ exp (1000*firstLevel q) ∧ 1 ≤ ‖c‖ * exp (1000*firstLevel q)

theorem Band.ne {c : ℂ} (h : Band q c) : c ≠ 0 := by
  intro he
  have hh := h.2
  norm_num [he] at hh

variable {a : Coordinate P}

def tinyEdges (a : Coordinate P) (q : ℝ) (S : Finset ℂ) :=
  (S ×ˢ S).filter fun t => exp (400*firstLevel q)*‖a.val t.2 - a.val t.1‖ ≤ 1

theorem Normalized.tiny_bound (ha : Normalized a q S) (h : Large P.card q C) :
    ((Scale.tinyEdges a q S).card:ℝ) ≤ exp (-firstLevel q)*P.card^2 := by
  have hm : ∀ t ∈ Scale.tinyEdges a q S, t.1 ∈ P := by
    intro t ht
    exact ha.sub (mem_product.mp (mem_filter.mp ht).1).1
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (s:=Scale.tinyEdges a q S) (t:=P) hm,
    Nat.cast_sum,sq,← mul_assoc, mul_comm _ (P.card:ℝ),← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  apply le_trans _ (ha.disk _ ⟨le_rfl,h.first⟩ (a.val x)).le
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.snd
  · intro p hp
    obtain ⟨hm,he⟩ := mem_filter.mp hp
    obtain ⟨hm,hp'⟩ := mem_filter.mp hm
    rw [← he]
    exact mem_filter.mpr ⟨(mem_product.mp hm).2,hp'⟩
  intro p hp t ht he
  exact Prod.ext ((mem_filter.mp hp).2.trans (mem_filter.mp ht).2.symm) he

theorem Normalized.band (ha : Normalized a q S) (h : Large P.card q C)
    {z : Comparison} (hz : z ∈ all S)
    (hl : z.1 ∉ tinyEdges a q S) (hr : z.2 ∉ tinyEdges a q S) :
    Band q (a.slope (ofPair z)) := by
  have hh := comparisons_mono (offDiag_mono ha.sub) lengthOf hz
  let v := fun t : Segment => ‖a.val t.2 - a.val t.1‖
  let B := exp (400*firstLevel q)
  have hp (t) (ht : t ∈ S.offDiag) (hn : t ∉ tinyEdges a q S) :
      1 ≤ B*v t ∧ v t ≤ B+B := by
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp ht
    refine ⟨le_of_not_gt fun hb => hn (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hb.le⟩),
      norm_sub_le_of_le (ha.bounded _ hy) (ha.bounded _ hx)⟩
  have ht : B*(B+B) ≤ exp (1000*firstLevel q) := by
    unfold B
    cap_bound
    rw [max_self]
    linarith [h.ge,large_level h.size (le_refl (firstLevel q))]
  obtain ⟨h₁,h₂,_⟩ := mem_comparisons.mp hz
  obtain ⟨h₃,h₄⟩ := hp _ h₁ hl
  obtain ⟨h₅,h₆⟩ := hp _ h₂ hr
  have he : v z.2 = ‖a.slope (ofPair z)‖ * v z.1 := by
    simpa only [v,left,right,norm_mul] using congrArg norm
      (a.rel _ _ (right_mem hh) _ (left_mem hh))
  have hb : 0 ≤ B := (exp_pos _).le
  constructor
  · apply le_trans _ ht
    calc
      _ ≤ ‖a.slope (ofPair z)‖ * (B*v z.1) := le_mul_of_one_le_right (by positivity) h₃
      _ = B*v z.2 := by rw [he];ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₆ hb
  apply h₅.trans
  rw [he,mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h₄ hb).trans ht)
    (norm_nonneg _)

end Erdos89.Scale
