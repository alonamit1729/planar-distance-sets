module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Choosing the two motions in §8.5

The objects counted are retained comparisons. Repetitions of the same
motion among different comparisons need no separate multiplicity bound.
-/

public section
open Finset Real
namespace PriceEntropy

/-- Simultaneous multiplier gaps for two distinct motions from one mesh
cell. The prescribed-slope count is required only at centers realized
by a retained comparison. The size hypothesis compares the total number
of comparisons with the actual number of occupied cells. -/
theorem exists_separated_motions {ρ ι γ κ : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq κ] (S : Finset ρ) (motion : ρ → γ) (m : ι → γ → ℂ) (key : ρ → κ)
    {G H : ℝ} {B : ℕ}
    (hsize : (S.image key).card * (Fintype.card ι * B) < S.card)
    (hcell : ∀ a ∈ S, ∀ b ∈ S, key a = key b →
      ∀ i, ‖m i (motion a) - m i (motion b)‖ ≤ 2 * exp (-(2 * H)))
    (hcount : ∀ a ∈ S, ∀ i,
      (S.filter fun b => ‖m i (motion a) - m i (motion b)‖ < exp (-G)).card ≤ B) :
    ∃ a ∈ S, ∃ b ∈ S, motion a ≠ motion b ∧ key a = key b ∧ ∀ i,
      exp (-G) ≤ ‖m i (motion a) - m i (motion b)‖ ∧
      ‖m i (motion a) - m i (motion b)‖ ≤ 2 * exp (-(2 * H)) := by
  classical
  have hf : ∃ z ∈ S.image key,
      Fintype.card ι * B < (S.filter fun a => key a = z).card := by
    by_contra! h
    apply hsize.not_ge
    have hk : Set.MapsTo key (S : Set ρ) (S.image key : Set κ) := fun _ ha => mem_image_of_mem _ ha
    rw [card_eq_sum_card_fiberwise hk]
    exact (sum_le_sum h).trans_eq (by rw [sum_const, smul_eq_mul])
  obtain ⟨z, _, hz⟩ := hf
  obtain ⟨a, ha⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hz)
  obtain ⟨ha, haz⟩ := mem_filter.mp ha
  let bad := fun i => S.filter fun b => ‖m i (motion a) - m i (motion b)‖ < exp (-G)
  have hu := card_biUnion_le_card_mul univ bad B (fun i _ => hcount a ha i)
  obtain ⟨b, hb, hb'⟩ := exists_mem_notMem_of_card_lt_card (hu.trans_lt hz)
  obtain ⟨hb, hbz⟩ := mem_filter.mp hb
  have he := haz.trans hbz.symm
  have hgap (i : ι) : exp (-G) ≤ ‖m i (motion a) - m i (motion b)‖ := by
    exact le_of_not_gt (fun h => hb' (mem_biUnion.mpr ⟨i, mem_univ i, mem_filter.mpr ⟨hb,h⟩⟩))
  refine ⟨a, ha, b, hb, ?_, he, fun i => ⟨hgap i, hcell a ha b hb he i⟩⟩
  intro h
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := hgap i
  rw [h, sub_self, norm_zero] at hi
  exact (exp_pos _).not_ge hi

end PriceEntropy
