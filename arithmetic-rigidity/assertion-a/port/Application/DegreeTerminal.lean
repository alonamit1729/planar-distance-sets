module

public import Reusable.InformationTheory.PartitionOverlap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From (8.3) and the occupied label count to terminal entropy
-/

public section
open Finset InformationTheory Real
namespace PriceEntropy

/-- Upper multiplicities in the terminal partition and an overlap count
are enough to transfer the label count to entropy in any last-step grid.
There is no need for lower multiplicities or small doubling here. -/
theorem degree_terminal_entropy {X I G : Type*} [DecidableEq I] [DecidableEq G]
    {s : Finset X} {n H B : ℝ} (i : X → I) (g : X → G)
    (hs : s.Nonempty) (hn : n ≤ 2 * (s.card : ℝ))
    (hcount : ∀ a ∈ s.image i, ((s.filter fun x => i x = a).card : ℝ) ≤
      n * exp H / (s.image i).card)
    (ho : ∀ a, (((s.filter fun x => g x = a).image i).card : ℝ) ≤ exp B) :
    log ((s.image i).card : ℝ) - H - log 2 - B ≤
      finsetLabelEntropy s (fun _ => (s.card : ℝ)⁻¹) g := by
  let p := fun _ : X => (s.card : ℝ)⁻¹
  have hsc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hic : (0 : ℝ) < (s.image i).card := Nat.cast_pos.mpr (card_pos.mpr (hs.image i))
  have hp : ∀ a ∈ s, 0 ≤ p a := fun _ _ => (inv_pos.mpr hsc).le
  have h₁ : ∑ a ∈ s, p a = 1 := by
    rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hsc.ne']
  have he : log ((s.image i).card : ℝ) - H - log 2 ≤ finsetLabelEntropy s p i := by
    rw [finsetLabelEntropy, ← neg_le_neg_iff, neg_neg, ← one_mul (-(log _ - H - log 2)),
      ← h₁, sum_mul]
    refine sum_le_sum fun a ha => mul_le_mul_of_nonneg_left ?_ (hp a ha)
    let b := s.filter fun x => i x = i a
    have hb : (0 : ℝ) < b.card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,rfl⟩⟩)
    have hmass : (b.card : ℝ) * (s.card : ℝ)⁻¹ ≤ 2 * exp H / (s.image i).card := by
      rw [← div_eq_mul_inv, div_le_iff₀ hsc]
      exact (hcount _ (mem_image_of_mem i ha)).trans
        ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hn (exp_pos H).le)
          hic.le).trans_eq (by ring))
    rw [sum_const, nsmul_eq_mul]
    refine (log_le_log (mul_pos hb (inv_pos.mpr hsc)) hmass).trans_eq ?_
    rw [log_div (by positivity) hic.ne', log_mul (by norm_num) (exp_pos H).ne', log_exp]
    ring
  exact sub_le_iff_le_add.mpr (he.trans (finsetLabelEntropy_le_of_overlap hp h₁ g i ho))

end PriceEntropy

