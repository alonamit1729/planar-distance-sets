module

public import Erdos89.Sampling

@[expose] public section

/-!
# Simultaneous approximation on all translates of a small set

A word is allowed to fail the pointwise test at a small absolute number
of arguments. Thus the same word works on *every* translate, with a
controlled error in the sum.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {α β : Type*} [Fintype α] [Fintype β] {t m : ℝ} {k : ℕ}

def err (f : β → α → ℝ) (w : Fin k → α) (x : β) : ℝ := ∑ i, f x (w i)

def badArgs (f : β → α → ℝ) (t : ℝ) (w : Fin k → α) : Finset β :=
  univ.filter fun x => k*t < |err f w x|

def accurate (f : β → α → ℝ) (k : ℕ) (t m : ℝ) : Finset (Fin k → α) :=
  univ.filter fun w => ((badArgs f t w).card:ℝ) ≤ t*m

variable {f : β → α → ℝ}

theorem badArgs_sum (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a = 0)
    (ht : 0 ≤ t) (hu : t ≤ 1) (k : ℕ) :
    ∑ w : Fin k → α, ((badArgs f t w).card:ℝ) ≤
      Fintype.card β * (2 * ((Fintype.card α:ℝ)^k * Real.exp (-(k:ℝ)*t^2/4))) := by
  unfold badArgs
  simp_rw [← sum_boole]
  rw [sum_comm]
  conv_rhs => rw [← card_univ,← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro x _
  rw [sum_boole]
  exact outliers_bound (hf x) (hs x) ht hu k

theorem accurate_card (hf : ∀ x a, |f x a| ≤ 1) (hs : ∀ x, ∑ a, f x a = 0)
    (ht : 0 < t) (hu : t ≤ 1) (hm : 0 < m)
    (h : 4 * Fintype.card β * Real.exp (-(k:ℝ)*t^2/4) ≤ t*m) :
    Fintype.card α ^ k ≤ 2 * (accurate f k t m).card := by
  let S := univ \ accurate f k t m
  have h₁ : (S.card:ℝ) * (t*m) ≤ ∑ w : Fin k → α, ((badArgs f t w).card:ℝ) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun _ _ _ => Nat.cast_nonneg _))
    apply sum_le_sum
    intro w hw
    exact le_of_not_ge fun h' => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨mem_univ _,h'⟩)
  have he := h₁.trans (badArgs_sum hf hs ht.le hu k)
  have hp := mul_le_mul_of_nonneg_right h (show 0 ≤ (Fintype.card α:ℝ)^k by positivity)
  have h₂ : 2*S.card ≤ Fintype.card α ^ k := by
    suffices (2:ℝ)*S.card ≤ (Fintype.card α:ℝ)^k by exact_mod_cast this
    apply le_of_mul_le_mul_left _ (show 0 < t*m by positivity)
    linarith
  have h₃ : S.card + (accurate f k t m).card = Fintype.card α ^ k := by
    rw [show S = univ \ accurate f k t m by rfl,
      card_sdiff_add_card_eq_card (subset_univ _),card_univ,Fintype.card_fun,Fintype.card_fin]
  omega

theorem accurate_error (hf : ∀ x a, |f x a| ≤ 1) (ht : 0 ≤ t)
    {w : Fin k → α} (hw : w ∈ accurate f k t m)
    {S : Finset β} (hS : (S.card:ℝ) = m) :
    |∑ x ∈ S, err f w x| ≤ 2*k*t*m := by
  have hba := (mem_filter.mp hw).2
  have he (x : β) : |err f w x| ≤ (k:ℝ)*t + (if x ∈ badArgs f t w then (k:ℝ) else 0) := by
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_card_nsmul univ (fun i => |f x (w i)|) 1 (fun _ _ => hf _ _)
    · rename_i h
      rw [add_zero]
      exact le_of_not_gt fun hx => h (mem_filter.mpr ⟨mem_univ _,hx⟩)
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => he x)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,← sum_filter,sum_const,nsmul_eq_mul]
  have hle : S.filter (fun x => x ∈ badArgs f t w) ⊆ badArgs f t w := fun _ h => (mem_filter.mp h).2
  linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans hba)
    (Nat.cast_nonneg k)]

end Erdos89.Additive
