module

public import Erdos89.Frequencies

@[expose] public section

/-!
# Smoothing away the small Fourier coefficients with a walk
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

open scoped ComplexConjugate
variable {T D : Finset G}

def walkSum (w : Fin l → T) : G := ∑ i, (w i:G)

omit [Fintype G] [DecidableEq G] in
theorem apply_sum {ι : Type*} (s : Finset ι) (w : ι → G) (χ : AddChar G ℂ) :
    χ (∑ i ∈ s, w i) = ∏ i ∈ s, χ (w i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,prod_insert hi,AddChar.map_add_eq_mul,ih]

omit [Fintype G] [DecidableEq G] in
theorem walk_char (T : Finset G) (l : ℕ) (χ : AddChar G ℂ) :
    (∑ w : Fin l → T, χ (walkSum w)) = charSum T χ ^ l := by
  simp only [walkSum,apply_sum]
  rw [word_product (fun a : T => χ (a:G)),sum_coe_sort]
  rfl

def spec (T : Finset G) : Finset (AddChar G ℂ) :=
  univ.filter fun χ => (T.card:ℝ) ≤ 2 * ‖charSum T χ‖

omit [DecidableEq G] in
theorem walk_factor (hl : 64 ≤ l) {x : G}
    (hx : ∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4))
    (χ : AddChar G ℂ) :
    ‖(χ x - 1) * charSum T χ ^ l‖ ≤ Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l := by
  rw [norm_mul,norm_pow]
  by_cases h : χ ∈ spec T
  · exact mul_le_mul (hx χ h) (pow_le_pow_left₀ (norm_nonneg _) (charSum_le T χ) _)
      (by positivity) (by positivity)
  have hh : ‖charSum T χ‖ ≤ (T.card:ℝ)/2 := by
    simp only [spec,mem_filter,mem_univ,true_and,not_le] at h
    linarith
  have h₂ : ‖χ x - 1‖ ≤ 2 := (norm_sub_le _ _).trans (by simp [AddChar.norm_apply]; norm_num)
  apply (mul_le_mul h₂ (pow_le_pow_left₀ (norm_nonneg _) hh l)
    (by positivity) (by positivity)).trans
  rw [div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹),mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h' : (2:ℝ)⁻¹ ≤ Real.exp (-(1/2:ℝ)) := by
    rw [Real.exp_neg,← one_div,← one_div]
    apply one_div_le_one_div_of_le (Real.exp_pos (1/2)) (b:= (2:ℝ))
    ·
      apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by norm_num) (by decide : (2:ℕ) ≠ 0)).mp
      rw [sq,← Real.exp_add,show (1:ℝ)/2+1/2 = 1 by norm_num]
      linarith [Real.exp_one_lt_d9]
  have h₁ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  apply (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h' l)
    (by positivity) (by positivity)).trans
  rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
  linarith [show (64:ℝ) ≤ l by exact_mod_cast hl]

def walkDiff (A D T : Finset G) (l : ℕ) (x : G) : ℝ :=
  ∑ w : Fin l → T, (correlate A (test D) (x+walkSum w) - correlate A (test D) (walkSum w))

theorem walk_expand (A D T : Finset G) (l : ℕ) (x : G) :
    (Fintype.card G:ℂ) * walkDiff A D T l x =
    ∑ χ : AddChar G ℂ, (χ x-1) * charSum T χ ^ l * coeff A D χ := by
  simp only [walkDiff,Complex.ofReal_sum,Complex.ofReal_sub,mul_sum,mul_sub,
    correlate_expand,← sum_sub_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro χ _
  rw [← walk_char]
  simp only [mul_sum,sum_mul,AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro w _
  ring

end Erdos89.Additive
