module

public import Erdos89.Successive
public import Erdos89.Chang

@[expose] public section

/-!
# Phases of characters
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

open scoped ComplexConjugate
variable {T D : Finset G}

open Module

def args (S : Finset (AddChar G ℂ)) (x : G) : S → ℝ :=
  fun χ => Complex.arg (χ.val x)

omit [DecidableEq G] in
theorem exp_arg (χ : AddChar G ℂ) (x : G) :
    Complex.exp (↑(Complex.arg (χ x)) * Complex.I) = χ x := by
  simpa only [AddChar.norm_apply,Complex.ofReal_one,one_mul] using Complex.norm_mul_exp_arg_mul_I (χ x)

theorem arg_small {x : ℝ} (h : ‖x‖ ≤ 1) :
    (Complex.exp (x*Complex.I)).arg = x := by
  rw [Complex.arg_exp_mul_I,toIocMod_eq_self]
  rw [Real.norm_eq_abs,abs_le] at h
  constructor <;> linarith [Real.pi_gt_three]

omit [DecidableEq G] in
theorem args_phase (S : Finset (AddChar G ℂ)) : Phase (args S) := by
  constructor
  · funext χ
    simp [args]
  · intro x
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    exact fun χ => (Complex.abs_arg_le_pi _).trans Real.pi_lt_four.le
  · intro a b h
    funext χ
    have h' := arg_small ((norm_le_pi_norm _ χ).trans h)
    simp only [Pi.add_apply,args,Complex.ofReal_add,add_mul,Complex.exp_add,exp_arg] at h'
    simp only [Pi.add_apply,args,AddChar.map_add_eq_mul]
    exact h'
  · intro a b h
    funext χ
    have h' := arg_small ((norm_le_pi_norm _ χ).trans h)
    simp only [Pi.sub_apply,args,Complex.ofReal_sub,sub_mul,Complex.exp_sub,exp_arg] at h'
    simp only [Pi.sub_apply,args,AddChar.map_sub_eq_div]
    exact h'

omit [DecidableEq G] in
theorem args_close (S : Finset (AddChar G ℂ)) (x : G) :
    (∑ χ ∈ S, ‖χ x-1‖) ≤ S.card * ‖args S x‖ := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro χ hχ
  apply le_trans _ (norm_le_pi_norm (args S x) (⟨χ,hχ⟩:S))
  have he := Complex.norm_exp_I_mul_ofReal_sub_one (Complex.arg (χ x))
  rw [mul_comm Complex.I, exp_arg] at he
  rw [he,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  change _ ≤ |Complex.arg (χ x)|
  exact (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]; ring)

end Erdos89.Additive
