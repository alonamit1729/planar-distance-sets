module

public import Erdos89.Riesz

@[expose] public section

/-!
# A tilt on the large spectrum

We compare one Riesz product on the entire group and on the set T.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

open scoped ComplexConjugate
variable {T D : Finset G}

def tilt (T : Finset G) (χ : AddChar G ℂ) :=
  conj (charSum T χ) / (32 * (T.card:ℂ))

omit [DecidableEq G] in
theorem tilt_norm (hT : T.Nonempty) (χ : AddChar G ℂ) : ‖tilt T χ‖ ≤ 1/32 := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  rw [tilt,norm_div,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  norm_num
  rw [div_le_iff₀ (by positivity)]
  linarith [charSum_le T χ]

def slope (T : Finset G) (χ : AddChar G ℂ) (x : G) :=
  2 * (tilt T χ * χ x).re - 1/128

omit [DecidableEq G] in
theorem tilt_sum (hT : T.Nonempty) {χ : AddChar G ℂ} (hχ : χ ∈ spec T) :
    (T.card:ℝ)/128 ≤ ∑ x ∈ T, slope T χ x := by
  have ht := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr hT)
  have h₁ : (T.card:ℝ) ≤ 2 * ‖charSum T χ‖ := (mem_filter.mp hχ).2
  have h₂ := pow_le_pow_left₀ ht.le h₁ 2
  have h₃ : (T.card:ℝ)/128 ≤ (tilt T χ * charSum T χ).re := by
    rw [tilt,div_mul_eq_mul_div,mul_comm (conj _),Complex.mul_conj,Complex.normSq_eq_norm_sq]
    have h₀ : (32:ℂ)*T.card = ↑((32:ℝ)*T.card) := by push_cast; rfl
    rw [h₀,← Complex.ofReal_div,Complex.ofReal_re,le_div_iff₀ (by positivity)]
    linarith
  unfold slope
  rw [sum_sub_distrib,← mul_sum,← Complex.re_sum,← mul_sum,sum_const,nsmul_eq_mul]
  unfold charSum at h₃
  linarith

theorem tilt_exp {z : ℂ} (h : ‖z‖ ≤ 1/32) :
    Real.exp (2*z.re-1/128) ≤ ‖1+z‖^2 := by
  have hh := (Complex.abs_re_le_norm z).trans h
  let x := 2*z.re-1/128
  have h' : |x| ≤ 9/128 := by
    unfold x
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hh).1,(abs_le.mp hh).2]
  have hs := pow_le_pow_left₀ (abs_nonneg x) h' 2
  rw [sq_abs] at hs
  have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (h'.trans (by norm_num)))).2
  change Real.exp x ≤ _
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.add_re,Complex.one_re,Complex.add_im,
    Complex.one_im]
  unfold x at *
  nlinarith [sq_nonneg z.im]

theorem exp_sum_lower {ι : Type*} (S : Finset ι) (f : ι → ℝ) (c : ℝ)
    (h : S.card * c ≤ ∑ i ∈ S, f i) :
    S.card * Real.exp c ≤ ∑ i ∈ S, Real.exp (f i) := by
  have h₀ (i : ι) : Real.exp c * ((f i - c) + 1) ≤ Real.exp (f i) := by
    apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos c).le).trans_eq
    rw [← Real.exp_add,add_sub_cancel]
  apply le_trans _ (sum_le_sum fun i _ => h₀ i)
  rw [← mul_sum,sum_add_distrib,sum_sub_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left h (Real.exp_pos c).le]

omit [DecidableEq G] in
theorem riesz_lower (hT : T.Nonempty) {S : Finset (AddChar G ℂ)} (hs : S ⊆ spec T) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤ ∑ x ∈ T, ‖riesz S (tilt T) x‖^2 := by
  apply le_trans (b := ∑ x ∈ T, Real.exp (∑ χ ∈ S, slope T χ x))
  · apply exp_sum_lower
    rw [sum_comm]
    apply le_trans _ (sum_le_sum (s:=S) (fun χ h => tilt_sum hT (hs h)))
    rw [sum_const,nsmul_eq_mul]
    ring_nf
    exact le_rfl
  apply sum_le_sum
  intro x _
  rw [Real.exp_sum,riesz,norm_prod,← prod_pow]
  apply prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
  intro χ _
  exact tilt_exp (by rw [norm_mul,AddChar.norm_apply,mul_one]; exact tilt_norm hT χ)

end Erdos89.Additive
