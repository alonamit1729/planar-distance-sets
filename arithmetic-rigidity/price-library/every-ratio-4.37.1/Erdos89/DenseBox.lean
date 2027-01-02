module

public import Erdos89.CharacterPhase

@[expose] public section

/-!
# Dense Bogolyubov–Ruzsa theorem, with explicit parameters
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

private theorem costs {d L : ℝ} (hd : 1 ≤ d) (hL : L ≤ d) :
    d^2 * Real.exp (-(3*d)) ≤ Real.exp (-L/4) ∧ d * Real.exp (-(3*d)) ≤ 1 := by
  have h₀ : 0 < d := by linarith
  have h₁ : d ≤ Real.exp d := by linarith [Real.add_one_le_exp d]
  constructor
  · apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h₀.le h₁ 2) (Real.exp_pos _).le).trans
    rw [sq,← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  apply (mul_le_mul_of_nonneg_right h₁ (Real.exp_pos _).le).trans
  rw [← Real.exp_add,Real.exp_le_one_iff]
  linarith

private theorem volume_cost {r m d : ℕ} (hd : 1 ≤ d) (hr : r ≤ m) (hm : m ≤ d) :
    24^m * ((6:ℝ)^(r^2)*(1 / Real.exp (-(3*(d:ℝ))))^r) ≤ Real.exp (32 * (d:ℝ)^2) := by
  have h₁ : (24:ℝ) ≤ Real.exp 24 := by linarith [Real.add_one_le_exp 24]
  have h₂ : (6:ℝ) ≤ Real.exp 5 := by linarith [Real.add_one_le_exp 5]
  rw [Real.exp_neg,one_div,inv_inv]
  have h₃ : (1:ℝ) ≤ d := by exact_mod_cast hd
  apply le_trans (b := Real.exp 24 ^ d * (Real.exp 5 ^ (d^2) * Real.exp (3*d)^d))
  · have h₄ : 1 ≤ Real.exp (3*(d:ℝ)) := Real.one_le_exp_iff.mpr (by positivity)
    have hr' := hr.trans hm
    have ha := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 24) hm).trans
      (pow_le_pow_left₀ (by norm_num) h₁ d)
    have hb := (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 6) (Nat.pow_le_pow_left hr' 2)).trans
      (pow_le_pow_left₀ (by norm_num) h₂ (d^2))
    have he := pow_le_pow_right₀ h₄ hr'
    exact mul_le_mul ha (mul_le_mul hb he (by positivity) (by positivity)) (by positivity) (by positivity)
  rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,
    Real.exp_le_exp,Nat.cast_pow]
  nlinarith

theorem box_of_chars {d : ℕ} (hd : 1 ≤ d) (hl : l ≤ d) {S : Finset (AddChar G ℂ)}
    (hs : S.card ≤ d) (h : ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x ∈ A) :
    ∃ r ≤ d, ∃ B ⊆ A, Boxed r B ∧
      (Fintype.card G:ℝ) ≤ Real.exp (32 * (d:ℝ)^2) * B.card := by
  let f := args S
  let δ := Real.exp (-(3*(d:ℝ)))
  let X := smallBall f 1
  let r := finrank ℝ (space f X)
  have hf : Phase f := args_phase S
  have hfr : finrank ℝ (S → ℝ) = S.card := by rw [finrank_pi,Fintype.card_coe]
  have hr : r ≤ S.card := (Submodule.finrank_le (space f X)).trans_eq hfr
  have hc := costs (by exact_mod_cast hd : (1:ℝ) ≤ d) (by exact_mod_cast hl : (l:ℝ) ≤ d)
  have hp : 0 < δ := Real.exp_pos _
  have hδ : (r:ℝ)*δ ≤ 1 := (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hr.trans hs)) hp.le).trans hc.2
  have hX : ∀ a b, a ∈ X → b ∈ X → ‖f a - f b‖ < 1 → a-b ∈ X := by
    intro a b _ _ hab
    exact mem_filter.mpr ⟨mem_univ _, (hf.sub _ _ hab.le).symm ▸ hab.le⟩
  obtain ⟨B,hb,hB,he⟩ := hf.box_aux hp zero_lt_one le_rfl
    (fun _ hx => (mem_filter.mp hx).2) hX r rfl hδ
  refine ⟨r,hr.trans hs,B,?_,hb,?_⟩
  · intro b hbb
    apply h
    apply (args_close S b).trans
    apply le_trans _ hc.1
    rw [sq,mul_assoc]
    exact mul_le_mul (Nat.cast_le.mpr hs) ((hB b hbb).2.trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr.trans hs)) hp.le))
      (norm_nonneg _) (Nat.cast_nonneg _)
  have h₀ := hf.first
  rw [hfr] at h₀
  apply h₀.trans
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (24:ℝ)^S.card)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (volume_cost hd hr hs) (Nat.cast_nonneg _)

theorem Dense.progression (h : Dense A l) (hl : 64 ≤ l) :
    ∃ r ≤ 262144 * l^4, ∃ B ⊆ 4 • A - 4 • A, Boxed r B ∧
      (Fintype.card G:ℝ) ≤ Real.exp (32 * (262144 * (l:ℝ)^4)^2) * B.card := by
  obtain ⟨S,hs,he⟩ := h.bohr hl
  have hd : l ≤ 262144*l^4 :=
    (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) l).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hp : 1 ≤ 262144*l^4 := by omega
  simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] using box_of_chars hp hd hs he

end Erdos89.Additive
