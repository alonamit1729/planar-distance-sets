module

public import Erdos89.Tilt

@[expose] public section

/-!
# A low rank set of frequencies controlling the large spectrum
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

open scoped ComplexConjugate
variable {T D : Finset G}

omit [DecidableEq G] in
theorem dissociated_bound {S : Finset (AddChar G ℂ)} (hT : T.Nonempty) (hs : S ⊆ spec T)
    (h : MulDissociated (↑S : Set (AddChar G ℂ))) :
    T.card * Real.exp ((S.card:ℝ)/128) ≤
      Fintype.card G * Real.exp ((S.card:ℝ)/1024) := by
  apply (riesz_lower hT hs).trans
  apply (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)).trans
  rw [riesz_energy _ h]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply (Real.prod_one_add_le_exp_sum S (fun _ => sq_nonneg _)).trans
  apply Real.exp_le_exp.mpr
  apply le_trans (b := ∑ _ ∈ S, (1:ℝ)/1024)
  · exact sum_le_sum fun χ _ => (pow_le_pow_left₀ (norm_nonneg _) (tilt_norm hT χ) 2).trans_eq
      (by norm_num)
  rw [sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

omit [DecidableEq G] in
theorem chang (hT : (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 262144 * l^4 ∧ spec T ⊆ S.mulSpan := by
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  have h (S : Finset (AddChar G ℂ)) (hS : S ⊆ spec T) (hs : MulDissociated (↑S : Set (AddChar G ℂ))) :
      S.card ≤ 262144 * l^4 := by
    have ha := dissociated_bound (card_pos.mp (Nat.cast_pos.mp ht)) hS hs
    have hb := ha.trans (mul_le_mul_of_nonneg_right hT (Real.exp_pos _).le)
    rw [mul_comm _ (T.card:ℝ),mul_assoc,← Real.exp_add] at hb
    have he := Real.exp_le_exp.mp (le_of_mul_le_mul_left hb ht)
    have hh : (S.card:ℝ) ≤ 262144 * (l:ℝ)^4 := by linarith [Nat.cast_nonneg (α:=ℝ) S.card]
    exact_mod_cast hh
  obtain ⟨S,_,hs,hh⟩ := exists_subset_mulSpan_card_le_of_forall_mulDissociated h
  exact ⟨S,hs,hh⟩

omit [DecidableEq G] in
theorem prod_close {ι : Type*} (s : Finset ι) (f : ι → AddChar G ℂ) (x : G) :
    ‖(∏ i ∈ s, f i) x - 1‖ ≤ ∑ i ∈ s, ‖f i x - 1‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,AddChar.mul_apply]
    let y := (∏ j ∈ s, f j) x
    have he : f i x * y - 1 = (f i x-1)*y+(y-1) := by ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,show ‖y‖ = 1 from AddChar.norm_apply ..,mul_one]
    exact add_le_add le_rfl ih

omit [DecidableEq G] in
theorem span_close {S : Finset (AddChar G ℂ)} {χ : AddChar G ℂ} (h : χ ∈ S.mulSpan) (x : G) :
    ‖χ x - 1‖ ≤ ∑ γ ∈ S, ‖γ x - 1‖ := by
  obtain ⟨ε,hε,rfl⟩ := mem_mulSpan.mp h
  apply (prod_close S (fun i => i ^ ε i) x).trans
  apply sum_le_sum
  intro i _
  rw [AddChar.zpow_apply]
  rcases hε i with hh | hh | hh
  · rw [hh,zpow_neg_one,AddChar.inv_apply_eq_conj,← Complex.norm_conj (i x-1),map_sub,map_one]
  · rw [hh,zpow_zero,sub_self,norm_zero]
    exact norm_nonneg _
  rw [hh,zpow_one]

/-- A dense difference theorem with explicit polynomial dependence on the
logarithm of the inverse density. -/
theorem Dense.bohr (h : Dense A l) (hl : 64 ≤ l) :
    ∃ S : Finset (AddChar G ℂ), S.card ≤ 262144 * l^4 ∧
      ∀ x, (∑ χ ∈ S, ‖χ x-1‖) ≤ Real.exp (-(l:ℝ)/4) → x ∈ 4 • A - 4 • A := by
  obtain ⟨T,hT,hx⟩ := h.spectrum hl
  obtain ⟨S,hs,he⟩ := chang hT
  exact ⟨S,hs,fun x h => hx x (fun _ hχ => (span_close (he hχ) x).trans h)⟩

end Erdos89.Additive
