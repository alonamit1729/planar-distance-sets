module

-- Modified in planar-distance-sets (arithmetic-rigidity/price-library/every-ratio-4.37.1) for Lean 4.37.1 and its Mathlib (2027-01-02).

public import Erdos89.AlmostPeriods

@[expose] public section

/-!
# A dense set of shifts with a large iterated correlation

The number of letters in each sample is cubic in the walk length.
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

/-- Density assumption in terms of the walk length. -/
def Dense (A : Finset G) (l : ℕ) : Prop :=
  (Fintype.card G:ℝ) ≤ Real.exp ((l:ℝ)/8) * A.card

omit [DecidableEq G] in
theorem Dense.nonempty (h : Dense A l) : A.Nonempty := by
  by_contra! e
  have ha : A.card = 0 := card_eq_zero.mpr e
  unfold Dense at h
  rw [ha,Nat.cast_zero,mul_zero] at h
  exact (Nat.cast_pos (α:=ℝ) |>.mpr Fintype.card_pos).not_ge h

omit [DecidableEq G] in
theorem Dense.parameters (h : Dense A l) (hl : 64 ≤ l) :
    4 * Fintype.card G * Real.exp (-((↑(1024*l^3 : ℕ)):ℝ)*(1/(8*(l:ℝ)))^2/4) ≤
      1/(8*(l:ℝ)) * A.card := by
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hp : 0 < (l:ℝ) := by linarith
  push_cast
  rw [show -(1024*(l:ℝ)^3)*(1/(8*(l:ℝ)))^2/4 = -(4*(l:ℝ)) by field_simp; ring,
    Real.exp_neg,← div_eq_mul_inv,one_div,inv_mul_eq_div, div_le_div_iff₀
      (Real.exp_pos _) (by positivity)]
  have hq : 32 * l ≤ Real.exp (3 * (l:ℝ)) := by
    have hh : Real.exp (3 * (l:ℝ)) = Real.exp (l:ℝ) ^ 3 := by
      simpa using Real.exp_natCast_mul 3 (l:ℝ)
    rw [hh]
    have hu : (l:ℝ) ≤ Real.exp l := by linarith [Real.add_one_le_exp (l:ℝ)]
    apply le_trans _ (pow_le_pow_left₀ hp.le hu 3)
    have hx : (32:ℝ) ≤ (l:ℝ)^2 := by nlinarith
    linarith [mul_le_mul_of_nonneg_right hx hp.le]
  calc
    _ = (32*(l:ℝ)) * Fintype.card G := by ring
    _ ≤ Real.exp (3*(l:ℝ)) * (Real.exp ((l:ℝ)/8) * A.card) :=
      mul_le_mul hq h (by positivity) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← mul_assoc, ← Real.exp_add,mul_comm]
      gcongr
      linarith

omit [DecidableEq G] in
theorem Dense.transfer (h : Dense A l) (hl : 64 ≤ l) {w : ℕ} {T : Finset G}
    (hw : A.card ^ (1024*l^3) ≤ 2*w)
    (ht : w * Fintype.card G ≤ T.card * Fintype.card G ^ (1024*l^3)) :
    (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card := by
  let k := 1024*l^3
  have hc : (A.card:ℝ)^k ≤ 2*(w:ℝ) := by unfold k; exact_mod_cast hw
  have ht' : (w:ℝ)*Fintype.card G ≤ T.card*(Fintype.card G:ℝ)^k := by
    unfold k
    exact_mod_cast ht
  have ha := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr h.nonempty)
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hl₄ : (l:ℝ) ≤ (l:ℝ)^4 := by
    exact le_self_pow₀ (by linarith) (by decide)
  have he : 2 * Real.exp ((l:ℝ) / 8)^k ≤ Real.exp (1024 * (l:ℝ)^4) := by
    rw [← Real.exp_nat_mul]
    have he₀ : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    apply (mul_le_mul_of_nonneg_right he₀ (Real.exp_pos _).le).trans
    rw [← Real.exp_add,Real.exp_le_exp]
    unfold k
    push_cast
    linarith
  apply le_of_mul_le_mul_right _ (show 0 < (A.card:ℝ)^k by positivity)
  calc
    _ ≤ Fintype.card G * (2*(w:ℝ)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = 2 * ((w:ℝ)*Fintype.card G) := by ring
    _ ≤ 2 * (T.card * (Real.exp ((l:ℝ)/8)*A.card)^k) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact ht'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h k)
        (by positivity))
    _ = 2 * Real.exp ((l:ℝ) / 8)^k * T.card * (A.card:ℝ)^k := by rw [mul_pow]; ring
    _ ≤ _ := by gcongr


/-- All l-term walks in T preserve correlation. No difference between a
random walk and a worst-case walk is needed for this part. -/
theorem Dense.walk (h : Dense A l) (hl : 64 ≤ l) {p : G → ℝ}
    (hp : ∀ x, 0 ≤ p x ∧ p x ≤ 1) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ w : Fin l → T, correlate A p 0 ≤ correlate A p (∑ i, (w i:G)) + (A.card:ℝ)^2/2 := by
  let t : ℝ := 1/(8*(l:ℝ))
  let k := 1024*l^3
  let W := accurate (centered A p) k t A.card
  have hl' : (64:ℝ) ≤ l := by exact_mod_cast hl
  have hl₀ : 0 < l := by omega
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := by unfold t; rw [div_le_iff₀ (by positivity)]; linarith
  have hk : 0 < k := by unfold k; positivity
  have ha := card_pos.mpr h.nonempty
  have hw : A.card^k ≤ 2 * W.card := by
    rw [← Fintype.card_coe]
    exact accurate_card (centered_abs h.nonempty hp) (centered_sum h.nonempty p)
      ht hu (by positivity) (h.parameters hl)
  have hw' : 0 < W.card := Nat.pos_of_mul_pos_left ((by positivity : 0 < A.card^k).trans_le hw)
  obtain ⟨v,hv,T,hT,hsh⟩ := shifts_of_words W (card_pos.mp hw')
  refine ⟨T, h.transfer hl hw hT,?_⟩
  intro w
  have he (s : Finset (Fin l)) : correlate A p 0 ≤
      correlate A p (∑ i ∈ s, (w i:G)) + s.card * (4*t*A.card^2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      obtain ⟨u,hu',he⟩ := hsh (w i) (w i).property
      have hh := shift_estimate h.nonempty hp hk ht hv hu' he (∑ j ∈ s, (w j:G))
      rw [sum_insert hi,add_comm (w i:G),card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      linarith
  have e := he univ
  rw [card_univ,Fintype.card_fin] at e
  apply e.trans_eq
  congr 1
  unfold t
  field_simp
  ring

end Erdos89.Additive
