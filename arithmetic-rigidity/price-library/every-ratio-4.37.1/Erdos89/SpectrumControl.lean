module

public import Erdos89.Spectrum

@[expose] public section

/-!
# A neighborhood of zero in four differences
-/

noncomputable section
open Finset
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]
variable {A : Finset G} {k l : ℕ} {t K : ℝ}

open scoped ComplexConjugate
variable {T D : Finset G}

theorem walk_bound (h : Dense A l) (hl : 64 ≤ l) {x : G}
    (hx : ∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) (D : Finset G) :
    |walkDiff A D T l x| ≤ (T.card:ℝ)^l * ((A.card:ℝ)^2 / 4) := by
  have h₀ : ‖(Fintype.card G:ℂ) * walkDiff A D T l x‖ ≤
      Real.exp (-(l:ℝ)/4) * (T.card:ℝ)^l * ((Fintype.card G:ℝ) * A.card * Fintype.card G) := by
    rw [walk_expand]
    apply (norm_sum_le _ _).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left (coeff_sum A D) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro χ _
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (walk_factor hl hx χ) (norm_nonneg _)
  have h₁ : Real.exp (-(l:ℝ)/4) * Fintype.card G ≤ (A.card:ℝ)/4 := by
    apply (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le).trans
    rw [← mul_assoc, ← Real.exp_add,show -(l:ℝ)/4+l/8 = -((l:ℝ)/8) by ring, Real.exp_neg,
      inv_mul_eq_div]
    apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
    linarith [Real.add_one_le_exp ((l:ℝ)/8),show (64:ℝ) ≤ l by exact_mod_cast hl]
  rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs] at h₀
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card G by positivity)
  linarith [mul_le_mul_of_nonneg_left h₁
    (show 0 ≤ (Fintype.card G:ℝ)*A.card*(T.card:ℝ)^l by positivity)]

theorem pos_summand {ι : Type*} {S : Finset ι} {f : ι → ℝ}
    (h : 0 < ∑ i ∈ S, f i) : ∃ i ∈ S, 0 < f i := by
  by_contra! h'
  exact h.not_ge (sum_nonpos h')

omit [Fintype G] in
theorem correlate_support {x : G} (h : 0 < correlate A (test (A-A)) x) :
    x ∈ 2 • A - 2 • A := by
  obtain ⟨a,ha,h⟩ := pos_summand h
  obtain ⟨b,hb,h⟩ := pos_summand h
  have hx : x + a - b ∈ A-A := by
    by_contra hn
    simp [test,hn] at h
  obtain ⟨c,hc,d,hd,e⟩ := mem_sub.mp hx
  rw [two_nsmul]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a) = (c-d)+b-a by abel,e]; abel⟩

omit [Fintype G] in
theorem cancel_walk {x u : G} (h : 0 < correlate A (test (A-A)) u)
    (h' : 0 < correlate A (test (A-A)) (x+u)) :
    x ∈ 4 • A - 4 • A := by
  obtain ⟨a,ha,b,hb,he⟩ := mem_sub.mp (correlate_support h)
  obtain ⟨c,hc,d,hd,hf⟩ := mem_sub.mp (correlate_support h')
  rw [show 4 • A = 2 • A + 2 • A by rw [← add_nsmul]]
  exact mem_sub.mpr ⟨c+b,mem_add.mpr ⟨c,hc,b,hb,rfl⟩,d+a,
    mem_add.mpr ⟨d,hd,a,ha,rfl⟩,by rw [show c+b-(d+a) = (c-d)-(a-b) by abel,hf,he]; abel⟩

theorem Dense.spectrum (h : Dense A l) (hl : 64 ≤ l) :
    ∃ T : Finset G, (Fintype.card G:ℝ) ≤ Real.exp (1024 * (l:ℝ)^4) * T.card ∧
      ∀ x, (∀ χ ∈ spec T, ‖χ x-1‖ ≤ Real.exp (-(l:ℝ)/4)) → x ∈ 4 • A - 4 • A := by
  have ha : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr h.nonempty)
  obtain ⟨T,hT,hw⟩ := h.walk hl (p := test (A-A)) (by intro x; unfold test; split <;> norm_num)
  have ht : (0:ℝ) < T.card := pos_of_mul_pos_right
    ((show (0:ℝ) < Fintype.card G by positivity).trans_le hT) (Real.exp_pos _).le
  refine ⟨T,hT,?_⟩
  intro x hx
  by_contra he
  have h₀ := (abs_le.mp (walk_bound h hl hx (A-A))).1
  have h₁ (w : Fin l → T) :
      correlate A (test (A-A)) (x+walkSum w) - correlate A (test (A-A)) (walkSum w) ≤
        -((A.card:ℝ)^2/2) := by
    have hu := hw w
    rw [test_zero] at hu
    have hp : (A.card:ℝ)^2 ≤ correlate A (test (A-A)) (walkSum w) + (A.card:ℝ)^2/2 := hu
    have hq : correlate A (test (A-A)) (x+walkSum w) ≤ 0 :=
      le_of_not_gt fun hz => he (cancel_walk (by nlinarith) hz)
    linarith
  have h₂ := sum_le_sum (s:=univ) (fun w _ => h₁ w)
  rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_coe,Nat.cast_pow] at h₂
  unfold walkDiff at h₀
  linarith [show 0 < (T.card:ℝ)^l * (A.card:ℝ)^2 by positivity]

end Erdos89.Additive
