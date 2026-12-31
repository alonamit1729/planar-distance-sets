module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# A covering bound from almost orthogonal phase functions

On any cell where all phases are within one radian of their respective
centers, their aligned sum has large real part. Pairwise cancellation
bounds its second moment over all samples.
-/

public section
open Finset Complex
open scoped ComplexConjugate

namespace Finset
variable {α β κ : Type*} [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]

private theorem sum_phase_correlation {t : β → α → ℝ} (b : β → ℝ)
    (h : ∀ i j, i ≠ j → ‖∑ x, exp (↑(t i x - t j x) * I)‖ ≤
      (Fintype.card α : ℝ) / Fintype.card β) :
    ∑ x, ‖∑ i, exp (↑(t i x - b i) * I)‖ ^ 2 ≤
      Fintype.card β * (2 * (Fintype.card α : ℝ)) := by
  classical
  let n : ℝ := Fintype.card α
  let m : ℝ := Fintype.card β
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let u (i : β) (x : α) := exp (↑(t i x - b i) * I)
  have huv (i j : β) (x : α) :
      u i x * conj (u j x) = exp (↑(t i x - t j x) * I) * exp (↑(b j - b i) * I) := by
    unfold u
    rw [← exp_conj, map_mul, conj_ofReal, conj_I, ← exp_add, ← exp_add]
    push_cast
    ring_nf
  have hl (i j : β) :
      (∑ x, u i x * conj (u j x)).re ≤ (if i = j then n else 0) + n / m := by
    simp_rw [huv, ← sum_mul]
    refine (re_le_norm _).trans ?_
    rw [norm_mul, norm_exp_ofReal_mul_I,mul_one]
    by_cases hij : i = j
    · subst j
      simp only [sub_self, ofReal_zero, zero_mul, exp_zero, sum_const, card_univ, nsmul_eq_mul,
        mul_one, norm_natCast, ite_true]
      exact le_add_of_nonneg_right (div_nonneg hn.le hm.le)
    · simp only [hij,ite_false,zero_add]
      exact h i j hij
  have hsq (x : α) :
      ‖∑ i, u i x‖ ^ 2 = (∑ i, ∑ j, u i x * conj (u j x)).re := by
    rw [← normSq_eq_norm_sq, ← ofReal_re (normSq _), ← mul_conj, map_sum, sum_mul]
    simp_rw [mul_sum]
  change ∑ x, ‖∑ i, u i x‖ ^ 2 ≤ _
  simp_rw [hsq, re_sum]
  rw [sum_comm]
  apply le_trans _ (show (∑ _ : β, 2 * n) ≤ Fintype.card β * (2 * (Fintype.card α : ℝ)) by
    rw [sum_const,card_univ,nsmul_eq_mul])
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  simp_rw [← re_sum]
  rw [re_sum]
  refine (sum_le_sum (fun j _ => hl i j)).trans ?_
  rw [sum_add_distrib, sum_ite_eq, sum_const, card_univ, nsmul_eq_mul]
  simp only [mem_univ,ite_true]
  change n + m * (n / m) ≤ 2 * n
  rw [mul_div_cancel₀ _ hm.ne',two_mul]

/-- If `N` phase functions have pairwise correlations at most `1/N`
under the uniform law, any cover by cells on which each phase stays
within one radian of a suitable center has at least `N/8` cells. -/
theorem card_le_eight_mul_of_phase_cover [DecidableEq κ]
    (t : β → α → ℝ) (C : Finset κ) (label : α → κ) (b : κ → β → ℝ)
    (h : ∀ i j, i ≠ j → ‖∑ x, exp (↑(t i x - t j x) * I)‖ ≤
      (Fintype.card α : ℝ) / Fintype.card β)
    (hl : ∀ x, label x ∈ C) (hc : ∀ x i, |t i x - b (label x) i| ≤ 1) :
    (Fintype.card β : ℝ) ≤ 8 * C.card := by
  let n : ℝ := Fintype.card α
  let m : ℝ := Fintype.card β
  have hm : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  have hn : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hf (k : κ) : (∑ _x ∈ univ.filter (fun x => label x = k), (m/2)^2) ≤ m * (2 * n) := by
    refine le_trans ?_ (sum_phase_correlation (b k) h)
    refine le_trans (sum_le_sum ?_) (sum_le_univ_sum_of_nonneg (fun _ => sq_nonneg _))
    intro x hx
    apply pow_le_pow_left₀ (by positivity)
    refine le_trans ?_ (re_le_norm _)
    rw [re_sum, ← (mem_filter.mp hx).2]
    calc
      _ = ∑ _i : β, (1/2 : ℝ) := by rw [sum_const,card_univ,nsmul_eq_mul]; unfold m; ring
      _ ≤ _ := by
        refine sum_le_sum fun i _ => ?_
        rw [exp_ofReal_mul_I_re]
        refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
        have hp := pow_le_pow_left₀ (abs_nonneg _) (hc x i) 2
        rw [sq_abs] at hp
        linarith only [hp]
  have hh := sum_le_sum (s := C) (fun k _ => hf k)
  rw [sum_fiberwise_of_maps_to (fun x _ => hl x),sum_const,card_univ,nsmul_eq_mul,
    sum_const,nsmul_eq_mul] at hh
  change n * (m/2)^2 ≤ (C.card : ℝ) * (m * (2 * n)) at hh
  apply le_of_mul_le_mul_left _ (mul_pos hn hm)
  change n * m * m ≤ _
  linarith only [hh]

end Finset

