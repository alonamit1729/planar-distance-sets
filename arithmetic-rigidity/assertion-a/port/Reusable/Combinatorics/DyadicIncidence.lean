module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A weighted count from dyadic tail estimates

A bound on the total nonnegative weight above each dyadic threshold gives a
first moment estimate, including both endpoints of the range. The incidence
version sums four power terms using a telescoping potential.
-/

public section

namespace Finset

variable {G : Type*} [Fintype G] {k f : G → ℝ} {m : ℕ} {K a b c d : ℝ}

private theorem exists_dyadic_index {x : ℝ} (hK : 0 < K) (hx : K ≤ x)
    (hm : x ≤ 2 ^ m * K) :
    ∃ i ∈ range (m + 1), 2 ^ i * K ≤ x ∧ x ≤ 2 * (2 ^ i * K) := by
  induction m with
  | zero =>
    refine ⟨0, by simp, by simpa using hx, ?_⟩
    rw [pow_zero, one_mul] at hm ⊢
    linarith
  | succ m ih =>
    rcases le_total x (2 ^ m * K) with h | h
    · obtain ⟨i, hi, hi'⟩ := ih h
      exact ⟨i, mem_range.mpr ((mem_range.mp hi).trans (Nat.lt_succ_self _)), hi'⟩
    · exact ⟨m, by simp, h, by rw [pow_succ', mul_assoc] at hm; exact hm⟩

/-- The first moment of a finite weighted family supported in a dyadic range
is bounded by twice the sum of thresholds times the corresponding tail weights. -/
theorem sum_mul_le_dyadic (hK : 0 < K) (hk : ∀ g, K ≤ k g)
    (hkm : ∀ g, k g ≤ 2 ^ m * K) (hf : ∀ g, 0 ≤ f g) :
    ∑ g, k g * f g ≤ 2 * ∑ i ∈ range (m + 1),
      (2 ^ i * K) * ∑ g ∈ univ.filter (fun g => 2 ^ i * K ≤ k g), f g := by
  simp only [sum_filter, mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro g _
  obtain ⟨i, hi, hi₁, hi₂⟩ := exists_dyadic_index hK (hk g) (hkm g)
  refine le_trans ?_ (single_le_sum (fun j _ => ?_) hi)
  · rw [ite_eq_left hi₁, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hi₂ (hf g)
  · split
    · have := hf g
      positivity
    · simp

private theorem cube_bound : 10 / 9 ≤ (2 : ℝ) ^ (1 / 3 : ℝ) := by
  apply (pow_le_pow_iff_left₀ (by norm_num) (by positivity) (by decide : (3 : ℕ) ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem dyadic_decay {t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    b / t ^ (1 / 3 : ℝ) ≤ 10 * b / t ^ (1 / 3 : ℝ) - 10 * b / (2 * t) ^ (1 / 3 : ℝ) := by
  have he : 10 * b / (2 * t) ^ (1 / 3 : ℝ) ≤ 9 * b / t ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht.le, mul_comm ((2 : ℝ) ^ (1 / 3 : ℝ)),
      div_mul_eq_div_div, div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left cube_bound (show 0 ≤ 9 * b / t ^ (1 / 3 : ℝ) by positivity)
    convert h using 1
    ring
  linear_combination he

private theorem incidence_step {t : ℝ} (ht : 0 < t) (hb : 0 ≤ b) :
    t * (a / t + b / t ^ (4 / 3 : ℝ) + c / t ^ 2 + d) ≤
      a + ((10 * b / t ^ (1 / 3 : ℝ) + 2 * c / t - d * t) -
        (10 * b / (2 * t) ^ (1 / 3 : ℝ) + 2 * c / (2 * t) - d * (2 * t))) := by
  rw [mul_add, mul_add, mul_add, mul_div_cancel₀ _ ht.ne',
    show (4 / 3 : ℝ) = 1 + 1 / 3 by norm_num, Real.rpow_add ht, Real.rpow_one,
    ← mul_div_assoc, mul_div_mul_left _ _ ht.ne', sq, ← mul_div_assoc,
    mul_div_mul_left _ _ ht.ne', mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]
  linear_combination dyadic_decay ht hb

/-- Sum a four-term incidence bound on the dyadic tails of a weighted family.
The upper threshold is included. The four terms correspond to exponents
`−1`, `−4/3`, `−2` and `0` in the unweighted threshold. -/
theorem sum_mul_le_of_dyadic_incidence (hK : 0 < K) (hk : ∀ g, K ≤ k g)
    (hkm : ∀ g, k g ≤ 2 ^ m * K) (hf : ∀ g, 0 ≤ f g)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ht : ∀ i : ℕ, i ≤ m →
      ∑ g ∈ univ.filter (fun g => 2 ^ i * K ≤ k g), f g ≤
        a / (2 ^ i * K) + b / (2 ^ i * K) ^ (4 / 3 : ℝ) + c / (2 ^ i * K) ^ 2 + d) :
    ∑ g, k g * f g ≤ 2 * (((m : ℝ) + 1) * a + 10 * b / K ^ (1 / 3 : ℝ) +
      2 * c / K + 2 * d * (2 ^ m * K)) := by
  let T (i : ℕ) := (2 : ℝ) ^ i * K
  let V (i : ℕ) := 10 * b / T i ^ (1 / 3 : ℝ) + 2 * c / T i - d * T i
  refine (sum_mul_le_dyadic hK hk hkm hf).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  calc
    _ ≤ ∑ i ∈ range (m + 1), (a + (V i - V (i + 1))) := by
      refine sum_le_sum fun i hi => ?_
      have hti : 0 < T i := by unfold T; positivity
      refine (mul_le_mul_of_nonneg_left (ht i (Nat.le_of_lt_succ (mem_range.mp hi))) hti.le).trans ?_
      unfold V
      rw [show T (i + 1) = 2 * T i by unfold T; rw [pow_succ', mul_assoc]]
      exact incidence_step hti hb
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
        sum_range_sub']
      unfold V
      rw [show T 0 = K by simp [T]]
      have he : d * T (m + 1) = 2 * d * (2 ^ m * K) := by unfold T; rw [pow_succ]; ring
      have hz : 0 ≤ 10 * b / T (m + 1) ^ (1 / 3 : ℝ) + 2 * c / T (m + 1) := by
        unfold T; positivity
      linarith only [he, hz, mul_nonneg hd hK.le]

end Finset
