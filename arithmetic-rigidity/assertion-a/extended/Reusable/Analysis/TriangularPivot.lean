module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Positivity

/-!
# Truncating a functional at a weighted pivot

Choosing the largest coefficient after geometric reweighting controls both
the cost of normalizing that coefficient and the size of every coefficient
discarded to its right. This gives a row with unit diagonal entry in the
original coordinate order.
-/

public section

namespace ContinuousLinearMap

open Finset

variable {m : ℕ}
local notation "E" => (Fin m → ℂ)

private theorem norm_row_le (a : Fin m → ℂ) {C : ℝ} (ha : ∀ i, ‖a i‖ ≤ C) (x : E) :
    ‖∑ i, a i * x i‖ ≤ (m : ℝ) * C * ‖x‖ := by
  have h (i : Fin m) (_ : i ∈ univ) : ‖a i * x i‖ ≤ C * ‖x‖ := by
    rw [norm_mul]
    exact mul_le_mul (ha i) (norm_le_pi_norm x i) (norm_nonneg _) ((norm_nonneg _).trans (ha i))
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ h).trans_eq ?_)
  rw [card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- A unit functional on a finite complex product with the sup norm admits
a normalized triangular truncation. Increasing `B` improves the error term
at the cost of a larger multiplier on the original functional. -/
theorem exists_triangular_pivot (g : E →L[ℂ] ℂ) (hg : ‖g‖ = 1) {B : ℝ} (hB : 1 ≤ B) :
    ∃ (j : Fin m) (f : E →L[ℂ] ℂ),
      (∀ x : E, (∀ i, i ≤ j → x i = 0) → f x = 0) ∧
      (∀ x : E, (∀ i, i < j → x i = 0) → f x = x j) ∧
      ∀ x : E, ‖f x‖ ≤ m * B ^ m * ‖g x‖ + (m : ℝ) / B * ‖x‖ := by
  have hB₀ := zero_lt_one.trans_le hB
  have : Nonempty (Fin m) := by
    by_contra! h
    have hz : g = 0 := by
      apply ContinuousLinearMap.ext
      intro x
      rw [Subsingleton.elim x (0 : E), map_zero, zero_apply]
    rw [hz, norm_zero] at hg
    exact zero_ne_one hg
  let a (i : Fin m) := g (Pi.single i 1)
  have hrep (x : E) : g x = ∑ i, a i * x i := by
    have he : x = ∑ i, x i • (Pi.single i 1 : E) := by
      funext k
      simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply]
    conv_lhs => rw [he]
    rw [map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  obtain ⟨j, _, hj⟩ := univ.exists_max_image (fun i : Fin m => B ^ i.val * ‖a i‖)
    univ_nonempty
  have hmax (i : Fin m) : ‖a i‖ ≤ B ^ m * ‖a j‖ :=
    (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hB)).trans
      ((hj i (mem_univ _)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hB j.isLt.le) (norm_nonneg _)))
  have hsize : 1 ≤ (m : ℝ) * B ^ m * ‖a j‖ := by
    rw [← hg, mul_assoc]
    refine g.opNorm_le_bound (by positivity) fun x => ?_
    rw [hrep]
    exact norm_row_le a hmax x
  have hne : a j ≠ 0 := by
    intro hz
    rw [hz, norm_zero, mul_zero] at hsize
    exact one_pos.not_ge hsize
  have hpos := norm_pos_iff.mpr hne
  have htail (i : Fin m) (hi : j < i) : ‖a i / a j‖ ≤ 1 / B := by
    rw [norm_div, div_le_div_iff₀ hpos hB₀, one_mul, mul_comm]
    apply le_of_mul_le_mul_left _ (pow_pos hB₀ j.val)
    rw [← mul_assoc, ← pow_succ]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hB (Fin.lt_def.mp hi))
      (norm_nonneg _)).trans (hj i (mem_univ _))
  let b (i : Fin m) := if i ≤ j then a i / a j else 0
  let f : E →L[ℂ] ℂ := ∑ i, b i • (ContinuousLinearMap.proj i : E →L[ℂ] ℂ)
  have hf (x : E) : f x = ∑ i, b i * x i := by
    simp only [f, _root_.sum_apply, _root_.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine ⟨j, f, ?_, ?_, ?_⟩
  · intro x hx
    rw [hf]
    refine sum_eq_zero fun i _ => ?_
    by_cases hi : i ≤ j
    · rw [hx i hi, mul_zero]
    · simp [b, hi]
  · intro x hx
    rw [hf, sum_eq_single_of_mem j (mem_univ j)]
    · simp [b, div_self hne]
    · intro i _ hij
      by_cases hi : i ≤ j
      · rw [hx i (lt_of_le_of_ne hi hij), mul_zero]
      · simp [b, hi]
  · intro x
    have hnorm : ‖g x / a j‖ ≤ (m : ℝ) * B ^ m * ‖g x‖ := by
      rw [norm_div, div_le_iff₀ hpos, mul_right_comm]
      exact le_mul_of_one_le_left (norm_nonneg _) hsize
    have herr : ‖f x - g x / a j‖ ≤ (m : ℝ) / B * ‖x‖ := by
      have he : f x - g x / a j = ∑ i, (b i - a i / a j) * x i := by
        rw [hf, hrep, Finset.sum_div]
        simp only [sub_mul, Finset.sum_sub_distrib, div_mul_eq_mul_div]
      rw [he, show (m : ℝ) / B = m * (1 / B) by rw [← mul_div_assoc, mul_one]]
      refine norm_row_le _ (fun i => ?_) x
      by_cases hi : i ≤ j
      · simp only [b, ite_eq_left hi, sub_self, norm_zero]
        positivity
      · simp only [b, ite_eq_right hi, zero_sub, norm_neg]
        exact htail i (lt_of_not_ge hi)
    exact (norm_le_norm_sub_add _ (g x / a j)).trans ((add_le_add herr hnorm).trans_eq
      (add_comm _ _))

end ContinuousLinearMap
