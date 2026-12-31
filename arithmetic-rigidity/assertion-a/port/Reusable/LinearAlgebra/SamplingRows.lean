module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Ring

/-!
# Testing a finite family of rows on a small subfamily

Eliminating a column with a pivot of maximal norm gives multipliers of
norm at most one. A bound on selected rows therefore costs at most twice
as much on the selected residuals. The rows are chosen independently of
the vector to which they will be applied.
-/

public section

namespace Finset

/-- In a matrix with `m` columns, at most `m` rows suffice to test a bound
on all row evaluations, up to a factor of `2 ^ m - 1`. The matrix need
not have full rank, and the row and column indices may be arbitrary. -/
theorem exists_norming_rows {𝕜 ι κ : Type*} [NormedField 𝕜]
    (I : Finset ι) (S : Finset κ) (a : κ → ι → 𝕜) :
    ∃ T ⊆ S, T.card ≤ I.card ∧ ∀ (x : ι → 𝕜) (B : ℝ), 0 ≤ B →
      (∀ j ∈ T, ‖∑ i ∈ I, a j i * x i‖ ≤ B) →
      ∀ j ∈ S, ‖∑ i ∈ I, a j i * x i‖ ≤ (2^I.card - 1) * B := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨∅, subset_rfl, by simp, by simp⟩
  induction I using Finset.induction_on generalizing a with
  | empty => exact ⟨∅, empty_subset _, le_rfl, by simp⟩
  | @insert k I hk ih =>
    obtain ⟨p, hp, hmax⟩ := S.exists_max_image (fun j => ‖a j k‖) hS
    let r (j) := a j k / a p k
    let b (j i) := a j i - r j * a p i
    have hr (j) (hj : j ∈ S) : ‖r j‖ ≤ 1 := by
      unfold r
      rw [norm_div]
      exact div_le_one_of_le₀ (hmax j hj) (norm_nonneg _)
    have hcol (j) (hj : j ∈ S) : a j k = r j * a p k := by
      by_cases h : a p k = 0
      · have hzero := hmax j hj
        rw [h, norm_zero, norm_le_zero_iff] at hzero
        rw [h, mul_zero, hzero]
      · exact (div_mul_cancel₀ _ h).symm
    obtain ⟨T, hT, hcard, htest⟩ := ih b
    refine ⟨insert p T, insert_subset hp hT, ?_, ?_⟩
    · rw [card_insert_of_notMem hk]
      exact (card_insert_le _ _).trans (Nat.succ_le_succ hcard)
    intro x B hB h
    let A (j) := ∑ i ∈ insert k I, a j i * x i
    let R (j) := ∑ i ∈ I, b j i * x i
    have he (j) (hj : j ∈ S) : A j = R j + r j * A p := by
      simp only [A, R, b, sum_insert hk, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
      rw [hcol j hj, mul_assoc, mul_add]
      ring
    have hpivot (j) (hj : j ∈ S) : ‖r j * A p‖ ≤ B := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hr j hj)).trans (h p (mem_insert_self _ _))
    have hR (j) (hj : j ∈ T) : ‖R j‖ ≤ B + B := by
      rw [← sub_eq_of_eq_add (he j (hT hj))]
      exact (norm_sub_le _ _).trans (add_le_add (h j (mem_insert_of_mem hj)) (hpivot j (hT hj)))
    intro j hj
    change ‖A j‖ ≤ _
    rw [he j hj, card_insert_of_notMem hk, pow_succ]
    exact ((norm_add_le _ _).trans
      (add_le_add (htest x (B+B) (add_nonneg hB hB) hR j hj) (hpivot j hj))).trans_eq (by ring)

end Finset
