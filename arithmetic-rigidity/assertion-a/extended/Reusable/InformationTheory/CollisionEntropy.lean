module

public import Reusable.InformationTheory.FiniteEntropy

/-!
# Entropy of the image of a finite law from collision and counting bounds

A bound on the sum of squares of the atom masses and a bound on the cardinality
of a preimage control its probability by Cauchy–Schwarz. A power estimate on the
cardinality of every preimage then gives a relative entropy estimate for the image law.
-/

public section

open Finset Real

variable {ι κ : Type*} {s E : Finset ι} {p : ι → ℝ} {M B C D x r ε N : ℝ}

/-- Bound the weight of a subset by its size and the sum of squares on the ambient set. -/
theorem Finset.sum_le_sqrt_mul_of_card_le_of_sum_sq_le (hE : E ⊆ s)
    (hcard : (E.card : ℝ) ≤ M) (hsq : ∑ i ∈ s, p i ^ 2 ≤ C) :
    ∑ i ∈ E, p i ≤ √(M * C) := by
  apply le_sqrt_of_sq_le
  calc
    _ ≤ (E.card : ℝ) * ∑ i ∈ E, p i ^ 2 := by
      simpa using sum_mul_sq_le_sq_mul_sq E (fun _ ↦ (1 : ℝ)) p
    _ ≤ _ := mul_le_mul hcard
      ((sum_le_sum_of_subset_of_nonneg hE (fun i _ _ ↦ sq_nonneg (p i))).trans hsq)
      (sum_nonneg fun i _ ↦ sq_nonneg (p i)) ((Nat.cast_nonneg _).trans hcard)

namespace InformationTheory

/-- A power bound on the size of an event gives a power bound with half the exponent
on its probability. The size scale `B` cancels against the collision bound. -/
theorem sum_le_of_card_le_rpow_of_sum_sq_le (hE : E ⊆ s) (hB : 0 < B)
    (hCD : 0 ≤ C * D) (hx : 0 ≤ x) (hε : 0 ≤ ε)
    (hcard : (E.card : ℝ) ≤ D * B * (x ^ (2 * r) + ε)) (hsq : ∑ i ∈ s, p i ^ 2 ≤ C / B) :
    ∑ i ∈ E, p i ≤ √(C * D) * (x ^ r + √ε) := by
  refine (sum_le_sqrt_mul_of_card_le_of_sum_sq_le hE hcard hsq).trans ?_
  rw [show D * B * (x ^ (2 * r) + ε) * (C / B) = C * D * (x ^ (2 * r) + ε) by
        field_simp, sqrt_mul hCD]
  refine mul_le_mul_of_nonneg_left (sqrt_le_iff.mpr ⟨by positivity, ?_⟩) (sqrt_nonneg _)
  rw [mul_comm (2 : ℝ) r, rpow_mul hx, rpow_two, add_sq, sq_sqrt hε]
  exact add_le_add_left (le_add_of_nonneg_right (by positivity)) _

variable [DecidableEq κ] {t : Finset κ} {f : ι → κ}

/-- The relative entropy of the image law with respect to a uniform reference,
in terms of a collision bound on the original law and a power bound on preimage sizes.
The finite set `t` need only contain the image of `s`. -/
theorem sum_fiberwise_mul_log_le_of_card_preimage_le
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1) (hf : ∀ i ∈ s, f i ∈ t)
    (hB : 0 < B) (hN : 1 ≤ N) (hCD : 1 ≤ C * D) (hr : 0 < r) (hε : 0 ≤ ε)
    (hsq : ∑ i ∈ s, p i ^ 2 ≤ C / B)
    (hcard : ∀ E ⊆ t, ((s.filter fun i ↦ f i ∈ E).card : ℝ) ≤
      D * B * (((E.card : ℝ) / N) ^ (2 * r) + ε)) :
    (∑ y ∈ t, (∑ i ∈ s with f i = y, p i) * log (N * ∑ i ∈ s with f i = y, p i)) ≤
      (log (C * D) / 2 + 1) / r + √(C * D) * √ε * log N := by
  have hCD₀ := zero_le_one.trans hCD
  have hN₀ := zero_le_one.trans hN
  rw [← log_sqrt hCD₀]
  refine sum_mul_log_mul_le_of_card_bound
    (fun y _ ↦ sum_nonneg fun i hi ↦ hp i (mem_filter.mp hi).1)
    ((sum_fiberwise_of_maps_to hf p).trans hp₁) hN (one_le_sqrt.mpr hCD) hr
    (by positivity) ?_
  intro E hE
  rw [sum_fiberwise_eq_sum_filter, ← mul_add]
  exact sum_le_of_card_le_rpow_of_sum_sq_le (filter_subset _ _) hB hCD₀
    (div_nonneg (Nat.cast_nonneg _) hN₀) hε (hcard E hE) hsq

end InformationTheory
