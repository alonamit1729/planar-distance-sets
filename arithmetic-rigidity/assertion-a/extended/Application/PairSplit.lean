module

public import Reusable.InformationTheory.ScalingData
import Mathlib.Tactic.Ring

/-!
# Symmetric pairing and the remaining row masses

This is the pointwise entropy calculation in Price (3.8). The pair
reference density on the original space is the Jacobian times the
product of the two graph densities.
Only positive entries of the partial coupling require logarithm rules.
-/

public section

open Real Finset InformationTheory

namespace PriceEntropy

variable {ι : Type*} [Fintype ι] {p g : ι → ℝ} {k γ : ι → ι → ℝ} {f D : ℝ}

/-- The paired logarithms split symmetrically, even for zero posterior
weights and singular Jacobians. A graph density is required to be nonzero
only where its posterior weight is nonzero. -/
theorem pair_split_of_support (hg : ∀ i, p i ≠ 0 → g i ≠ 0)
    (hf : f ≠ 0) (hγ : PartialPair p k γ) :
    (∑ i, f * p i * (2 * (log (g i) - log (f * p i)) + log f)) + f * pairValue D p k γ =
      -(∑ i, ∑ j, (f * γ i j) * log ((f * γ i j) / (k i j * (g i * g j)))) -
        (2 * D + 1) * (f * (1 - ∑ i, ∑ j, γ i j)) +
      ∑ i, (f * (p i - ∑ j, γ i j)) * (2 * (log (g i) - log (f * p i)) + log f) := by
  let L i := 2 * (log (g i) - log (f * p i)) + log f
  have hsum : (∑ i, ∑ j, (γ i j * log (k i j * p i * p j / γ i j) +
      γ i j * log ((f * γ i j) / (k i j * (g i * g j))))) =
      ∑ i, ∑ j, (-(γ i j * L i) * (2 : ℝ)⁻¹ + -(γ i j * L j) * (2 : ℝ)⁻¹) := by
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rcases (hγ.nonneg i j).eq_or_lt with h | h
    · simp [← h]
    obtain ⟨hki,hj⟩ := mul_ne_zero_iff.mp (hγ.support i j h).ne'
    obtain ⟨hk,hi⟩ := mul_ne_zero_iff.mp hki
    dsimp only [L]
    rw [log_div (hγ.support i j h).ne' h.ne',
      log_div (mul_ne_zero hf h.ne') (mul_ne_zero hk (mul_ne_zero (hg i hi) (hg j hj))),
      log_mul hki hj, log_mul hk hi, log_mul hf h.ne',
      log_mul hk (mul_ne_zero (hg i hi) (hg j hj)), log_mul (hg i hi) (hg j hj),
      log_mul hf hi, log_mul hf hj]
    ring
  have hs : (∑ i, ∑ j, γ i j * L j) = ∑ i, ∑ j, γ i j * L i := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hγ.symm j i]
  simp only [sum_add_distrib, ← sum_mul, sum_neg_distrib] at hsum
  simp only [sum_mul] at hsum
  rw [hs] at hsum
  change (∑ i, f * p i * L i) + f * pairValue D p k γ =
    _ - _ + ∑ i, (f * (p i - ∑ j, γ i j)) * L i
  unfold pairValue
  simp only [mul_assoc f, ← mul_sum, sub_mul, sum_sub_distrib, sum_mul]
  rw [show (∑ i, ∑ j, γ i j * log (k i j * p i * p j / γ i j)) = _ from
    eq_sub_of_add_eq hsum]
  ring

end PriceEntropy
