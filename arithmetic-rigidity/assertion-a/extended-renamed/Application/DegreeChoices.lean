module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The two scale choices in §8

A single eventual bound suffices for both choices of the normalization
and terminal scales. The constant in the errors precedes the threshold.
-/

public section

open Filter Real

namespace PriceEntropy

private theorem degree_error_le {loss : ℕ} (hloss : 13 ≤ loss) {W T A M : ℝ} (hM : 1 ≤ M)
    (hW : 4 * M ≤ W) (hT : 0 ≤ T) (h₁ : 4 * M * W ^ 112 ≤ T)
    (h₂ : 4 * M * W ^ 16 * A ≤ T) :
    M * (T / W ^ loss + W ^ 100 + W ^ 4 * A + 1) ≤ T / W ^ 12 := by
  have hw : 1 ≤ W := by linarith only [hM, hW]
  have hw₀ := zero_lt_one.trans_le hw
  have h₀ : 4 * M * (T / W ^ loss) ≤ T / W ^ 12 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hw₀ _) (pow_pos hw₀ _), mul_comm _ T, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hT
    calc
      _ ≤ W * W ^ 12 := mul_le_mul_of_nonneg_right hW (pow_pos hw₀ _).le
      _ = W ^ 13 := (pow_succ' W 12).symm
      _ ≤ _ := pow_le_pow_right₀ hw hloss
  have h₃ : 4 * M * W ^ 100 ≤ T / W ^ 12 := by
    rw [le_div_iff₀ (pow_pos hw₀ _), mul_assoc, ← pow_add]
    exact h₁
  have h₄ : 4 * M * (W ^ 4 * A) ≤ T / W ^ 12 := by
    rw [le_div_iff₀ (pow_pos hw₀ _), ← mul_assoc, mul_right_comm _ A, mul_assoc (4 * M),
      ← pow_add]
    exact h₂
  have h₅ : 4 * M ≤ T / W ^ 12 :=
    (le_mul_of_one_le_right (by linarith only [hM] : 0 ≤ 4 * M) (one_le_pow₀ hw)).trans h₃
  linarith only [h₀, h₃, h₄, h₅]

/-- At either choice of scales in §8 the total entropy error is eventually
bounded by the terminal scale divided by the twelfth power of `log L`.
The choice between the two branches may vary arbitrarily with `L`.
Any terminal error `T / (log L)^loss` with `loss ≥ 13` suffices. -/
theorem eventually_degree_choices_of_exponent {loss : ℕ} (hloss : 13 ≤ loss) (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ A T : ℝ,
      ((A = L ^ (3/10000 : ℝ) ∧ T = L ^ (1/1000 : ℝ)) ∨
       (A = log L ^ 3000 ∧ T = L ^ (1/20000 : ℝ))) →
      M * (T / (log L ^ loss) + log L ^ 100 + log L ^ 4 * A + 1) ≤ T / (log L ^ 12) := by
  have hM₀ : 0 < 4 * M := by linarith
  have ho := isLittleO_log_rpow_rpow_atTop ((3016 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/20000)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (4 * M)),
    ho.bound (inv_pos.mpr hM₀)] with L hL hw h
  have hW : 1 ≤ log L := by linarith only [hM, hw]
  have hL₀ := zero_lt_one.trans_le hL
  have hs : 4 * M * log L ^ 3016 ≤ L ^ (1/20000 : ℝ) := by
    rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hW) _),
      Real.norm_of_nonneg (rpow_nonneg hL₀.le _)] at h
    exact (le_inv_mul_iff₀ hM₀).mp h
  have hp (n : ℕ) (hn : n ≤ 3016) : 4 * M * log L ^ n ≤ L ^ (1/20000 : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hn) hM₀.le).trans hs
  intro A T hc
  rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · refine degree_error_le hloss hM hw (rpow_nonneg hL₀.le _)
      ((hp 112 (by decide)).trans (rpow_le_rpow_of_exponent_le hL (by norm_num))) ?_
    apply (mul_le_mul_of_nonneg_right (hp 16 (by decide)) (rpow_nonneg hL₀.le _)).trans
    rw [← rpow_add hL₀]
    exact rpow_le_rpow_of_exponent_le hL (by norm_num)
  · refine degree_error_le hloss hM hw (rpow_nonneg hL₀.le _) (hp 112 (by decide)) ?_
    rw [mul_assoc, ← pow_add]
    exact hs

/-- At either choice of scales in §8 the total entropy error is eventually
bounded by the terminal scale divided by the twelfth power of `log L`.
The choice between the two branches may vary arbitrarily with `L`. -/
theorem eventually_degree_choices (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, ∀ A T : ℝ,
      ((A = L ^ (3/10000 : ℝ) ∧ T = L ^ (1/1000 : ℝ)) ∨
       (A = log L ^ 3000 ∧ T = L ^ (1/20000 : ℝ))) →
      M * (T / (log L ^ 1200) + log L ^ 100 + log L ^ 4 * A + 1) ≤ T / (log L ^ 12) :=
  eventually_degree_choices_of_exponent (by decide : 13 ≤ 1200) M hM

end PriceEntropy
