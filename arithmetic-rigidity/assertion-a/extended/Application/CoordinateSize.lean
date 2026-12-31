module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Simultaneous scale bounds for the endpoint coordinates of §8

The threshold for L is uniform in the number of coordinates, the
intermediate scale J, and the choice between the two regimes.
-/

public section

open Filter Real

namespace PriceEntropy

private theorem exp_size {A T J : ℝ} (hJ : 1 ≤ J) (hA : 10 * J ≤ A) (hT : 2 * J ≤ T) :
    exp (-A/2) + exp (-10*T) ≤ exp (-3*J) ∧
    exp (-10*T) * exp (2*T) ≤ exp (-2*J) := by
  constructor
  · refine (add_le_add (exp_le_exp.mpr (show -A/2 ≤ -3*J-2 by linarith))
      (exp_le_exp.mpr (show -10*T ≤ -3*J-2 by linarith))).trans ?_
    have h : log 2 + (-3*J - 2) ≤ -3*J := by
      linarith only [log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
    simpa only [exp_add,exp_log (by norm_num : (0 : ℝ) < 2),two_mul] using exp_le_exp.mpr h
  · rw [← exp_add]
    exact exp_le_exp.mpr (by linarith)

/-- Both choices of (A,T) in §8 give the endpoint size and exponential
error bounds simultaneously, even when the choice varies with L. -/
theorem eventually_coordinate_size :
    ∀ᶠ L : ℝ in atTop, ∀ (r : ℕ) (J A T : ℝ),
      (r : ℝ) ≤ 10 * log L ^ 2 → log L ^ 12 ≤ J → J ≤ 2 * log L ^ 12 →
      ((A = L ^ (3/10000 : ℝ) ∧ T = L ^ (1/1000 : ℝ)) ∨
       (A = log L ^ 3000 ∧ T = L ^ (1/20000 : ℝ))) →
      1 ≤ J ∧ 10 * (r : ℝ) * A ≤ T ∧ 2 * T ≤ L ^ (2/25 : ℝ) ∧
      exp (-A/2) + exp (-10*T) ≤ exp (-3*J) ∧
      exp (-10*T) * exp (2*T) ≤ exp (-2*J) ∧ 2*J ≤ T := by
  have ho := isLittleO_log_rpow_rpow_atTop ((3002 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/20000)
  have h₀ : (0 : ℝ) < 100 := by norm_num
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    ho.bound (inv_pos.mpr h₀)] with L hL hw h
  have hW : 1 ≤ log L := by linarith only [hw]
  have hL₀ := zero_lt_one.trans_le hL
  have hs : 100 * log L ^ 3002 ≤ L ^ (1/20000 : ℝ) := by
    rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hW) _),
      Real.norm_of_nonneg (rpow_nonneg hL₀.le _)] at h
    exact (le_inv_mul_iff₀ h₀).mp h
  have hp (n : ℕ) (hn : n ≤ 3002) : 100 * log L ^ n ≤ L ^ (1/20000 : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hn) h₀.le).trans hs
  intro r J A T hr hJ hJ' hc
  have hr' : 10 * (r : ℝ) ≤ 100 * log L ^ 2 := by linarith only [hr]
  have h₁ : 1 ≤ J := (one_le_pow₀ hW).trans hJ
  have h₂ : 10 * (r : ℝ) * A ≤ T := by
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply (mul_le_mul_of_nonneg_right (hr'.trans (hp 2 (by decide))) (rpow_nonneg hL₀.le _)).trans
      rw [← rpow_add hL₀]
      exact rpow_le_rpow_of_exponent_le hL (by norm_num)
    · apply (mul_le_mul_of_nonneg_right hr' (pow_nonneg (zero_le_one.trans hW) _)).trans
      rw [mul_assoc, ← pow_add]
      exact hs
  have hA : 10 * J ≤ A := by
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply le_trans _ ((hp 12 (by decide)).trans
        (rpow_le_rpow_of_exponent_le hL (by norm_num : (1/20000 : ℝ) ≤ 3/10000)))
      linarith only [hJ', h₁]
    · have hb : 100 * log L ^ 12 ≤ log L ^ 3000 := by
        apply (mul_le_mul_of_nonneg_right hw (pow_nonneg (zero_le_one.trans hW) _)).trans
        rw [← pow_succ']
        exact pow_le_pow_right₀ hW (by decide)
      linarith only [hJ', h₁, hb]
  have ht : L ^ (1/20000 : ℝ) ≤ T ∧ T ≤ L ^ (1/1000 : ℝ) := by
    have hn := rpow_le_rpow_of_exponent_le hL (by norm_num : (1/20000 : ℝ) ≤ 1/1000)
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨hn,le_rfl⟩
    · exact ⟨le_rfl,hn⟩
  have hT : 2 * J ≤ T := by linarith only [ht.1,hp 12 (by decide),hJ',h₁]
  obtain ⟨h₄,h₅⟩ := exp_size h₁ hA hT
  refine ⟨h₁,h₂,?_,h₄,h₅,hT⟩
  have htwo : 2 ≤ L ^ (1/20000 : ℝ) := by
    have hh := hp 0 (by decide)
    rw [pow_zero,mul_one] at hh
    linarith only [hh]
  apply (mul_le_mul htwo ht.2 (by linarith only [hT,h₁]) (rpow_nonneg hL₀.le _)).trans
  rw [← rpow_add hL₀]
  exact rpow_le_rpow_of_exponent_le hL (by norm_num)

end PriceEntropy

