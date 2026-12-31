module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Simultaneous budgets for the shortened terminal argument -/

public section
open Filter Real
namespace PriceEntropy

set_option maxHeartbeats 900000

/-- Both §8 degree regimes admit a common mesh scale, box length and error tolerance. -/
theorem eventually_terminal_budget (M : ℝ) :
    ∀ᶠ L : ℝ in atTop, let Q := log L
    65537 ≤ L ∧ 100 ≤ Q ∧ M / L^(1/400 : ℝ) ≤ 1/2 ∧ 2 * (Q^308 + 3) ≤ L^(1/10000 : ℝ) ∧
    ∀ r A T : ℝ, r ≤ 10 * Q^2 →
      ((A = L ^ (3/10000 : ℝ) ∧ T = L ^ (1/1000 : ℝ)) ∨
        (A = Q ^ 3000 ∧ T = L ^ (1/20000 : ℝ))) →
      L ^ (1/20000 : ℝ) ≤ T ∧ T ≤ L ^ (1/1000 : ℝ) ∧ 40*Q^2 + Q^5100 ≤ T ∧ 8 ≤ T ∧
      Q^308 + 4 ≤ A/2 ∧ Q^308 + 4 ≤ 10*T ∧ 10*r*A ≤ T/2 := by
  have ho := isLittleO_log_rpow_rpow_atTop ((5100 : ℕ) : ℝ) (by norm_num : (0 : ℝ) < 1/20000)
  have h₀ : (0 : ℝ) < 200 := by norm_num
  filter_upwards [eventually_ge_atTop (65537 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ)),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/400)).eventually (eventually_ge_atTop (2*M)),
    ho.bound (inv_pos.mpr h₀)] with L hL hw hM h
  intro Q
  change 100 ≤ Q at hw
  have hW : 1 ≤ Q := by linarith only [hw]
  have h₁ : 1 ≤ L := by linarith only [hL]
  have hL₀ := zero_lt_one.trans_le h₁
  have hs : 200 * Q ^ 5100 ≤ L ^ (1/20000 : ℝ) := by
    rw [rpow_natCast, Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hW) _),
      Real.norm_of_nonneg (rpow_nonneg hL₀.le _)] at h
    exact (le_inv_mul_iff₀ h₀).mp h
  have hp (n : ℕ) (hn : n ≤ 5100) : 200 * Q ^ n ≤ L ^ (1/20000 : ℝ) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hn) h₀.le).trans hs
  have hab {a b : ℝ} (ha : a ≤ b) := rpow_le_rpow_of_exponent_le h₁ ha
  have hq : 1 ≤ Q ^ 308 := one_le_pow₀ hW
  have hsmall := hp 308 (by decide)
  refine ⟨hL, hw, (div_le_iff₀ (by positivity)).mpr ?_, ?_, ?_⟩
  · change 2*M ≤ L^(1/400 : ℝ) at hM
    linarith only [hM]
  · linarith only [hq,hsmall,hab (show (1:ℝ)/20000 ≤ 1/10000 by norm_num)]
  intro r A T hr hc
  have ht := hab (show (1:ℝ)/20000 ≤ 1/1000 by norm_num)
  have hl : L ^ (1/20000 : ℝ) ≤ T ∧ T ≤ L ^ (1/1000 : ℝ) := by
    rcases hc with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨ht,le_rfl⟩
    · exact ⟨le_rfl,ht⟩
  refine ⟨hl.1, hl.2, ?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hl.1, hs, hp 2 (by decide), hsmall, hq]
  · linarith only [hl.1, hsmall,hq]
  · rcases hc with ⟨rfl,_⟩|⟨rfl,_⟩
    · linarith only [hq,hsmall,hab (show (1:ℝ)/20000 ≤ 3/10000 by norm_num)]
    have hq' : 10 * Q ^ 308 ≤ Q ^ 3000 := by
      calc
        _ ≤ Q * Q ^ 308 := mul_le_mul_of_nonneg_right (by linarith only [hw]) (by positivity)
        _ = Q ^ 309 := (pow_succ' Q 308).symm
        _ ≤ _ := pow_le_pow_right₀ hW (by decide)
    linarith only [hq,hq']
  · linarith only [hl.1,hsmall,hq]
  · have hr' : 20 * r ≤ 200 * Q ^ 2 := by linarith only [hr]
    suffices h : 20*r*A ≤ T by linarith only [h]
    rcases hc with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · apply (mul_le_mul_of_nonneg_right (hr'.trans (hp 2 (by decide))) (rpow_nonneg hL₀.le _)).trans
      rw [← rpow_add hL₀]
      exact hab (by norm_num)
    · apply (mul_le_mul_of_nonneg_right hr' (pow_nonneg (zero_le_one.trans hW) _)).trans
      rw [mul_assoc, ← pow_add]
      exact hp 3002 (by decide)

end PriceEntropy
