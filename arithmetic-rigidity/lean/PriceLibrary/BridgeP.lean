/-
(P2) and (P3) of Hypothesis P (`ArithmeticRigidity/Price.lean`) from Price's Lean library
extended to every ratio bound.

`PriceBridge/Bridge.lean` and `PriceBridge/BridgeP2.lean` of `../price-library/` proved the same
two statements in Lean 4.35.0 from the library as published, for a copy of the statements, through
`PriceBridge/Theta.lean` (Assertion C at every ratio `θ < 1`) and `PriceBridge/FirstBoxTheta.lean`
(Assertion B at every ratio `θ < 1`). The library extended to every ratio bound has both at every
ratio bound: Assertion C is `Erdos89.box_improvement_fixed`, and Assertion B is
`Erdos89.first_box_all` of `FirstBoxK.lean`. So those two files are not needed here, and the
proofs of `priceP2` and `priceP3` below are those of `PriceBridge/`, with these two theorems in
place of `first_box_theta` and `box_improvement_theta` and with our own definitions in place of the
copies.
-/
import ArithmeticRigidity.Price
import PriceLibrary.Common
import PriceLibrary.FirstBoxK

set_option autoImplicit false

open NumberField Filter

namespace PriceLibrary

open ArithmeticRigidity Erdos89
open Erdos89.Rotation.Signal.Wide.Terminal.Rebox (exponent)

/-- **Our (P2) holds**, with `δ₀ = 10⁻¹⁴` (the constant `exponent` of Price's library),
`δ = δ₀ / 6` and the threshold `n₁` of `first_box_all` at the ratio bound `c₁`. -/
theorem priceP2 : PriceP2 exponent := by
  intro c₁ _ c₀ hc₀
  have hexp : (0 : ℝ) < exponent := by unfold exponent; norm_num
  have hd : 0 < exponent / 6 := by positivity
  have hu : exponent / 6 ≤ 0.01 := by unfold exponent; norm_num
  have h9 : (0.9 : ℝ) = 9 / 10 := by norm_num
  rw [h9] at hc₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (first_box_all (θ := c₁) hd hu hc₀)
  refine ⟨exponent / 6, hd, by linarith, max N 1, ?_⟩
  intro P hn hfew _
  have h1 : 1 ≤ P.card := le_of_max_le_right hn
  obtain ⟨S, hS, hcard, hb⟩ :=
    hN P.card (le_of_max_le_left hn) P rfl (ratio_le_of_fewDistances h1 hfew)
  refine ⟨S, hS, hcard, ?_⟩
  have hW : (100 * W P.card ^ 2 : ℝ) = 100 * Wof P ^ 2 := rfl
  rw [← rpow_Lof h1, ← hW]
  exact admitsBoxDegLE_of_inBox hb

/-- **Our (P3) holds**, with `δ₀ = 10⁻¹⁴` (the constant `exponent` of Price's library),
`C₀ = 1` and `T_θ = exp (max t_θ 1)`, where `t_θ` is the threshold of `box_improvement_fixed`
at the ratio bound `θ`. -/
theorem priceP3 : PriceP3 exponent := by
  intro θ _
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (box_improvement_fixed θ)
  refine ⟨1, Real.exp (max t₀ 1), ?_⟩
  intro P T d hfew hbox hd hT hTL
  have hT0 : 0 < T := (Real.exp_pos _).trans_le hT
  have ht : max t₀ 1 ≤ Real.log T := (Real.le_log_iff_exp_le hT0).2 hT
  have hexp : (0 : ℝ) < exponent := by unfold exponent; norm_num
  have hT1 : (1 : ℝ) < T :=
    calc (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.2 one_pos
      _ ≤ Real.exp (max t₀ 1) := Real.exp_le_exp.2 (le_max_right _ _)
      _ ≤ T := hT
  -- `T ≤ L^δ₀` with `T > 1` forces `n ≥ 2`.
  have hcard : 2 ≤ P.card := by
    by_contra hlt
    replace hlt : P.card < 2 := by omega
    have h1 : Lof P ^ exponent ≤ 1 := by
      unfold Lof
      interval_cases hc : P.card
      · simp [Real.zero_rpow hexp.ne']
      · apply Real.rpow_le_one _ _ hexp.le
        · positivity
        · have := Real.log_two_lt_d9
          norm_num at this ⊢
          linarith
    linarith
  have hL1 : 1 < Lof P := by
    unfold Lof
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have h2 : (2 : ℝ) ≤ P.card := by exact_mod_cast hcard
    have := Real.exp_one_lt_d9
    norm_num at this
    linarith
  have htW : Real.log T ≤ exponent * W P.card := by
    have := Real.log_le_log hT0 hTL
    rwa [Real.log_rpow (by linarith)] at this
  have hbox' : InBox P (Real.exp (Real.log T)) (Real.log T ^ 3) := by
    rw [Real.exp_log hT0]
    exact (inBox_of_admitsBox hbox).mono le_rfl hd
  obtain ⟨Q, hQ, hc, hb⟩ := ht₀ (Real.log T) (le_of_max_le_left ht) P ⟨hcard, htW, hbox'⟩
    (ratio_le_of_fewDistances (by omega) hfew)
  have hsq : Real.sqrt T = Real.exp (Real.log T / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hT0]
    congr 1
    ring
  refine ⟨Q, hQ, hc, ?_⟩
  rw [hsq, Real.log_exp]
  exact admitsBoxDegLE_of_inBox hb

/-- **The part of Hypothesis P taken from Assertions B and C of Price's manuscript**, in the
words of `price_P2_P3` of our `ArithmeticRigidity/Price.lean`, with `δ₀ = 10⁻¹⁴`. -/
theorem price_P2_P3 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ PriceP2 δ₀ ∧ PriceP3 δ₀ :=
  ⟨exponent, by unfold exponent; norm_num, priceP2, priceP3⟩

end PriceLibrary

#print axioms PriceLibrary.priceP2
#print axioms PriceLibrary.priceP3
#print axioms PriceLibrary.price_P2_P3
