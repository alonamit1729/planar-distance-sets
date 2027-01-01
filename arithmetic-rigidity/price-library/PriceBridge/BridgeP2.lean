/-
Our hypothesis (P2) is a theorem: it follows from Assertion B of Price's Lean library, with the
bookkeeping of `FirstBoxTheta.lean`.

`PriceP2` (in `Statement.lean`, copied word for word from our project) is proved here for
`δ₀ = Erdos89.exponent = 10⁻¹⁴`, the constant of Price's library, with `δ = δ₀ / 6`, from
`Erdos89.first_box_theta` (in `FirstBoxTheta.lean`): every ratio `θ < 1`, every proportion
`c₀ < 9/10`, a box of parameter `exp (δ W)` and degree at most `100 W²`.

The hypothesis of (P2) that `P` lies in a number field of degree at most `100 W²` is not used:
Price's library finds the field itself (its Assertion A at ratio at most `1`).

With `priceP3` of `Bridge.lean` this gives our `price_P2_P3`, the statement of
`ArithmeticRigidity/Price.lean` that is the part of Hypothesis P taken from Assertions B and C
of Price's manuscript.
-/
import PriceBridge.Statement
import PriceBridge.Bridge
import PriceBridge.FirstBoxTheta

set_option autoImplicit false

open NumberField Filter

namespace PriceBridge

open ArithmeticRigidity Erdos89
open Erdos89.Rotation.Signal.Wide.Terminal.Rebox (exponent)

/-- `L^δ` of our vocabulary is `exp (δ W)` of Price's library. -/
theorem rpow_Lof {P : Finset ℂ} (hP : 1 ≤ P.card) (δ : ℝ) :
    Real.exp (δ * W P.card) = Lof P ^ δ := by
  have hL : 0 < Lof P := by
    unfold Lof
    apply Real.log_pos
    have : (1 : ℝ) ≤ P.card := by exact_mod_cast hP
    linarith
  rw [Real.rpow_def_of_pos hL, mul_comm]
  rfl

/-- **Our (P2) holds**, with `δ₀ = 10⁻¹⁴` (the constant `exponent` of Price's library),
`δ = δ₀ / 6` and the threshold `n₁` of `first_box_theta`. -/
theorem priceP2 : PriceP2 exponent := by
  intro c₁ hc₁ c₀ hc₀
  have hexp : (0 : ℝ) < exponent := by unfold exponent; norm_num
  have hd : 0 < exponent / 6 := by positivity
  have hu : exponent / 6 ≤ 0.01 := by unfold exponent; norm_num
  have h9 : (0.9 : ℝ) = 9 / 10 := by norm_num
  rw [h9] at hc₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (first_box_theta hd hu hc₁ hc₀)
  refine ⟨exponent / 6, hd, by linarith, max N 1, ?_⟩
  intro P hn hfew _
  have h1 : 1 ≤ P.card := le_of_max_le_right hn
  obtain ⟨S, hS, hcard, hb⟩ :=
    hN P.card (le_of_max_le_left hn) P rfl (ratio_le_of_fewDistances h1 hfew)
  refine ⟨S, hS, hcard, ?_⟩
  have hW : (100 * W P.card ^ 2 : ℝ) = 100 * Wof P ^ 2 := rfl
  rw [← rpow_Lof h1, ← hW]
  exact admitsBoxDegLE_of_inBox hb

/-- **The part of Hypothesis P taken from Assertions B and C of Price's manuscript**, in the
words of `price_P2_P3` of our `ArithmeticRigidity/Price.lean`, with `δ₀ = 10⁻¹⁴`. -/
theorem price_P2_P3 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ PriceP2 δ₀ ∧ PriceP3 δ₀ :=
  ⟨exponent, by unfold exponent; norm_num, priceP2, priceP3⟩

end PriceBridge

#print axioms PriceBridge.priceP2
#print axioms PriceBridge.priceP3
#print axioms PriceBridge.price_P2_P3
