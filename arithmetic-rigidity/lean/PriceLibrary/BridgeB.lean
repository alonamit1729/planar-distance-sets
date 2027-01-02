/-
Our statement `PriceB (9/10)` (`ArithmeticRigidity/PriceB.lean`) is a theorem: it follows from
Assertion B of Price's Lean library, extended to every ratio bound, with the bookkeeping of
`FirstBoxK.lean`.

`PriceB c` is Price's Assertion B for every constant `C` in the bound `D(P) ≤ C n / √(log 2n)`,
every `δ > 0` and every proportion `c₀ < c`. It is proved here for `c = 9/10` from
`Erdos89.first_box_all`: every ratio bound `θ`, every proportion `c₀ < 9/10`, a box of parameter
`exp (δ W)` with `δ ≤ 0.01` and degree at most `100 W²`. A box of parameter `L^{0.01}` is a box of
every parameter `L^δ` with `δ ≥ 0.01`.

The hypothesis of `PriceB` that `P` lies in a number field of degree at most `100 W²` is not used:
the extended library finds the field itself (its Assertion A at every ratio bound).

This is `PriceKBridge/BridgeB.lean` of `../price-library/every-ratio/`, where it was proved in
Lean 4.35.0 for a copy of the statement. Here the statement is our own definition; the proof is
unchanged.
-/
import ArithmeticRigidity.PriceB
import PriceLibrary.Common
import PriceLibrary.FirstBoxK

set_option autoImplicit false

open NumberField Filter

namespace PriceLibrary

open ArithmeticRigidity Erdos89

/-- **Our `PriceB (9/10)` holds**: Price's Assertion B for every constant `C` in the bound on
distances, every `δ > 0` and every proportion `c₀ < 9/10`. -/
theorem priceB : PriceB (9 / 10) := by
  intro C δ hδ c₀ hc₀
  have hd : 0 < min δ 0.01 := lt_min hδ (by norm_num)
  have hu : min δ 0.01 ≤ 0.01 := min_le_right _ _
  obtain ⟨N, hN⟩ := eventually_atTop.1 (first_box_all (θ := C) hd hu hc₀)
  refine ⟨max N 2, ?_⟩
  intro P hn hfew _
  have h2 : 2 ≤ P.card := le_of_max_le_right hn
  have h1 : 1 ≤ P.card := by omega
  obtain ⟨S, hS, hcard, hb⟩ :=
    hN P.card (le_of_max_le_left hn) P rfl (ratio_le_of_fewDistances h1 hfew)
  refine ⟨S, hS, hcard, ?_⟩
  have hb' : InBox S (Real.exp (δ * W P.card)) (100 * W P.card ^ 2) :=
    hb.mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (W_nonneg h2)))
      le_rfl
  have hW : (100 * W P.card ^ 2 : ℝ) = 100 * Wof P ^ 2 := rfl
  rw [← rpow_Lof h1, ← hW]
  exact admitsBoxDegLE_of_inBox hb'

end PriceLibrary

#print axioms PriceLibrary.priceB
