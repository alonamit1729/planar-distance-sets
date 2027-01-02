/-
Our statement `PriceB (9/10)` is a theorem: it follows from Assertion B of Price's Lean library,
extended to every ratio bound, with the bookkeeping of `FirstBoxK.lean`.

`PriceB c` (in `Statement.lean`, copied word for word from `ArithmeticRigidity/PriceB.lean` of our
project) is Price's Assertion B for every constant `C` in the bound `D(P) ≤ C n / √(log 2n)`, every
`δ > 0` and every proportion `c₀ < c`. It is proved here for `c = 9/10` from
`Erdos89.first_box_all`: every ratio bound `θ`, every proportion `c₀ < 9/10`, a box of parameter
`exp (δ W)` with `δ ≤ 0.01` and degree at most `100 W²`. A box of parameter `L^{0.01}` is a box of
every parameter `L^δ` with `δ ≥ 0.01`.

The hypothesis of `PriceB` that `P` lies in a number field of degree at most `100 W²` is not used:
the extended library finds the field itself (its Assertion A at every ratio bound).
-/
import PriceKBridge.Statement
import PriceKBridge.Common
import PriceKBridge.FirstBoxK

set_option autoImplicit false

open NumberField Filter

namespace PriceKBridge

open ArithmeticRigidity Erdos89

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

/-- `W n ≥ 0` for `n ≥ 2`. -/
theorem W_nonneg {n : ℕ} (hn : 2 ≤ n) : 0 ≤ W n := by
  unfold W
  apply Real.log_nonneg
  unfold L
  have h4 : (4 : ℝ) ≤ 2 * (n : ℝ) := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact Real.exp_one_lt_d9.le.trans (by linarith)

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

end PriceKBridge

#print axioms PriceKBridge.priceB
