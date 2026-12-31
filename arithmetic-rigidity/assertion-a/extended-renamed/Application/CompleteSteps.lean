module

public import Application.GridTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing the integer refinement and all complete steps
-/

@[expose] public section
open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 3000000


/-- An integer square refinement works, without a dyadic restriction. -/
noncomputable def gridScale (q : ℝ) := log (⌈exp (q^12)⌉₊ : ℝ)

theorem gridScale_bounds {q : ℝ} (hq : 1 ≤ q) :
    q ^ 12 ≤ gridScale q ∧ gridScale q ≤ 2 * q ^ 12 ∧
      exp (gridScale q) = (⌈exp (q^12)⌉₊ : ℝ) := by
  have h₀ := one_le_pow₀ hq (n := 12)
  have h := Nat.le_ceil (exp (q^12))
  have hp := lt_of_lt_of_le (exp_pos _) h
  have h' := Nat.ceil_lt_add_one (exp_pos (q^12)).le
  have h₁ : 2 ≤ exp (q^12) := by linarith only [h₀,add_one_le_exp (q^12)]
  unfold gridScale
  refine ⟨(le_log_iff_exp_le hp).mpr h,(log_le_iff_le_exp hp).mpr ?_,exp_log hp⟩
  rw [two_mul,exp_add]
  nlinarith only [h',h₁]

theorem exists_complete_steps {J T : ℝ} (hJ : 1 ≤ J) (hT : 2 * J ≤ T) :
    ∃ steps : ℕ, 0 < steps ∧ 2 * steps * J ≤ T ∧ T ≤ 2 * ((steps : ℝ) + 1) * J := by
  have hj : 0 < 2 * J := by linarith
  have hk := (one_le_div hj).mpr hT
  refine ⟨⌊T / (2 * J)⌋₊,Nat.floor_pos.mpr hk,?_,?_⟩
  · have h := (le_div_iff₀ hj).mp (Nat.floor_le (zero_le_one.trans hk))
    linarith only [h]
  · have h := (div_lt_iff₀ hj).mp (Nat.lt_floor_add_one (T / (2 * J)))
    linarith only [h]

theorem point_dimension_le (K : ℕ → Type) [∀ n, RCLike (K n)] (r : ℕ) :
    (Module.finrank ℝ (TangentSum K r) : ℝ) ≤ 4 * r := by
  have h := past_dimension_le K r
  rw [paired_dimension,Nat.cast_mul,Nat.cast_ofNat] at h
  linarith only [h]

end PriceEntropy
