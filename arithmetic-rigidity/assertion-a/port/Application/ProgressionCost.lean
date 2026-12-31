module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorbing the progression parameter count in §8.6
-/

public section
open Real Filter

namespace PriceEntropy

private theorem progression_base_bound {Q T D : ℝ} (hQ : 100 ≤ Q)
    (hd : 0 ≤ D) (hD : D ≤ 40 * Q ^ 2) (ht : 1 ≤ T) (hT : T ≤ exp Q) :
    ((2 * ⌈100 * D * T⌉₊ + 1 : ℕ) : ℝ) ≤ exp (Q ^ 10) := by
  have hq : 1 ≤ Q := by linarith only [hQ]
  have h₀ := zero_le_one.trans hq
  have ht₀ := zero_le_one.trans ht
  have hs : 8000 * Q ^ 2 + 3 ≤ Q ^ 4 := by
    have hl : 8003 ≤ Q ^ 2 := by
      rw [sq]
      exact le_trans (by norm_num)
        (mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 100) hQ)
    rw [show Q ^ 4 = Q ^ 2 * Q ^ 2 by rw [← pow_add]]
    linarith only [one_le_pow₀ hq (n := 2), mul_le_mul_of_nonneg_right hl (sq_nonneg Q)]
  have hc := Nat.ceil_lt_add_one (by positivity : 0 ≤ 100 * D * T)
  have he : Q ≤ exp Q := by linarith only [add_one_le_exp Q]
  calc
    _ ≤ (8000 * Q ^ 2 + 3) * T := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
      linarith only [hc, ht, mul_le_mul_of_nonneg_right hD ht₀]
    _ ≤ exp Q ^ 4 * exp Q :=
      mul_le_mul (hs.trans (pow_le_pow_left₀ h₀ he 4)) hT ht₀ (by positivity)
    _ = exp Q ^ 5 := (pow_succ _ 4).symm
    _ ≤ exp (Q ^ 10) := by
      rw [← exp_nat_mul, exp_le_exp]
      apply le_trans _ (pow_le_pow_right₀ hq (by decide : 2 ≤ 10))
      rw [sq]
      exact mul_le_mul_of_nonneg_right (by push_cast; linarith only [hQ]) h₀

/-- The cover cost of the sums of all copies for an arbitrary choice of
level spacing `Q ^ a`. Bounding the generator count by `Q ^ b` uses a
logarithmic budget of `Q ^ (b + 10)` per level. -/
theorem eventually_progression_cost_of_powers (a b : ℕ) (hb₀ : 100 ≤ b + 10)
    (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, let Q := Real.log L
    ∀ {d k : ℕ} {T : ℝ}, (d : ℝ) ≤ 40 * Q ^ 2 → (k : ℝ) ≤ Q ^ b →
      L ^ (1 / 20000 : ℝ) ≤ T → T ≤ L ^ (1 / 1000 : ℝ) →
      let p := ⌈100 * d * T⌉₊
      let q := ⌈3 * T / Q ^ a⌉₊
      ((((2 * p + 1 : ℕ)^k)^(q+1) : ℕ) : ℝ) * Real.exp (M * ((q : ℝ)+1) * Q ^ 100) ≤
        Real.exp ((M + 1) * ((q : ℝ)+1) * Q ^ (b + 10)) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (100 : ℝ))] with L hL hlog
  intro Q d k T hd hk ht hT p q
  have hQ : 100 ≤ Q := hlog
  have hq : 1 ≤ Q := by linarith only [hQ]
  have h₀ := zero_le_one.trans hq
  have hm := zero_le_one.trans hM
  have hl : 1 ≤ T := (one_le_rpow hL (by norm_num : (0 : ℝ) ≤ 1 / 20000)).trans ht
  have hu : T ≤ exp Q :=
    (hT.trans (rpow_le_self_of_one_le hL (by norm_num))).trans_eq
      (exp_log (zero_lt_one.trans_le hL)).symm
  have hb : ((2 * p + 1 : ℕ) : ℝ) ≤ exp (Q ^ 10) :=
    progression_base_bound hQ (Nat.cast_nonneg _) hd hl hu
  have h₁ : (k : ℝ) * Q ^ 10 ≤ Q ^ (b + 10) := by
    exact (mul_le_mul_of_nonneg_right hk (pow_nonneg h₀ 10)).trans_eq (by rw [← pow_add])
  rw [Nat.cast_pow, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hb k) (q + 1))
    (exp_pos _).le).trans ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add, exp_le_exp, Nat.cast_add, Nat.cast_one]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (q : ℝ) + 1)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hq hb₀)
    (by positivity : 0 ≤ M * ((q : ℝ) + 1))
  linarith only [h₂,h₃]

/-- The translates needed to combine the long generators at all levels
fit the logarithmic cost budget even after including the cover of the
iterated difference sets. The threshold is uniform over d, k and T. -/
theorem eventually_progression_cost (M : ℝ) (hM : 1 ≤ M) :
    ∀ᶠ L : ℝ in atTop, let Q := Real.log L
    ∀ {d k : ℕ} {T : ℝ}, (d : ℝ) ≤ 40 * Q ^ 2 → (k : ℝ) ≤ Q ^ 700 →
      L ^ (1 / 20000 : ℝ) ≤ T → T ≤ L ^ (1 / 1000 : ℝ) →
      let p := ⌈100 * d * T⌉₊
      let q := ⌈3 * T / Q ^ 2000⌉₊
      ((((2 * p + 1 : ℕ)^k)^(q+1) : ℕ) : ℝ) * Real.exp (M * ((q : ℝ)+1) * Q ^ 100) ≤
        Real.exp ((M + 1) * ((q : ℝ)+1) * Q ^ 710) :=
  eventually_progression_cost_of_powers 2000 700 (by decide) M hM

end PriceEntropy

