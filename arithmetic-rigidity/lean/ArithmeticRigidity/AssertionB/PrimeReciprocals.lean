/-
The reciprocal prime bound of Section 16 of Price's manuscript (Hexagon 2612.03581v1):

"We use the elementary reciprocal prime bound `∑_{p≤x} 1/p ≪ log log(3x)`, which follows already
by bounding the Euler product at `1 + 1/log x` by `1 + log x`, for `x ≥ 2`."

THIS FILE (Claude) proves the bound from Chebyshev's estimate `θ(x) ≤ x log 4` of Mathlib
(`Chebyshev.theta_le_log4_mul_x`), by dyadic blocks in place of the Euler product:
* `card_primes_block_le`: at most `2^{k+2}/k` primes lie in `[2^k, 2^{k+1})`, `k ≥ 1`;
* `sum_inv_primes_block_le`: their reciprocals add up to at most `4/k`;
* `sum_inv_primes_two_pow_le`: `∑_{p < 2^{N+1}} 1/p ≤ 4 H_N ≤ 4(1 + log N)`, `H_N` the harmonic
  number;
* `sum_inv_primes_le`: `∑_{p ≤ n} 1/p ≤ 4(1 + log(2 log 2n))` for `n ≥ 1`.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Harmonic.Bounds

open Finset

namespace ArithmeticRigidity.AssertionB

/-- The reciprocal of `i` if `i` is prime, else `0`. -/
noncomputable def primeInv (i : ℕ) : ℝ := if i.Prime then 1 / (i : ℝ) else 0

theorem primeInv_nonneg (i : ℕ) : 0 ≤ primeInv i := by
  unfold primeInv; split_ifs <;> positivity

/-- **Chebyshev in a dyadic block**: at most `2^{k+2}/k` primes lie in `[2^k, 2^{k+1})`. -/
theorem card_primes_block_le (k : ℕ) (hk : 1 ≤ k) :
    (#((Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) : ℝ) ≤ 2 ^ (k + 2) / k := by
  set B := (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime with hB
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  -- each prime of the block has `log p ≥ k log 2`
  have h1 : (#B : ℝ) * (k * Real.log 2) ≤ ∑ p ∈ B, Real.log p := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum B (fun p : ℕ => Real.log p) _ fun p hp => ?_
    rw [hB, mem_filter, mem_Ico] at hp
    have hp2 : ((2 : ℝ) ^ k) ≤ p := by exact_mod_cast hp.1.1
    calc (k : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ k) := by rw [Real.log_pow]
      _ ≤ Real.log p := Real.log_le_log (by positivity) hp2
  -- the block lies below `2^{k+1}`
  have h2 : ∑ p ∈ B, Real.log p ≤ Chebyshev.theta ((2 : ℝ) ^ (k + 1)) := by
    rw [Chebyshev.theta]
    have hfl : ⌊((2 : ℝ) ^ (k + 1))⌋₊ = 2 ^ (k + 1) := by exact_mod_cast Nat.floor_natCast _
    rw [hfl]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun p hp _ => ?_
    · intro p hp
      rw [hB, mem_filter, mem_Ico] at hp
      rw [mem_filter, mem_Ioc]
      exact ⟨⟨hp.2.pos, hp.1.2.le⟩, hp.2⟩
    · rw [mem_filter] at hp
      exact Real.log_nonneg (by exact_mod_cast hp.2.one_lt.le)
  have h3 := Chebyshev.theta_le_log4_mul_x (x := (2 : ℝ) ^ (k + 1)) (by positivity)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  rw [h4] at h3
  rw [le_div_iff₀ hk0]
  have h5 : (#B : ℝ) * (k * Real.log 2) ≤ 2 * Real.log 2 * 2 ^ (k + 1) := (h1.trans h2).trans h3
  have h6 : (#B : ℝ) * k * Real.log 2 ≤ 2 ^ (k + 2) * Real.log 2 := by
    calc (#B : ℝ) * k * Real.log 2 = (#B : ℝ) * (k * Real.log 2) := by ring
      _ ≤ 2 * Real.log 2 * 2 ^ (k + 1) := h5
      _ = 2 ^ (k + 2) * Real.log 2 := by ring
  exact le_of_mul_le_mul_right h6 hlog2

/-- The reciprocals of the primes in `[2^k, 2^{k+1})` add up to at most `4/k`. -/
theorem sum_inv_primes_block_le (k : ℕ) (hk : 1 ≤ k) :
    ∑ i ∈ Ico (2 ^ k) (2 ^ (k + 1)), primeInv i ≤ 4 / k := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hpow : (0 : ℝ) < 2 ^ k := by positivity
  unfold primeInv
  rw [← sum_filter]
  calc ∑ i ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, 1 / (i : ℝ)
      ≤ ∑ _i ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime, 1 / (2 : ℝ) ^ k := by
        refine sum_le_sum fun i hi => ?_
        rw [mem_filter, mem_Ico] at hi
        have : ((2 : ℝ) ^ k) ≤ i := by exact_mod_cast hi.1.1
        exact one_div_le_one_div_of_le hpow this
    _ = (#((Ico (2 ^ k) (2 ^ (k + 1))).filter Nat.Prime) : ℝ) / 2 ^ k := by
        rw [sum_const, nsmul_eq_mul]; ring
    _ ≤ (2 ^ (k + 2) / k) / 2 ^ k := by
        gcongr; exact card_primes_block_le k hk
    _ = 4 / k := by
        rw [div_div, pow_add]; field_simp; norm_num

/-- `∑_{p < 2^{N+1}} 1/p ≤ 4 H_N`. -/
theorem sum_primeInv_two_pow_le (N : ℕ) :
    ∑ i ∈ range (2 ^ (N + 1)), primeInv i ≤ 4 * (harmonic N : ℝ) := by
  induction N with
  | zero =>
      simp [primeInv, sum_range_succ, Nat.not_prime_zero, Nat.not_prime_one]
  | succ N ih =>
      have hsplit : ∑ i ∈ range (2 ^ (N + 2)), primeInv i =
          ∑ i ∈ range (2 ^ (N + 1)), primeInv i +
            ∑ i ∈ Ico (2 ^ (N + 1)) (2 ^ (N + 1 + 1)), primeInv i := by
        rw [range_eq_Ico, range_eq_Ico, sum_Ico_consecutive _ (Nat.zero_le _)
          (Nat.pow_le_pow_right (by norm_num) (by omega))]
      rw [hsplit, harmonic_succ]
      have hb := sum_inv_primes_block_le (N + 1) (by omega)
      push_cast
      have e : (4 : ℝ) / (N + 1 : ℕ) = 4 * ((N : ℝ) + 1)⁻¹ := by push_cast; ring
      rw [e] at hb
      linarith

/-- **The reciprocal prime bound**: `∑_{p ≤ n} 1/p ≤ 4(1 + log(2 log 2n))` for `n ≥ 1`. -/
theorem sum_inv_primes_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ (Icc 1 n).filter Nat.Prime, (1 : ℝ) / p ≤
      4 * (1 + Real.log (2 * Real.log (2 * n))) := by
  set N := Nat.log 2 n with hN
  have hlt : n < 2 ^ (N + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hsub : ∑ p ∈ (Icc 1 n).filter Nat.Prime, (1 : ℝ) / p ≤
      ∑ i ∈ range (2 ^ (N + 1)), primeInv i := by
    unfold primeInv
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => by positivity
    intro p hp
    rw [mem_filter, mem_Icc] at hp
    rw [mem_filter, mem_range]
    exact ⟨lt_of_le_of_lt hp.1.2 hlt, hp.2⟩
  have hharm := sum_primeInv_two_pow_le N
  have hlog := harmonic_le_one_add_log N
  have hL : Real.log N ≤ Real.log (2 * Real.log (2 * n)) := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hL0 : 0 < Real.log (2 * n) := Real.log_pos (by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith)
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      refine Real.log_nonneg ?_
      have h2 : Real.log 2 ≤ Real.log (2 * n) := Real.log_le_log (by norm_num) (by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith)
      have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num); norm_num at this ⊢; linarith
      linarith
    · refine Real.log_le_log (by exact_mod_cast hpos) ?_
      -- `2^N ≤ n`, so `N log 2 ≤ log n`
      have hpowle : 2 ^ N ≤ n := Nat.pow_log_le_self 2 (by omega)
      have h1 : (N : ℝ) * Real.log 2 ≤ Real.log n := by
        rw [← Real.log_pow]
        exact Real.log_le_log (by positivity) (by exact_mod_cast hpowle)
      have h2 : Real.log n ≤ Real.log (2 * n) := Real.log_le_log hn0 (by linarith)
      have h3 : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num); norm_num at this ⊢; linarith
      nlinarith
  calc ∑ p ∈ (Icc 1 n).filter Nat.Prime, (1 : ℝ) / p ≤ 4 * (harmonic N : ℝ) := hsub.trans hharm
    _ ≤ 4 * (1 + Real.log N) := by gcongr
    _ ≤ 4 * (1 + Real.log (2 * Real.log (2 * n))) := by gcongr

end ArithmeticRigidity.AssertionB
