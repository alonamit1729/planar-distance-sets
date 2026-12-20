/-
# Part IV: Mertens' upper bounds over `ℚ`, from Chebyshev's bound `θ(x) ≤ x log 4`

Everything here is proved (no hypothesis is left): these are the rational inputs (M_ℚ) of
`cm:eq:Vlower` and of the proof of Lemma `cm:lem:splitsieve` (`part3.tex`).

* `Mert.sum_log_div_le`: `∑_{p ≤ n} log p / p ≤ log n + log 4` (the upper half of Mertens' first
  theorem; from `∏_{p ≤ n} p^{⌊n/p⌋} ∣ n!`, `n! ≤ n^n` and `Chebyshev.theta_le_log4_mul_x`);
* **`Mert.sum_inv_le`**: `∑_{p ≤ N} 1/p ≤ log log N + 3 - log log 2` for `N ≥ 2` (the upper half of
  Mertens' second theorem, by partial summation);
* **`Mert.sum_inv_block_le`**: `∑_{p ≤ N, p ≥ w} 1/p ≤ (log N + log 4) / log w` for `w > 1`
  (so `∑_{w ≤ p ≤ w²} 1/p ≤ 3` for `w ≥ 4`).

`Mert.P N` is the set of primes `p ≤ N`.

No `sorry`, no axioms beyond `propext`, `Classical.choice`, `Quot.sound`.
-/
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization

open Finset

namespace ArithmeticRigidity
namespace PartIV
namespace Mert

noncomputable section

/-- The primes `p ≤ N`. -/
def P (N : ℕ) : Finset ℕ := (Ioc 0 N).filter Nat.Prime

theorem mem_P {N p : ℕ} : p ∈ P N ↔ p.Prime ∧ p ≤ N := by
  unfold P
  rw [mem_filter, mem_Ioc]
  exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.pos, h.2⟩, h.1⟩⟩

theorem P_succ (N : ℕ) :
    P (N + 1) = if (N + 1).Prime then insert (N + 1) (P N) else P N := by
  ext p
  split_ifs with h
  · rw [mem_insert, mem_P, mem_P]
    constructor
    · rintro ⟨hp, hle⟩
      rcases Nat.lt_or_ge p (N + 1) with h1 | h1
      · exact Or.inr ⟨hp, Nat.lt_succ_iff.1 h1⟩
      · exact Or.inl (le_antisymm hle h1)
    · rintro (rfl | ⟨hp, hle⟩)
      · exact ⟨h, le_rfl⟩
      · exact ⟨hp, hle.trans (Nat.le_succ _)⟩
  · rw [mem_P, mem_P]
    constructor
    · rintro ⟨hp, hle⟩
      rcases Nat.lt_or_ge p (N + 1) with h1 | h1
      · exact ⟨hp, Nat.lt_succ_iff.1 h1⟩
      · exact absurd (le_antisymm hle h1 ▸ hp) h
    · rintro ⟨hp, hle⟩
      exact ⟨hp, hle.trans (Nat.le_succ _)⟩

theorem notMem_P_succ (N : ℕ) : N + 1 ∉ P N := fun h => by
  have := (mem_P.1 h).2
  omega

/-- `∏_{p ≤ n} p^{⌊n/p⌋}` divides `n!`. -/
theorem prod_pow_dvd_factorial (n : ℕ) : ∏ p ∈ P n, p ^ (n / p) ∣ n.factorial := by
  refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hpq => ?_) (fun p hp => ?_)
  · exact Nat.coprime_iff_isRelPrime.1 (Nat.Coprime.pow _ _
      ((Nat.coprime_primes (mem_P.1 hp).1 (mem_P.1 hq).1).2 hpq))
  · have hp' := (mem_P.1 hp).1
    rw [hp'.pow_dvd_iff_le_factorization (Nat.factorial_pos n).ne',
      Nat.factorization_factorial hp' (Nat.lt_succ_self _)]
    have h1 : 1 ∈ Ico 1 (Nat.log p n + 1) := by
      rw [mem_Ico]
      exact ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos hp'.one_lt (mem_P.1 hp).2)⟩
    have := Finset.single_le_sum (f := fun i => n / p ^ i) (fun _ _ => Nat.zero_le _) h1
    simpa using this

/-- **Upper half of Mertens' first theorem**: `∑_{p ≤ n} log p / p ≤ log n + log 4`. -/
theorem sum_log_div_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ p ∈ P n, Real.log p / p ≤ Real.log n + Real.log 4 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  -- `∑ ⌊n/p⌋ log p ≤ log n! ≤ n log n`
  have h1 : ∑ p ∈ P n, ((n / p : ℕ) : ℝ) * Real.log p ≤ n * Real.log n := by
    have hle : ∏ p ∈ P n, p ^ (n / p) ≤ n ^ n :=
      (Nat.le_of_dvd (Nat.factorial_pos n) (prod_pow_dvd_factorial n)).trans
        (Nat.factorial_le_pow n)
    have hpos : 0 < ∏ p ∈ P n, p ^ (n / p) :=
      Finset.prod_pos fun p hp => pow_pos (mem_P.1 hp).1.pos _
    have h2 : Real.log ((∏ p ∈ P n, p ^ (n / p) : ℕ) : ℝ) ≤ Real.log ((n ^ n : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (mem_P.1 hp).1.pos
      positivity), Nat.cast_pow, Real.log_pow] at h2
    refine le_trans (le_of_eq ?_) h2
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Nat.cast_pow, Real.log_pow]
  -- `θ(n) ≤ n log 4`
  have h3 : ∑ p ∈ P n, Real.log p ≤ Real.log 4 * n := by
    have := Chebyshev.theta_le_log4_mul_x (x := (n : ℝ)) hn0.le
    unfold Chebyshev.theta at this
    rwa [Nat.floor_natCast] at this
  have h4 : (n : ℝ) * ∑ p ∈ P n, Real.log p / p
      ≤ ∑ p ∈ P n, ((n / p : ℕ) : ℝ) * Real.log p + ∑ p ∈ P n, Real.log p := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (mem_P.1 hp).1.pos
    have hlog : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (mem_P.1 hp).1.one_lt.le)
    have h5 : (n : ℝ) / p ≤ ((n / p : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ hp0]
      have := Nat.lt_div_mul_add (a := n) (mem_P.1 hp).1.pos
      have h6 : (n : ℝ) ≤ ((n / p : ℕ) : ℝ) * p + p := by exact_mod_cast this.le
      linarith
    calc (n : ℝ) * (Real.log p / p) = (n : ℝ) / p * Real.log p := by ring
      _ ≤ (((n / p : ℕ) : ℝ) + 1) * Real.log p := mul_le_mul_of_nonneg_right h5 hlog
      _ = _ := by ring
  have h7 : (n : ℝ) * ∑ p ∈ P n, Real.log p / p ≤ n * (Real.log n + Real.log 4) := by
    linarith
  exact le_of_mul_le_mul_left h7 hn0

/-- **`∑_{p ≤ N, p ≥ w} 1/p ≤ (log N + log 4) / log w`** for `w > 1`. -/
theorem sum_inv_block_le {N : ℕ} (hN : 1 ≤ N) {w : ℝ} (hw : 1 < w) :
    ∑ p ∈ (P N).filter (fun p : ℕ => w ≤ (p : ℝ)), 1 / (p : ℝ)
      ≤ (Real.log N + Real.log 4) / Real.log w := by
  have hlw : 0 < Real.log w := Real.log_pos hw
  rw [le_div_iff₀ hlw, Finset.sum_mul]
  refine le_trans ?_ (sum_log_div_le hN)
  refine le_trans (Finset.sum_le_sum (g := fun p : ℕ => Real.log p / p) fun p hp => ?_)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ => ?_)
  · have hwp : w ≤ (p : ℝ) := (mem_filter.1 hp).2
    have hp0 : (0 : ℝ) < p := by linarith
    rw [one_div, inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (Real.log_le_log (by linarith) hwp) hp0.le
  · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_P.1 hp).1.one_lt.le
    exact div_nonneg (Real.log_nonneg hp1) (by linarith)

/-- The step of the partial summation: `∑_{p ≤ N} 1/p - A(N)/log N`, with
`A(N) = ∑_{p ≤ N} log p / p`, is at most
`log 4 (1/log 2 - 1/log N) + log log N - log log 2`. -/
theorem partial_sum_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ P N, 1 / (p : ℝ) - (∑ p ∈ P N, Real.log p / p) / Real.log N
      ≤ Real.log 4 * (1 / Real.log 2 - 1 / Real.log N)
        + Real.log (Real.log N) - Real.log (Real.log 2) := by
  induction N, hN using Nat.le_induction with
  | base =>
    have h2 : P 2 = {2} := by
      ext p
      rw [mem_P, mem_singleton]
      constructor
      · rintro ⟨hp, hle⟩
        exact le_antisymm hle hp.two_le
      · rintro rfl
        exact ⟨Nat.prime_two, le_rfl⟩
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [h2, Finset.sum_singleton, Finset.sum_singleton]
    have : (1 : ℝ) / ((2 : ℕ) : ℝ) - Real.log ((2 : ℕ) : ℝ) / ((2 : ℕ) : ℝ) / Real.log ((2 : ℕ) : ℝ)
        = 0 := by
      push_cast
      field_simp
      ring
    rw [this]
    push_cast
    simp
  | succ N hN ih =>
    have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hL : 0 < Real.log N := Real.log_pos (by linarith)
    have hLL : Real.log N ≤ Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by linarith) (by push_cast; linarith)
    have hL' : 0 < Real.log ((N + 1 : ℕ) : ℝ) := lt_of_lt_of_le hL hLL
    set L := Real.log N with hLdef
    set L' := Real.log ((N + 1 : ℕ) : ℝ) with hL'def
    set A := ∑ p ∈ P N, Real.log p / p with hA
    have hAle : A ≤ L + Real.log 4 := sum_log_div_le (by omega)
    -- the difference of the left sides is `A (1/L - 1/L')`
    have hstep : ∑ p ∈ P (N + 1), 1 / (p : ℝ) - (∑ p ∈ P (N + 1), Real.log p / p) / L'
        = ∑ p ∈ P N, 1 / (p : ℝ) - A / L + A * (1 / L - 1 / L') := by
      rw [P_succ]
      split_ifs with hp
      · rw [Finset.sum_insert (notMem_P_succ N), Finset.sum_insert (notMem_P_succ N), ← hA,
          ← hL'def]
        have hN1 : (((N + 1 : ℕ) : ℝ)) ≠ 0 := by positivity
        field_simp
        ring
      · rw [← hA]
        field_simp
        ring
    have hw : 0 ≤ 1 / L - 1 / L' := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hL hLL
    have h1 : A * (1 / L - 1 / L') ≤ (L + Real.log 4) * (1 / L - 1 / L') :=
      mul_le_mul_of_nonneg_right hAle hw
    -- `1 - L/L' ≤ log L' - log L`
    have h2 : 1 - L / L' ≤ Real.log L' - Real.log L := by
      have := Real.log_le_sub_one_of_pos (div_pos hL hL')
      rw [Real.log_div hL.ne' hL'.ne'] at this
      linarith
    have h3 : L * (1 / L - 1 / L') = 1 - L / L' := by
      field_simp
    rw [hstep]
    have h4 : (L + Real.log 4) * (1 / L - 1 / L')
        = (1 - L / L') + Real.log 4 * (1 / L - 1 / L') := by rw [← h3]; ring
    linarith

/-- **Upper half of Mertens' second theorem**: `∑_{p ≤ N} 1/p ≤ log log N + 3 - log log 2`. -/
theorem sum_inv_le {N : ℕ} (hN : 2 ≤ N) :
    ∑ p ∈ P N, 1 / (p : ℝ) ≤ Real.log (Real.log N) + (3 - Real.log (Real.log 2)) := by
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL : 0 < Real.log N := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
  have h1 := partial_sum_le hN
  have h2 : (∑ p ∈ P N, Real.log p / p) / Real.log N ≤ 1 + Real.log 4 / Real.log N := by
    rw [div_le_iff₀ hL]
    have := sum_log_div_le (n := N) (by omega)
    have e : (1 + Real.log 4 / Real.log N) * Real.log N = Real.log N + Real.log 4 := by
      field_simp
    rw [e]; exact this
  have h3 : Real.log 4 * (1 / Real.log 2 - 1 / Real.log N) = 2 - Real.log 4 / Real.log N := by
    rw [h4]; field_simp
  linarith

/-- The constant of `sum_inv_le` is positive. -/
theorem const_pos : 0 < 3 - Real.log (Real.log 2) := by
  have : Real.log (Real.log 2) ≤ Real.log 2 - 1 :=
    Real.log_le_sub_one_of_pos (Real.log_pos (by norm_num))
  have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  linarith

end

end Mert
end PartIV
end ArithmeticRigidity
