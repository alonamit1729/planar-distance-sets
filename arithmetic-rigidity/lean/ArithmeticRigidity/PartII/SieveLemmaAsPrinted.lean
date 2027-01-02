import ArithmeticRigidity.PartII.SieveFundamentalLemma

/-!
# The printed form of the fundamental lemma of the sieve is false

Iwaniec–Kowalski, *Analytic Number Theory*, Lemma 6.3, is printed for all `z ≤ D` (there: for
`w < z ≤ y`). Until 2 January 2027 this project assumed it in that form, `FundamentalLemmaAsPrinted`
below (with the sign conditions restricted to `n ∣ P(D)`, which makes it weaker than the printed
one). `not_fundamentalLemmaAsPrinted` proves its negation, so every theorem that assumed it was
vacuous. The corrected statement, with the range that the proof of Lemma R needs, is proved in
`SieveFundamentalLemma.lean`. Nothing in the project uses the present file; it is kept as a record.

The counterexample: `κ = 1`, `q` a large prime, `z = D = 2q`, `g(2) = 1 - log 2 / log D`,
`g(q) = 1/2`, `g = 0` at the other primes, `K = log D`. The dimension condition holds. The sign
conditions at `n = 2` and `n = q` force `λ⁻_2 = λ⁻_q = -1`, and `λ⁻_{2q} = 0` because `2q ≥ D`. So
`∑_{d ∣ P(z)} λ⁻_d g(d) = 1 - g(2) - g(q) = log 2 / log D - 1/2`, while
`∏_{p < z} (1 - g(p)) = (log 2 / log D) / 2` tends to `0`, and the claimed error is a constant times
this product.
-/

open Finset

namespace ArithmeticRigidity.PartII.LemmaRProof

open BetaSieve (mem_primesIn)

noncomputable section

/-- Iwaniec–Kowalski, Lemma 6.3, with the printed range `z ≤ D`. This statement is false. -/
def FundamentalLemmaAsPrinted : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C : ℝ, ∀ D : ℝ, 1 < D → ∃ lamP lamM : ℕ → ℝ,
    lamP 1 = 1 ∧ lamM 1 = 1 ∧ (∀ d, |lamP d| ≤ 1 ∧ |lamM d| ≤ 1) ∧
    (∀ d : ℕ, D ≤ d → lamP d = 0 ∧ lamM d = 0) ∧
    (∀ n : ℕ, 1 < n → n ∣ primorialBelow D →
      ∑ d ∈ n.divisors, lamM d ≤ 0 ∧ 0 ≤ ∑ d ∈ n.divisors, lamP d) ∧
    ∀ (g : ℕ → ℝ) (K : ℝ), 0 ≤ K → (∀ p : ℕ, p.Prime → 0 ≤ g p ∧ g p < 1) →
      (∀ w z : ℝ, 2 ≤ w → w < z → z ≤ D →
        ∏ p ∈ primesIn w z, (1 - g p)⁻¹
          ≤ (Real.log z / Real.log w) ^ κ * (1 + K / Real.log w)) →
      ∀ z : ℝ, 2 ≤ z → z ≤ D →
        |∑ d ∈ (primorialBelow z).divisors, lamP d * gMul g d - ∏ p ∈ primesIn 0 z, (1 - g p)|
          ≤ C * Real.exp (-(Real.log D / Real.log z)) * (1 + K / Real.log z) ^ 10
            * ∏ p ∈ primesIn 0 z, (1 - g p) ∧
        |∑ d ∈ (primorialBelow z).divisors, lamM d * gMul g d - ∏ p ∈ primesIn 0 z, (1 - g p)|
          ≤ C * Real.exp (-(Real.log D / Real.log z)) * (1 + K / Real.log z) ^ 10
            * ∏ p ∈ primesIn 0 z, (1 - g p)

/-- `g(2) = 1 - log 2 / log D`, `g(q) = 1/2`, `g = 0` elsewhere. -/
def gBad (q : ℕ) (p : ℕ) : ℝ :=
  if p = 2 then 1 - Real.log 2 / Real.log (2 * q) else if p = q then 1 / 2 else 0

theorem prime_dvd_primorialBelow {z : ℝ} {p : ℕ} (hp : p.Prime) (h : (p : ℝ) < z) :
    p ∣ primorialBelow z :=
  Finset.dvd_prod_of_mem _ (mem_primesIn.2 ⟨hp, Nat.cast_nonneg _, h⟩)

theorem primorialBelow_ne_zero (z : ℝ) : primorialBelow z ≠ 0 :=
  (Finset.prod_pos fun _ hp => (mem_primesIn.1 hp).1.pos).ne'

/-- The printed form of the fundamental lemma (all `z ≤ D`) is false. -/
theorem not_fundamentalLemmaAsPrinted : ¬ FundamentalLemmaAsPrinted := by
  intro hF
  obtain ⟨C, hC⟩ := hF 1 one_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- a large prime
  obtain ⟨q, hqN, hq⟩ := Nat.exists_infinite_primes (max 4 ⌈Real.exp (Real.log 2 * (1024 * |C| + 2))⌉₊)
  have hq4 : 4 ≤ q := (le_max_left _ _).trans hqN
  have hq4' : (4 : ℝ) ≤ q := by exact_mod_cast hq4
  have hqbig : Real.exp (Real.log 2 * (1024 * |C| + 2)) ≤ q :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hqN)
  have hq2 : q ≠ 2 := by omega
  set D : ℝ := 2 * q with hD
  have hD8 : 8 ≤ D := by rw [hD]; linarith
  have hqD : (q : ℝ) < D := by rw [hD]; linarith
  have hlq : Real.log 2 * (1024 * |C| + 2) ≤ Real.log q :=
    (Real.le_log_iff_exp_le (by linarith)).2 hqbig
  have hlqD : Real.log q < Real.log D := Real.log_lt_log (by linarith) hqD
  have hl4 : 2 * Real.log 2 ≤ Real.log q := by
    have : Real.log 4 ≤ Real.log q := Real.log_le_log (by norm_num) hq4'
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat] at this
  have hlD : 0 < Real.log D := by linarith
  set L := Real.log D / Real.log 2 with hL
  have hL2 : 2 ≤ L := by rw [hL, le_div_iff₀ hl2]; linarith
  have hLC : 1024 * |C| + 2 < L := by
    rw [hL, lt_div_iff₀ hl2]; linarith
  have hL0 : 0 < L := by linarith
  have hLinv : Real.log 2 / Real.log D = L⁻¹ := by rw [hL, inv_div]
  have hg2 : gBad q 2 = 1 - L⁻¹ := by unfold gBad; rw [ite_eq_left rfl, ← hD, hLinv]
  have hgq : gBad q q = 1 / 2 := by unfold gBad; rw [ite_eq_right hq2, ite_eq_left rfl]
  have hg0 : ∀ p, p ≠ 2 → p ≠ q → gBad q p = 0 := fun p h1 h2 => by
    unfold gBad; rw [ite_eq_right h1, ite_eq_right h2]
  have hLi0 : 0 < L⁻¹ := inv_pos.2 hL0
  have hLi1 : L⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ hL0 (by norm_num)]; norm_num; exact hL2
  obtain ⟨lamP, lamM, -, h1M, hbd, hsupp, hsign, hmain⟩ := hC D (by linarith)
  -- the product over the primes
  have hprod : ∀ w z : ℝ, ∏ p ∈ primesIn w z, (1 - gBad q p)⁻¹ =
      (if w ≤ 2 ∧ (2 : ℝ) < z then L else 1) * (if w ≤ q ∧ (q : ℝ) < z then 2 else 1) := by
    intro w z
    have e : ∀ p ∈ primesIn w z, (1 - gBad q p)⁻¹ =
        (if p = 2 then L else 1) * (if p = q then 2 else 1) := by
      intro p _
      by_cases h1 : p = 2
      · subst h1
        rw [hg2, ite_eq_left rfl, ite_eq_right (Ne.symm hq2)]; norm_num
      · by_cases h2 : p = q
        · subst h2
          rw [hgq, ite_eq_right h1, ite_eq_left rfl]; norm_num
        · rw [hg0 p h1 h2, ite_eq_right h1, ite_eq_right h2]; norm_num
    rw [Finset.prod_congr rfl e, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    have m2 : 2 ∈ primesIn w z ↔ w ≤ 2 ∧ (2 : ℝ) < z := by
      rw [mem_primesIn]; simp [Nat.prime_two]
    have mq : q ∈ primesIn w z ↔ w ≤ q ∧ (q : ℝ) < z := by
      rw [mem_primesIn]; simp [hq]
    simp only [m2, mq]
  -- the dimension condition, with `K = log D`
  have hdim : ∀ w z : ℝ, 2 ≤ w → w < z → z ≤ D →
      ∏ p ∈ primesIn w z, (1 - gBad q p)⁻¹
        ≤ (Real.log z / Real.log w) ^ (1 : ℝ) * (1 + Real.log D / Real.log w) := by
    intro w z hw hwz hzD
    rw [hprod, Real.rpow_one]
    have hlw : 0 < Real.log w := Real.log_pos (by linarith)
    have hlwz : Real.log w < Real.log z := Real.log_lt_log (by linarith) hwz
    have hr1 : 1 ≤ Real.log z / Real.log w := by rw [le_div_iff₀ hlw]; linarith
    have hr2 : 0 < Real.log D / Real.log w := div_pos hlD hlw
    by_cases h2 : w ≤ 2 ∧ (2 : ℝ) < z
    · have hw2 : w = 2 := le_antisymm h2.1 hw
      subst hw2
      rw [ite_eq_left h2, ← hL]
      by_cases hqz : (2 : ℝ) ≤ q ∧ (q : ℝ) < z
      · rw [ite_eq_left hqz]
        have h3 : 2 ≤ Real.log z / Real.log 2 := by
          rw [le_div_iff₀ hl2]
          have : Real.log q < Real.log z := Real.log_lt_log (by linarith) hqz.2
          linarith
        nlinarith
      · rw [ite_eq_right hqz]
        nlinarith
    · rw [ite_eq_right h2, one_mul]
      split_ifs with hqz
      · have h3 : 1 ≤ Real.log D / Real.log w := by
          rw [le_div_iff₀ hlw]
          have : Real.log w ≤ Real.log D := Real.log_le_log (by linarith) (by linarith)
          linarith
        nlinarith
      · nlinarith
  have hgb : ∀ p : ℕ, p.Prime → 0 ≤ gBad q p ∧ gBad q p < 1 := by
    intro p _
    by_cases h1 : p = 2
    · subst h1; rw [hg2]; constructor <;> linarith
    · by_cases h2 : p = q
      · subst h2; rw [hgq]; norm_num
      · rw [hg0 p h1 h2]; norm_num
  have hfin := (hmain (gBad q) (Real.log D) hlD.le hgb hdim D (by linarith) le_rfl).2
  -- the weights at `2`, `q`, `2q`
  have hPne := primorialBelow_ne_zero D
  have hlam : ∀ p : ℕ, p.Prime → (p : ℝ) < D → lamM p = -1 := by
    intro p hp hpD
    have h1 := (hsign p hp.one_lt (prime_dvd_primorialBelow hp hpD)).1
    rw [Nat.Prime.sum_divisors hp, h1M] at h1
    have h2 := (abs_le.1 (hbd p).2).1
    linarith
  have hl2' : lamM 2 = -1 := hlam 2 Nat.prime_two (by push_cast; linarith)
  have hlq' : lamM q = -1 := hlam q hq hqD
  have hl2q : lamM (2 * q) = 0 := (hsupp (2 * q) (by push_cast; exact hD.le)).2
  -- the sum
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
  have h2qdvd : 2 * q ∣ primorialBelow D :=
    hcop.mul_dvd_of_dvd_of_dvd (prime_dvd_primorialBelow Nat.prime_two (by push_cast; linarith))
      (prime_dvd_primorialBelow hq hqD)
  have hsq : Squarefree (primorialBelow D) := by
    have h0 : (primorialBelow D).primeFactors = primesIn 0 D :=
      Nat.primeFactors_prod fun p hp => (mem_primesIn.1 hp).1
    have := Nat.squarefree_prod_primeFactors (primorialBelow D)
    rwa [h0] at this
  have hsum : ∑ d ∈ (primorialBelow D).divisors, lamM d * gMul (gBad q) d
      = ∑ d ∈ (2 * q).divisors, lamM d * gMul (gBad q) d := by
    symm
    refine Finset.sum_subset (Nat.divisors_subset_of_dvd hPne h2qdvd) fun d hd hd' => ?_
    have hd1 := (Nat.mem_divisors.1 hd).1
    have hdsq : Squarefree d := Squarefree.squarefree_of_dvd hd1 hsq
    have : ∃ p ∈ d.primeFactors, p ≠ 2 ∧ p ≠ q := by
      by_contra hcon
      push Not at hcon
      apply hd'
      rw [Nat.mem_divisors]
      refine ⟨?_, by positivity⟩
      rw [← Nat.prod_primeFactors_of_squarefree hdsq]
      have hsub : d.primeFactors ⊆ {2, q} := by
        intro p hp
        by_cases h : p = 2
        · simp [h]
        · simp [hcon p hp h]
      have := Finset.prod_dvd_prod_of_subset _ _ (fun p => p) hsub
      rwa [Finset.prod_pair (Ne.symm hq2)] at this
    obtain ⟨p, hp, h1, h2⟩ := this
    have : gMul (gBad q) d = 0 := Finset.prod_eq_zero hp (hg0 p h1 h2)
    rw [this, mul_zero]
  have hdiv : (2 * q).divisors = {1, 2, q, 2 * q} := by
    ext d
    rw [Nat.mem_divisors]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hd, -⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := (Nat.dvd_mul).1 hd
      rcases (Nat.dvd_prime Nat.prime_two).1 ha with rfl | rfl <;>
        rcases (Nat.dvd_prime hq).1 hb with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨one_dvd _, by omega⟩
      · exact ⟨dvd_mul_right _ _, by omega⟩
      · exact ⟨dvd_mul_left _ _, by omega⟩
      · exact ⟨dvd_rfl, by omega⟩
  have hgm1 : gMul (gBad q) 1 = 1 := by simp [gMul]
  have hgm2 : gMul (gBad q) 2 = 1 - L⁻¹ := by
    unfold gMul; rw [Nat.Prime.primeFactors Nat.prime_two, Finset.prod_singleton, hg2]
  have hgmq : gMul (gBad q) q = 1 / 2 := by
    unfold gMul; rw [Nat.Prime.primeFactors hq, Finset.prod_singleton, hgq]
  have hS : ∑ d ∈ (primorialBelow D).divisors, lamM d * gMul (gBad q) d = L⁻¹ - 1 / 2 := by
    rw [hsum, hdiv, Finset.sum_insert, Finset.sum_insert, Finset.sum_insert,
      Finset.sum_singleton, h1M, hl2', hlq', hl2q, hgm1, hgm2, hgmq]
    · ring
    · simp only [Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    · simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  have hV : ∏ p ∈ primesIn 0 D, (1 - gBad q p) = (L * 2)⁻¹ := by
    have h := hprod 0 D
    rw [ite_eq_left ⟨by norm_num, by linarith⟩, ite_eq_left ⟨Nat.cast_nonneg _, hqD⟩,
      Finset.prod_inv_distrib] at h
    rw [← h, inv_inv]
  rw [hS, hV, div_self hlD.ne'] at hfin
  have h1 : 1 / 2 - L⁻¹ / 2 ≤ |L⁻¹ - 1 / 2 - (L * 2)⁻¹| := by
    rw [mul_inv]
    have := neg_abs_le (L⁻¹ - 1 / 2 - L⁻¹ * 2⁻¹)
    linarith
  have h2 : C * Real.exp (-1) * (1 + 1) ^ 10 * (L * 2)⁻¹ ≤ |C| * 1024 * (L⁻¹ / 2) := by
    have e1 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
    have e2 : C * Real.exp (-1) ≤ |C| * 1 :=
      mul_le_mul (le_abs_self C) e1 (Real.exp_pos _).le (abs_nonneg C)
    have e3 : (0 : ℝ) ≤ (1 + 1) ^ 10 * (L * 2)⁻¹ := by positivity
    calc C * Real.exp (-1) * (1 + 1) ^ 10 * (L * 2)⁻¹
        = C * Real.exp (-1) * ((1 + 1) ^ 10 * (L * 2)⁻¹) := by ring
      _ ≤ |C| * 1 * ((1 + 1) ^ 10 * (L * 2)⁻¹) := mul_le_mul_of_nonneg_right e2 e3
      _ = |C| * 1024 * (L⁻¹ / 2) := by rw [mul_inv]; ring
  have h3 : 1 / 2 - L⁻¹ / 2 ≤ |C| * 1024 * (L⁻¹ / 2) := h1.trans (hfin.trans h2)
  have h4 : L * (1 / 2 - L⁻¹ / 2) ≤ L * (|C| * 1024 * (L⁻¹ / 2)) :=
    mul_le_mul_of_nonneg_left h3 hL0.le
  have h5 : L * (1 / 2 - L⁻¹ / 2) = L / 2 - 1 / 2 := by field_simp
  have h6 : L * (|C| * 1024 * (L⁻¹ / 2)) = 512 * |C| := by field_simp; ring
  rw [h5, h6] at h4
  linarith

end

end ArithmeticRigidity.PartII.LemmaRProof
