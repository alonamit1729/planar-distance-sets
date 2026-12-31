module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two orientations at a prime in Price §28

Each index denotes one pair of exchanged primes. The inputs are relative orders, so
different pairs with the same norm may have separate indices. The comparison identities
for these orders suffice for (28.4) and (28.5).
-/

@[expose] public noncomputable section
open Real Finset
namespace PriceEntropy

variable {ι : Type*} [Fintype ι]

/-- Exactly one agreement in a pair of relative orders. -/
def singleHit (p : ℤ × ℤ) : Prop :=
  (0 < p.1 ∧ p.2 = 0) ∨ (p.1 = 0 ∧ 0 < p.2)

instance (p : ℤ × ℤ) : Decidable (singleHit p) := by
  unfold singleHit
  infer_instance

/-- Number of indices with at least one hit. -/
def hitCount (p : ι → ℤ × ℤ) : ℕ :=
  (univ.filter fun i => 0 < (p i).1 ∨ 0 < (p i).2).card

/-- The segment weight before the line cutoff, with the double-hit exclusion
and the lower cutoff at `α = 99/200`. -/
def rawWeight (μ : ℝ) (p : ι → ℤ × ℤ) : ℝ :=
  if (∀ i, ¬ (0 < (p i).1 ∧ 0 < (p i).2)) ∧ (99/200:ℝ)*μ ≤ hitCount p
  then (1/2:ℝ) ^ hitCount p else 0

/-- Motion factor in (28.4), from one relative multiplier order per pair. -/
def markWeight (d : ι → ℤ) : ℝ :=
  (1/4:ℝ) ^ (univ.filter fun i => d i ≠ 0).card

/-- Product in (28.5) over the selected indices, with no restriction on other hits. -/
def sieveWeight (S : Finset ι) (p : ι → ℤ × ℤ) : ℝ :=
  ∏ i ∈ S, if singleHit (p i) then (1/4:ℝ) else 1

/-- The segment weight is nonnegative. -/
theorem rawWeight_nonneg (μ : ℝ) (p : ι → ℤ × ℤ) : 0 ≤ rawWeight μ p := by
  unfold rawWeight
  split
  · exact pow_nonneg (by norm_num) _
  · exact le_rfl

/-- Exponential upper bound from the lower cutoff on the hit count. -/
theorem rawWeight_le (μ : ℝ) (p : ι → ℤ × ℤ) :
    rawWeight μ p ≤ exp (-(99/200)*log 2*μ) := by
  unfold rawWeight
  split
  · next h =>
    have hh : (1/2:ℝ) = exp (-log 2) := by
      rw [exp_neg, exp_log (by norm_num : (0:ℝ) < 2), one_div]
    rw [hh, ← exp_nat_mul, exp_le_exp]
    exact (mul_le_mul_of_nonpos_right h.2 (neg_nonpos.mpr (log_nonneg (by norm_num)))).trans_eq
      (by ring)
  · exact (exp_pos _).le

/-- The factor of an arbitrary motion is nonnegative. -/
theorem markWeight_nonneg (d : ι → ℤ) : 0 ≤ markWeight d :=
  pow_nonneg (by norm_num) _

private theorem mark_partition {a b c e d r : ℤ}
    (hp : 0 ≤ a ∧ 0 ≤ b) (hq : 0 ≤ c ∧ 0 ≤ e) (he : a + b = c + e)
    (hd : d = c - a) (hr : r = c - b)
    (h₁ : ¬ (0 < a ∧ 0 < b)) (h₂ : ¬ (0 < c ∧ 0 < e)) :
    ((0 < a ∨ 0 < b) ↔ d ≠ 0 ∨ r ≠ 0) ∧ (d ≠ 0 → r = 0) := by
  omega

/-- Price (28.4). For positive segment weights, the two sets of marked
indices partition the common hit set. -/
theorem rawWeight_mul_eq (μ : ℝ) (p q : ι → ℤ × ℤ) (d r : ι → ℤ)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2) (hq : ∀ i, 0 ≤ (q i).1 ∧ 0 ≤ (q i).2)
    (he : ∀ i, (p i).1 + (p i).2 = (q i).1 + (q i).2)
    (hd : ∀ i, d i = (q i).1 - (p i).1) (hr : ∀ i, r i = (q i).1 - (p i).2)
    (hpw : 0 < rawWeight μ p) (hqw : 0 < rawWeight μ q) :
    rawWeight μ p * rawWeight μ q = markWeight d * markWeight r := by
  classical
  unfold rawWeight at hpw hqw ⊢
  split at hpw
  case isFalse => exact (lt_irrefl _ hpw).elim
  rename_i h₁
  split at hqw
  case isFalse => exact (lt_irrefl _ hqw).elim
  rename_i h₂
  have same : hitCount q = hitCount p := by
    unfold hitCount
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and]
    have hpi := hp i
    have hqi := hq i
    have hei := he i
    omega
  have part i := mark_partition (hp i) (hq i) (he i) (hd i) (hr i) (h₁.1 i) (h₂.1 i)
  have hcard : hitCount p = (univ.filter fun i => d i ≠ 0).card +
      (univ.filter fun i => r i ≠ 0).card := by
    rw [← card_union_of_disjoint]
    · unfold hitCount
      congr 1
      ext i
      simp only [mem_union, mem_filter, mem_univ, true_and, (part i).1]
    · exact disjoint_left.mpr fun i hi hj =>
        (mem_filter.mp hj).2 ((part i).2 (mem_filter.mp hi).2)
  rw [ite_eq_left h₁, ite_eq_left h₂, same, ← mul_pow, show (1/2:ℝ)*(1/2) = 1/4 by norm_num,
    hcard, pow_add]
  rfl

/-- The two motion factors bound the comparison product even if a segment
fails the hit cutoff or has a double hit. -/
theorem rawWeight_mul_le (μ : ℝ) (p q : ι → ℤ × ℤ) (d r : ι → ℤ)
    (hp : ∀ i, 0 ≤ (p i).1 ∧ 0 ≤ (p i).2) (hq : ∀ i, 0 ≤ (q i).1 ∧ 0 ≤ (q i).2)
    (he : ∀ i, (p i).1 + (p i).2 = (q i).1 + (q i).2)
    (hd : ∀ i, d i = (q i).1 - (p i).1) (hr : ∀ i, r i = (q i).1 - (p i).2) :
    rawWeight μ p * rawWeight μ q ≤ markWeight d * markWeight r := by
  have hz := mul_nonneg (markWeight_nonneg d) (markWeight_nonneg r)
  rcases (rawWeight_nonneg μ p).eq_or_lt with hpw | hpw
  · rwa [← hpw, zero_mul]
  rcases (rawWeight_nonneg μ q).eq_or_lt with hqw | hqw
  · rwa [← hqw, mul_zero]
  exact (rawWeight_mul_eq μ p q d r hp hq he hd hr hpw hqw).le

/-- Price (28.5). A single hit at an index unmarked in orientation `b`
forces a mark in the opposite orientation. Neither segment needs positive weight. -/
theorem markWeight_le_sieve (p q : ι → ℤ × ℤ) (d r : ι → ℤ)
    (hd : ∀ i, d i = (q i).1 - (p i).1) (hr : ∀ i, r i = (q i).1 - (p i).2)
    (b : Bool) (S : Finset ι) (hs : ∀ i ∈ S, (if b then r i else d i) = 0) :
    markWeight (if b then d else r) ≤ sieveWeight S p := by
  unfold markWeight sieveWeight
  rw [← prod_filter, prod_const]
  refine pow_le_pow_of_le_one (by norm_num) (by norm_num) (card_le_card ?_)
  intro i hi
  obtain ⟨hi, hit⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨mem_univ _, ?_⟩
  have hz := hs i hi
  unfold singleHit at hit
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, hd i, hr i] at hz ⊢ <;> omega

end PriceEntropy
