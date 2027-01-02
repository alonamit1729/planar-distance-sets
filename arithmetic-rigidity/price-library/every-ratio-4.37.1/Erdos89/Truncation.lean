module

public import Erdos89.SievePoly

@[expose] public section

/-!
# Centered truncation on one block

We truncate the expansion of a product at sets of size strictly less
than k. A majorant for the omitted terms uses *only* the terms of size k
of a different product. This keeps the supports short regardless of the
number of primes in the block.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*}

/-- The partial expansion, with strict cutoff. -/
def truncSum (s : Finset ι) (k : ℕ) (a : ι → ℝ) :=
  ∑ u ∈ s.powerset, if u.card < k then ∏ i ∈ u, a i else 0

/-- The elementary symmetric function of degree k. -/
def layer (s : Finset ι) (k : ℕ) (a : ι → ℝ) :=
  ∑ u ∈ s.powersetCard k, ∏ i ∈ u, a i

theorem truncSum_insert [DecidableEq ι] {i : ι} {s : Finset ι}
    (hi : i ∉ s) (k : ℕ) (a : ι → ℝ) :
    truncSum (insert i s) (k+1) a =
      truncSum s (k+1) a + a i * truncSum s k a := by
  unfold truncSum
  rw [sum_powerset_insert hi,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun u hu => ?_)
  have h : i ∉ u := fun he => hi (mem_powerset.mp hu he)
  simp only [card_insert_of_notMem h,Nat.add_lt_add_iff_right,prod_insert h,mul_ite,mul_zero]

theorem layer_insert [DecidableEq ι] {i : ι} {s : Finset ι}
    (hi : i ∉ s) (k : ℕ) (a : ι → ℝ) :
    layer (insert i s) (k+1) a =
      layer s (k+1) a + a i * layer s k a := by
  simp only [layer,powersetCard_eq_filter,sum_filter]
  rw [sum_powerset_insert hi,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun u hu => ?_)
  have h : i ∉ u := fun he => hi (mem_powerset.mp hu he)
  simp only [card_insert_of_notMem h,Nat.add_right_cancel_iff,prod_insert h,mul_ite,mul_zero]

theorem layer_nonneg {s : Finset ι} {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) (k : ℕ) :
    0 ≤ layer s k a :=
  sum_nonneg fun _ hu => prod_nonneg fun i hi => ha i ((mem_powersetCard.mp hu).1 hi)

theorem layer_mul_const (s : Finset ι) (k : ℕ) (a : ι → ℝ) (c : ℝ) :
    layer s k (fun i => c * a i) = c^k * layer s k a := by
  unfold layer
  rw [mul_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hu).2]

/-- The proof is by separating the first factor taken after the cutoff.
No sign condition on the summands a is necessary. -/
theorem truncSum_error {s : Finset ι} {a b t : ι → ℝ}
    (ha : ∀ i ∈ s, |a i| ≤ b i) (ht : ∀ i ∈ s, 0 ≤ t i)
    (h : ∀ i ∈ s, |1+a i| ≤ 1+t i) (k : ℕ) :
    |(∏ i ∈ s, (1+a i)) - truncSum s k a| ≤
      (∏ i ∈ s, (1+t i)) * layer s k b := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    cases k
    · simp [truncSum,layer]
    · simp [truncSum,layer, powersetCard_eq_filter,sum_filter]
  | @insert i s hi ih =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp only [truncSum,layer,not_lt_zero,if_false,sum_const_zero,
        powersetCard_zero,sum_singleton,prod_empty,sub_zero,mul_one,Finset.abs_prod]
      exact prod_le_prod₀ (fun _ _ => abs_nonneg _) h
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    have ha' : ∀ j ∈ s, |a j| ≤ b j := fun j hj => ha j (mem_insert_of_mem hj)
    have ht' : ∀ j ∈ s, 0 ≤ t j := fun j hj => ht j (mem_insert_of_mem hj)
    have h' : ∀ j ∈ s, |1 + a j| ≤ 1 + t j := fun j hj => h j (mem_insert_of_mem hj)
    have hbi := ha i (mem_insert_self ..)
    have hti := ht i (mem_insert_self ..)
    have hpos : 0 ≤ ∏ j ∈ s, (1+t j) :=
      prod_nonneg fun j hj => add_nonneg zero_le_one (ht' j hj)
    have hbl : 0 ≤ layer s (k+1) b :=
      layer_nonneg (fun j hj => (abs_nonneg _).trans (ha' j hj)) _
    have hbk : 0 ≤ layer s k b :=
      layer_nonneg (fun j hj => (abs_nonneg _).trans (ha' j hj)) _
    rw [truncSum_insert hi,layer_insert hi,prod_insert hi,prod_insert hi,
      show (1 + a i) * (∏ j ∈ s, (1+a j)) -
          (truncSum s (k+1) a + a i * truncSum s k a) =
        ((∏ j ∈ s, (1+a j)) - truncSum s (k+1) a) +
          a i * ((∏ j ∈ s, (1+a j)) - truncSum s k a) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul]
    apply le_trans (add_le_add (ih ha' ht' h' (k+1))
      (mul_le_mul hbi (ih ha' ht' h' k) (abs_nonneg _) ((abs_nonneg _).trans hbi)))
    have hbi' := (abs_nonneg _).trans hbi
    rw [← mul_assoc (b i),mul_comm (b i) (∏ j ∈ s, (1+t j)),mul_assoc,← mul_add,
        mul_assoc]
    exact le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right hti)

/-- The factor at a coordinate is 0 on a hit and 1+t otherwise.
The product is the indicator divided by the model survival probability. -/
def pass (B : Finset ι) (z : ι → X → ℝ) (x : X) : ℝ :=
  ∏ i ∈ B, (1 + (-1/2 : ℝ) * z i x)

def partialPass (B : Finset ι) (k : ℕ) (z : ι → X → ℝ) (x : X) :=
  truncSum B k (fun i => (-1/2 : ℝ) * z i x)

def excess (B : Finset ι) (k : ℕ) (t : ι → ℝ) (C : ℝ) (z : ι → X → ℝ) (x : X) :=
  (Real.exp C * (1/2)^k) * layer B k (fun i => z i x + 4*t i)

theorem block_error {B : Finset ι} {t : ι → ℝ} {C : ℝ} {z : ι → X → ℝ}
    (ht : ∀ i, 0 ≤ t i) (hz : ∀ i ∈ B, ∀ x, z i x = 2 ∨ z i x = -2*t i)
    (hs : ∑ i ∈ B, t i ≤ C) (k : ℕ) (x : X) :
    |pass B z x - partialPass B k z x| ≤ excess B k t C z x := by
  let b := fun i => 1/2 * (z i x + 4*t i)
  have ha : ∀ i ∈ B, |(-1/2 : ℝ) * z i x| ≤ b i := by
    intro i hi
    unfold b
    rcases hz i hi x with e|e <;> rw [abs_le, e] <;> constructor <;> linarith [ht i]
  have h : ∀ i ∈ B, |1 + (-1/2 : ℝ) * z i x| ≤ 1 + t i := by
    intro i hi
    rcases hz i hi x with e|e <;> rw [abs_le, e] <;> constructor <;> linarith [ht i]
  apply (truncSum_error ha (fun i _ => ht i) h k).trans
  have h₁ := (Real.prod_one_add_le_exp_sum B ht).trans (Real.exp_le_exp.mpr hs)
  have h₂ := layer_nonneg (s := B) (a := b)
    (fun i hi => (abs_nonneg _).trans (ha i hi)) k
  apply (mul_le_mul_of_nonneg_right h₁ h₂).trans
  unfold b excess
  rw [layer_mul_const, mul_assoc]

end Erdos89.Sieve
