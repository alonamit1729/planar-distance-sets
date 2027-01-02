module

public import Erdos89.SieveBlocks

@[expose] public section

/-!
# Counting by the centered expansion

A single absolute moment sum for short nonempty supports controls the
error. If the input kernels are normalized equality tests, a bound for
the unscaled second moment gains the maximum reciprocal modulus.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

variable {ι X : Type*} {B : Finset ι} {z K : ι → X → ℝ} {w t : ι → ℝ}
    {c M L r C H δ : ℝ} {f : X → ℝ}

/-- The admissible supports, including the empty set if 0 ≤ L. -/
def short (B : Finset ι) (w : ι → ℝ) (L : ℝ) : Finset (Finset ι) :=
  B.powerset.filter fun s => ∑ i ∈ s, w i ≤ L

theorem mem_short {s : Finset ι} :
    s ∈ short B w L ↔ s ⊆ B ∧ ∑ i ∈ s, w i ≤ L := by simp [short]

def moments [DecidableEq ι] (B : Finset ι) (w : ι → ℝ) (L : ℝ) (z : ι → X → ℝ)
    (A : Finset X) :=
  ∑ s ∈ (short B w L).erase ∅, |∑ x ∈ A, term z s x|

theorem moments_nonneg [DecidableEq ι] (A : Finset X) : 0 ≤ moments B w L z A :=
  sum_nonneg fun _ _ => abs_nonneg _

theorem Poly.const_bound (p : Poly z w B L M c f) : |c| ≤ M := by
  obtain ⟨a,rfl,ha,_⟩ := p
  exact ha ∅ (empty_subset _)

theorem Poly.estimate [DecidableEq ι] (p : Poly z w B L M c f) (hl : 0 ≤ L)
    (A : Finset X) :
    |(∑ x ∈ A, f x) - c * A.card| ≤ M * moments B w L z A := by
  obtain ⟨a,h0,hm,hcost,he⟩ := p
  have h0' : (∅ : Finset ι) ∈ short B w L := mem_short.mpr ⟨empty_subset _,by simpa using hl⟩
  have htrunc : ∑ x ∈ A, f x =
      ∑ s ∈ short B w L, a s * ∑ x ∈ A, term z s x := by
    simp_rw [he]
    rw [sum_comm]
    simp only [← mul_sum]
    exact (sum_filter_of_ne (fun s hs h =>
      hcost s (mem_powerset.mp hs) (left_ne_zero_of_mul h))).symm
  rw [htrunc, ← sum_erase_add _ _ h0']
  simp only [h0,term_empty,sum_const,nsmul_eq_mul,mul_one,add_sub_cancel_right]
  apply (abs_sum_le_sum_abs ..).trans
  unfold moments
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hm s (mem_short.mp (mem_of_mem_erase hs)).1) (abs_nonneg _)

theorem Sieved.average [DecidableEq ι] (h : Sieved z w B L r)
    (hl : 0 ≤ L) (hr : 0 ≤ r) (hr' : r ≤ 1/8) (A : Finset X) :
    (A.card : ℝ) / 2 - 3 * moments B w L z A ≤ ∑ x ∈ A, pass B z x ∧
      ∑ x ∈ A, pass B z x ≤ 2 * A.card + 2 * moments B w L z A := by
  obtain ⟨u,e,a,b,ha,hu,he,h⟩ := h
  have eu := abs_le.mp (hu.estimate hl A)
  have ee := le_of_abs_le (he.estimate hl A)
  have hexp : Real.exp r ≤ 2 := by
    apply (Real.exp_bound_div_one_sub_of_interval hr (by linarith)).trans
    rw [div_le_iff₀ (by linarith)]
    linarith
  have herr : 2 * r * Real.exp r ≤ 1/2 := by
    nlinarith only [hr, hr',mul_le_mul_of_nonneg_left hexp hr]
  have hm : 0 ≤ moments B w L z A := moments_nonneg A
  have hn : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have hmu := mul_le_mul_of_nonneg_right hexp hm
  have hme := mul_le_mul_of_nonneg_right herr hm
  have hne := mul_le_mul_of_nonneg_right ((le_of_abs_le he.const_bound).trans herr) hn
  have hnu := mul_le_mul_of_nonneg_right ((le_of_abs_le hu.const_bound).trans hexp) hn
  constructor
  · have hlow : (∑ x ∈ A, u x) - ∑ x ∈ A, pass B z x ≤ ∑ x ∈ A, e x := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun x _ => (h x).2.2
    have hna := mul_le_mul_of_nonneg_right ha hn
    linarith only [eu.1,ee,hmu,hme,hne,hna,hlow,hm]
  · apply (sum_le_sum (s := A) (f := pass B z) (g := u) fun x _ => (h x).2.1).trans
    linarith only [eu.2,hmu,hnu]

/-- One cutoff works for every upper scale and every observation set. -/
theorem choose_cutoff (C : ℝ) :
    ∃ k : ℕ, 0 < k ∧ 2 * (Real.exp (5*C) * (1/2)^k) ≤ 1/8 := by
  have hp := Real.exp_pos (5*C)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one
    (show (0:ℝ) < 1 / (16 * Real.exp (5*C)) by positivity)
    (show (1:ℝ)/2 < 1 by norm_num)
  refine ⟨n+1,by omega,?_⟩
  rw [lt_div_iff₀ (by positivity)] at hn
  rw [pow_succ]
  linarith

/-- Quantitative conclusion using only a sum of absolute centered moments. -/
theorem sieve_average [DecidableEq ι] (ht : ∀ i, 0 ≤ t i)
    (hz : ∀ i ∈ B, ∀ x, z i x = 2 ∨ z i x = -2*t i)
    (hs : MassBound w t B C) (hh : 0 ≤ H) (hw : ∀ i ∈ B, 0 < w i ∧ w i ≤ H)
    {k : ℕ} (hk : 0 < k) (hk' : 2 * (Real.exp (5*C) * (1/2)^k) ≤ 1/8)
    (hl : 2 * ((k:ℝ)+1) * H ≤ L) (A : Finset X) :
    (A.card : ℝ) / 2 - 3 * moments B w L z A ≤ ∑ x ∈ A, pass B z x ∧
      ∑ x ∈ A, pass B z x ≤ 2 * A.card + 2 * moments B w L z A :=
  ((sieve_blocks ht hz hs hh hw hk).increase hl).average
    (le_trans (by positivity) hl) (by positivity) hk' A

/-- Removing the factors 2t_i costs only the largest one, since every
support here is nonempty. -/
theorem moments_scale [DecidableEq ι] (ht : ∀ i ∈ B, 0 ≤ 2*t i ∧ 2*t i ≤ δ)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (K : ι → X → ℝ) (A : Finset X) (w : ι → ℝ) (L : ℝ) :
    moments B w L (fun i x => 2*t i * K i x) A ≤
      δ * ∑ s ∈ short B w L, |∑ x ∈ A, term K s x| := by
  unfold moments
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (erase_subset ∅ _)
    (fun _ _ _ => mul_nonneg hd (abs_nonneg _)))
  refine sum_le_sum fun s hs => ?_
  obtain ⟨hs,hmem⟩ := mem_erase.mp hs
  have hsub := (mem_short.mp hmem).1
  have hp : 0 ≤ ∏ i ∈ s, 2*t i := prod_nonneg fun i hi => (ht i (hsub hi)).1
  have hq : (∏ i ∈ s, 2*t i) ≤ δ := by
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr hs
    calc
      _ ≤ ∏ i ∈ ({j} : Finset ι), 2*t i :=
        prod_le_prod_of_subset_of_le_one₀ (singleton_subset_iff.mpr hj)
          (fun i hi => (ht i (hsub hi)).1) (fun i hi _ => (ht i (hsub hi)).2.trans hd')
      _ ≤ _ := by rw [prod_singleton]; exact (ht j (hsub hj)).2
  have he (x : X) : term (fun i x => 2*t i * K i x) s x =
      (∏ i ∈ s, 2*t i) * term K s x := prod_mul_distrib
  simp_rw [he]
  rw [← mul_sum, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)

end Erdos89.Sieve
