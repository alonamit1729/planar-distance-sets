module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Relative entropy from event probabilities on finite sets

* `Finset.sum_mul_sub_le_of_exp_tail` bounds a weighted mean using an exponential
  upper bound on the tail with an additive error.
* `InformationTheory.sum_mul_log_div_le_of_event_bound` turns a power bound on
  event probabilities into a bound on the mean log-likelihood ratio.
* `InformationTheory.sum_mul_log_mul_le_of_card_bound` specializes this to a
  uniform reference law.

We use an induction over finite sets to sum the tail between consecutive values.
This gives the integral bound without a discretization loss.
-/

public section

open Real Finset

variable {ι : Type*} {s : Finset ι} {w x : ι → ℝ} {C r ε L t : ℝ}

private lemma exp_tail_step (hC : 0 ≤ C) (hr : 0 < r) (a b : ℝ) :
    C * exp (-b * r) * (b - a) ≤
      C * exp (-a * r) / r - C * exp (-b * r) / r := by
  have h := mul_le_mul_of_nonneg_left (add_one_le_exp ((b - a) * r)) (exp_pos (-b * r)).le
  rw [← exp_add, show -b * r + (b - a) * r = -a * r by ring] at h
  rw [← sub_div, le_div_iff₀ hr]
  linarith only [mul_le_mul_of_nonneg_left h hC]

/-- A finite exponential tail estimate, allowing an additive error up to a known upper
bound `L`. The weights need not be normalized. Only thresholds strictly above `t` matter. -/
theorem Finset.sum_mul_sub_le_of_exp_tail (hw : ∀ i ∈ s, 0 ≤ w i)
    (hx : ∀ i ∈ s, x i ≤ L) (hC : 0 ≤ C) (hr : 0 < r) (hε : 0 ≤ ε) (ht : t ≤ L)
    (htail : ∀ u > t, (∑ i ∈ s with u ≤ x i, w i) ≤ C * exp (-u * r) + ε) :
    ∑ i ∈ s, w i * (x i - t) ≤ C * exp (-t * r) / r + ε * (L - t) := by
  classical
  induction s using Finset.strongInductionOn generalizing t with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · rw [sum_empty]
      exact add_nonneg (by positivity) (mul_nonneg hε (sub_nonneg.mpr ht))
    obtain ⟨i, hi, hmin⟩ := s.exists_min_image x hs
    have hrec (v : ℝ) (hv : t ≤ v) (hvL : v ≤ L) :=
      ih (s.erase i) (erase_ssubset hi)
        (fun j hj ↦ hw j (mem_of_mem_erase hj))
        (fun j hj ↦ hx j (mem_of_mem_erase hj)) hvL
        (fun u hu ↦ le_trans (sum_le_sum_of_subset_of_nonneg
          (filter_subset_filter _ (erase_subset i s))
          (fun j hj _ ↦ hw j (mem_filter.mp hj).1)) (htail u (hv.trans_lt hu)))
    rcases le_or_gt (x i) t with h | h
    · rw [← sum_erase_add _ _ hi]
      exact add_le_of_le_of_nonpos (hrec t le_rfl ht)
        (mul_nonpos_of_nonneg_of_nonpos (hw i hi) (sub_nonpos.mpr h))
    have htail' := htail (x i) h
    rw [filter_true_of_mem hmin] at htail'
    have hrest : (∑ j ∈ s, w j * (x j - x i)) ≤
        C * exp (-x i * r) / r + ε * (L - x i) := by
      rw [← sum_erase_add _ _ hi, sub_self, mul_zero, add_zero]
      exact hrec (x i) h.le (hx i hi)
    calc
      _ = (∑ j ∈ s, w j * (x j - x i)) + (∑ j ∈ s, w j) * (x i - t) := by
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun j _ ↦ by ring
      _ ≤ _ := by
        linarith only [hrest, mul_le_mul_of_nonneg_right htail' (sub_nonneg.mpr h.le),
          exp_tail_step hC hr t (x i)]

namespace InformationTheory

variable {p q : ι → ℝ}

/-- On a finite space the reference mass of the set where the log-likelihood
ratio is at least a positive threshold is at most the exponential of its negative.
No normalization of the reference weights is needed. -/
theorem sum_filter_log_div_le_exp_neg (hp : ∀ i ∈ s, 0 ≤ p i)
    (hp₁ : ∑ i ∈ s, p i = 1) (hq : ∀ i ∈ s, 0 ≤ q i) (ht : 0 < t) :
    (∑ i ∈ s with t ≤ log (p i / q i), q i) ≤ exp (-t) := by
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _), sum_mul]
  refine (sum_le_sum ?_).trans
    ((sum_le_sum_of_subset_of_nonneg (filter_subset _ s)
      (fun i hi _ ↦ hp i hi)).trans_eq hp₁)
  intro i hi
  obtain ⟨hi, h⟩ := mem_filter.mp hi
  rcases (hq i hi).eq_or_lt with hq₀ | hq₀
  · simpa [← hq₀] using hp i hi
  have hr : 0 < p i / q i := by
    refine lt_of_le_of_ne (div_nonneg (hp i hi) hq₀.le) ?_
    intro heq
    rw [← heq, log_zero] at h
    exact ht.not_ge h
  rw [mul_comm]
  exact (le_div_iff₀ hq₀).mp ((le_log_iff_exp_le hr).mp h)

/-- A power bound `p(E) ≤ C q(E)^r + ε` for every event bounds the mean
log-likelihood ratio. The additive error is charged only the upper bound `L`
on the log-likelihood ratio. The reference weights need not sum to one. -/
theorem sum_mul_log_div_le_of_event_bound (hp : ∀ i ∈ s, 0 ≤ p i)
    (hp₁ : ∑ i ∈ s, p i = 1) (hL : 0 ≤ L) (hcap : ∀ i ∈ s, p i ≤ exp L * q i)
    (hC : 1 ≤ C) (hr : 0 < r) (hε : 0 ≤ ε)
    (hevent : ∀ E ⊆ s, (∑ i ∈ E, p i) ≤ C * (∑ i ∈ E, q i) ^ r + ε) :
    (∑ i ∈ s, p i * log (p i / q i)) ≤ (log C + 1) / r + ε * L := by
  have hq (i : ι) (hi : i ∈ s) : 0 ≤ q i :=
    nonneg_of_mul_nonneg_right ((hp i hi).trans (hcap i hi)) (exp_pos _)
  have hC₀ := zero_lt_one.trans_le hC
  let t := log C / r
  have ht : 0 ≤ t := div_nonneg (log_nonneg hC) hr.le
  have hx (i : ι) (hi : i ∈ s) : log (p i / q i) ≤ L + t := by
    refine le_add_of_le_of_nonneg ?_ ht
    rcases (div_nonneg (hp i hi) (hq i hi)).eq_or_lt with h | h
    · rwa [← h, log_zero]
    have hq₀ : 0 < q i := (hq i hi).lt_of_ne fun hq₀ ↦ by
      rw [← hq₀, div_zero] at h
      exact lt_irrefl _ h
    exact (log_le_iff_le_exp h).mpr ((div_le_iff₀ hq₀).mpr (hcap i hi))
  have htail (u : ℝ) (hu : t < u) :
      (∑ i ∈ s with u ≤ log (p i / q i), p i) ≤ C * exp (-u * r) + ε := by
    rw [exp_mul]
    refine (hevent _ (filter_subset _ _)).trans ?_
    exact add_le_add_left (mul_le_mul_of_nonneg_left (rpow_le_rpow
      (sum_nonneg fun i hi ↦ hq i (mem_filter.mp hi).1)
      (sum_filter_log_div_le_exp_neg hp hp₁ hq (ht.trans_lt hu)) hr.le) hC₀.le) _
  have h := sum_mul_sub_le_of_exp_tail hp hx hC₀.le hr hε
    (le_add_of_nonneg_left hL) htail
  have hexp : C * exp (-t * r) = 1 := by
    rw [neg_mul, show t * r = log C from div_mul_cancel₀ _ hr.ne',
      exp_neg, exp_log hC₀, mul_inv_cancel₀ hC₀.ne']
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp₁, one_mul, hexp, add_sub_cancel_right] at h
  rw [add_div]
  exact (sub_le_iff_le_add.mp h).trans_eq (by unfold t; ring)

/-- Relative entropy with respect to a uniform reference law, estimated from
a bound on the probability of an event in terms of its relative cardinality.
The ambient size `N` can exceed the size of the support `s`. -/
theorem sum_mul_log_mul_le_of_card_bound {N : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hp₁ : ∑ i ∈ s, p i = 1) (hN : 1 ≤ N)
    (hC : 1 ≤ C) (hr : 0 < r) (hε : 0 ≤ ε)
    (hevent : ∀ E ⊆ s, (∑ i ∈ E, p i) ≤ C * ((E.card : ℝ) / N) ^ r + ε) :
    (∑ i ∈ s, p i * log (N * p i)) ≤ (log C + 1) / r + ε * log N := by
  have hN₀ := zero_lt_one.trans_le hN
  have hcap (i : ι) (hi : i ∈ s) : p i ≤ exp (log N) * N⁻¹ := by
    rw [exp_log hN₀, mul_inv_cancel₀ hN₀.ne']
    exact (single_le_sum hp hi).trans_eq hp₁
  have he (E : Finset ι) (hE : E ⊆ s) :
      (∑ i ∈ E, p i) ≤ C * (∑ _i ∈ E, N⁻¹) ^ r + ε := by
    rw [sum_const, nsmul_eq_mul, ← div_eq_mul_inv]
    exact hevent E hE
  simpa only [div_inv_eq_mul, mul_comm N] using
    sum_mul_log_div_le_of_event_bound (q := fun _ ↦ N⁻¹) hp hp₁ (log_nonneg hN)
      hcap hC hr hε he

end InformationTheory
