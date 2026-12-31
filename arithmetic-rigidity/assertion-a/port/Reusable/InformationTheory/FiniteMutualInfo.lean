module

public import Reusable.InformationTheory.CollisionEntropy

/-!
# Mutual information on a finite set

The mutual information of a finite joint law is bounded by its relative entropy
with respect to any product probability with positive weights. Combining the
uniform case with a preimage estimate gives an information bound for a pair
of observables of a finite law. All sums allow zero-probability atoms.
-/

@[expose] public section

open Finset Real

namespace InformationTheory

variable {ι κ Ω : Type*}

/-- Gibbs' inequality for a probability and a subprobability on a finite set.
The support condition allows zero reference weights away from the support. -/
theorem sum_mul_log_div_nonneg {s : Finset ι} {p q : ι → ℝ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hq₁ : ∑ i ∈ s, q i ≤ 1)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    0 ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  calc
    0 ≤ ∑ i ∈ s, (p i - q i) := by
      rw [sum_sub_distrib, hp₁]
      exact sub_nonneg.mpr hq₁
    _ ≤ _ := by
      refine sum_le_sum fun i hi ↦ ?_
      rcases (hp i hi).eq_or_lt with h | h
      · simpa [← h] using hq i hi
      have he := one_sub_inv_le_log_of_pos (div_pos h (hac i hi h))
      simpa only [mul_sub, mul_one, inv_div, mul_div_cancel₀ _ h.ne'] using
        mul_le_mul_of_nonneg_left he h.le

/-- Relative entropy of an image law, written as an expectation on the original
space, is nonnegative for a positive reference subprobability. -/
theorem sum_mul_log_fiber_div_nonneg [DecidableEq κ] {s : Finset ι} {p : ι → ℝ}
    {t : Finset κ} {q : κ → ℝ} {f : ι → κ}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1) (hf : ∀ i ∈ s, f i ∈ t)
    (hq : ∀ j ∈ t, 0 < q j) (hq₁ : ∑ j ∈ t, q j ≤ 1) :
    0 ≤ ∑ i ∈ s, p i * log ((∑ k ∈ s with f k = f i, p k) / q (f i)) := by
  rw [← sum_fiberwise_of_maps_to hf]
  refine (sum_mul_log_div_nonneg
    (fun j _ ↦ sum_nonneg fun k hk ↦ hp k (mem_filter.mp hk).1)
    ((sum_fiberwise_of_maps_to hf p).trans hp₁)
    (fun j hj ↦ (hq j hj).le) hq₁ (fun j hj _ ↦ hq j hj)).trans_eq ?_
  refine sum_congr rfl fun j _ ↦ ?_
  rw [sum_mul]
  exact sum_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2]

variable [DecidableEq ι] [DecidableEq κ] {s : Finset (ι × κ)} {p : ι × κ → ℝ}
  {u : Finset ι} {v : Finset κ}

/-- Mutual information of the two coordinates of a finite joint law, in nats.
Zero atoms contribute zero even when one marginal vanishes. -/
noncomputable def finsetMutualInfo (s : Finset (ι × κ)) (p : ι × κ → ℝ) : ℝ :=
  ∑ a ∈ s, p a * log (p a /
    ((∑ b ∈ s with b.1 = a.1, p b) * (∑ b ∈ s with b.2 = a.2, p b)))

/-- The mutual information is at most the relative entropy with respect to any
product of two positive subprobabilities on the coordinate spaces. -/
theorem finsetMutualInfo_le_sum_mul_log_div {q : ι → ℝ} {w : κ → ℝ}
    (hp : ∀ a ∈ s, 0 ≤ p a) (hp₁ : ∑ a ∈ s, p a = 1) (hs : s ⊆ u ×ˢ v)
    (hq : ∀ i ∈ u, 0 < q i) (hq₁ : ∑ i ∈ u, q i ≤ 1)
    (hw : ∀ j ∈ v, 0 < w j) (hw₁ : ∑ j ∈ v, w j ≤ 1) :
    finsetMutualInfo s p ≤ ∑ a ∈ s, p a * log (p a / (q a.1 * w a.2)) := by
  have hf (a : ι × κ) (ha : a ∈ s) : a.1 ∈ u := (mem_product.mp (hs ha)).1
  have hg (a : ι × κ) (ha : a ∈ s) : a.2 ∈ v := (mem_product.mp (hs ha)).2
  have h₁ := sum_mul_log_fiber_div_nonneg hp hp₁ hf hq hq₁
  have h₂ := sum_mul_log_fiber_div_nonneg hp hp₁ hg hw hw₁
  refine (le_add_of_nonneg_right (add_nonneg h₁ h₂)).trans_eq ?_
  rw [finsetMutualInfo, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun a ha ↦ ?_
  rcases (hp a ha).eq_or_lt with h | h
  · simp [← h]
  have h₁' : 0 < ∑ b ∈ s with b.1 = a.1, p b :=
    h.trans_le (single_le_sum (fun b hb ↦ hp b (mem_filter.mp hb).1)
      (mem_filter.mpr ⟨ha, rfl⟩))
  have h₂' : 0 < ∑ b ∈ s with b.2 = a.2, p b :=
    h.trans_le (single_le_sum (fun b hb ↦ hp b (mem_filter.mp hb).1)
      (mem_filter.mpr ⟨ha, rfl⟩))
  have hq' := hq _ (hf a ha)
  have hw' := hw _ (hg a ha)
  rw [log_div h.ne' (mul_pos h₁' h₂').ne', log_mul h₁'.ne' h₂'.ne',
    log_div h₁'.ne' hq'.ne', log_div h₂'.ne' hw'.ne', log_div h.ne' (mul_pos hq' hw').ne',
    log_mul hq'.ne' hw'.ne']
  ring

/-- The uniform product law bounds mutual information by the entropy deficit
of the joint law in its ambient rectangle. The support can be any subset. -/
theorem finsetMutualInfo_le_sum_mul_log_mul
    (hp : ∀ a ∈ s, 0 ≤ p a) (hp₁ : ∑ a ∈ s, p a = 1) (hs : s ⊆ u ×ˢ v) :
    finsetMutualInfo s p ≤ ∑ a ∈ s, p a * log (((u ×ˢ v).card : ℝ) * p a) := by
  have hs' : s.Nonempty := by
    by_contra! h
    simp [h] at hp₁
  obtain ⟨a, ha⟩ := hs'
  obtain ⟨hu, hv⟩ := mem_product.mp (hs ha)
  have hu₀ : 0 < (u.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, hu⟩
  have hv₀ : 0 < (v.card : ℝ) := by exact_mod_cast card_pos.mpr ⟨_, hv⟩
  have h := finsetMutualInfo_le_sum_mul_log_div (q := fun _ ↦ (u.card : ℝ)⁻¹)
    (w := fun _ ↦ (v.card : ℝ)⁻¹) hp hp₁ hs
    (fun _ _ ↦ inv_pos.mpr hu₀) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hu₀.ne'])
    (fun _ _ ↦ inv_pos.mpr hv₀) (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ hv₀.ne'])
  simpa only [card_product, Nat.cast_mul, ← mul_inv, div_inv_eq_mul,
    mul_comm ((u.card : ℝ) * (v.card : ℝ))] using h

/-- A bound on collisions and preimage sizes controls the mutual information
between the coordinates of a finite-valued observable. The ambient rectangle
may strictly contain the support of the joint law. -/
theorem finsetMutualInfo_le_of_card_preimage_le
    {S : Finset Ω} {P : Ω → ℝ} {f : Ω → ι × κ} {B C D r ε : ℝ}
    (hP : ∀ i ∈ S, 0 ≤ P i) (hP₁ : ∑ i ∈ S, P i = 1)
    (hf : ∀ i ∈ S, f i ∈ s) (hs : s ⊆ u ×ˢ v)
    (hB : 0 < B) (hCD : 1 ≤ C * D) (hr : 0 < r) (hε : 0 ≤ ε)
    (hsq : ∑ i ∈ S, P i ^ 2 ≤ C / B)
    (hcard : ∀ E ⊆ s, ((S.filter fun i ↦ f i ∈ E).card : ℝ) ≤
      D * B * (((E.card : ℝ) / (u ×ˢ v).card) ^ (2 * r) + ε)) :
    finsetMutualInfo s (fun a ↦ ∑ i ∈ S with f i = a, P i) ≤
      (log (C * D) / 2 + 1) / r + √(C * D) * √ε * log (u ×ˢ v).card := by
  have hS : S.Nonempty := by
    by_contra! h
    simp [h] at hP₁
  obtain ⟨i, hi⟩ := hS
  have hN : 1 ≤ ((u ×ˢ v).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨_, hs (hf i hi)⟩
  exact (finsetMutualInfo_le_sum_mul_log_mul
    (fun a _ ↦ sum_nonneg fun i hi ↦ hP i (mem_filter.mp hi).1)
    ((sum_fiberwise_of_maps_to hf P).trans hP₁) hs).trans
    (sum_fiberwise_mul_log_le_of_card_preimage_le hP hP₁ hf hB hN hCD hr hε hsq hcard)

end InformationTheory
