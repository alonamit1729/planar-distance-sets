module

public import Reusable.InformationTheory.FiniteMutualInfo

/-!
# Relative entropy of a partition and its conditional laws

Given a law on a finite set, each fibre of an observable sits in an ambient
set of a prescribed size. Compare the marginal with a multiple of these sizes
and the conditional laws with uniform reference laws on the ambient sets.
Their relative entropies add exactly, including for empty and null fibres.
A collision bound controls the joint cost and the marginal reference mass
gives a lower bound on the marginal cost.
-/

public section

open Real Finset

namespace InformationTheory

variable {ι κ : Type*} {s : Finset ι} {p q : ι → ℝ} {B C D : ℝ}

/-- Gibbs' lower bound for a finite reference measure of mass at most `D`.
Zero reference weights are allowed off the support of the given probability. -/
theorem neg_log_le_sum_mul_log_div (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hD : 0 < D) (hsum : ∑ i ∈ s, q i ≤ D)
    (hac : ∀ i ∈ s, 0 < p i → 0 < q i) :
    -log D ≤ ∑ i ∈ s, p i * log (p i / q i) := by
  have hnorm : ∑ i ∈ s, q i / D ≤ 1 := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact (mul_le_mul_of_nonneg_right hsum (inv_pos.mpr hD).le).trans_eq (mul_inv_cancel₀ hD.ne')
  have h := sum_mul_log_div_nonneg (q := fun i => q i / D) hp hp₁
    (fun i hi => div_nonneg (hq i hi) hD.le) hnorm
    (fun i hi hpi => div_pos (hac i hi hpi) hD)
  rw [neg_le_iff_add_nonneg]
  refine h.trans_eq ?_
  conv_rhs => rhs; rw [← one_mul (log D), ← hp₁, sum_mul]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rcases (hp i hi).eq_or_lt with h₀ | h₀
  · simp [← h₀]
  have hiq := hac i hi h₀
  rw [log_div h₀.ne' (div_pos hiq hD).ne', log_div hiq.ne' hD.ne', log_div h₀.ne' hiq.ne']
  ring

/-- A collision upper bound controls the entropy deficit against uniform weight `1/B`.
This follows by using the squared atom weights as a reference measure. -/
theorem sum_mul_log_mul_le_of_collision (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hB : 0 < B) (hC : 0 < C) (hsq : ∑ i ∈ s, p i ^ 2 ≤ C / B) :
    ∑ i ∈ s, p i * log (B * p i) ≤ log C := by
  have h := neg_log_le_sum_mul_log_div (q := fun i => p i ^ 2 * B) hp hp₁
    (fun i _ => mul_nonneg (sq_nonneg _) hB.le) hC
    (by rw [← sum_mul]; exact (le_div_iff₀ hB).mp hsq)
    (fun i _ hi => mul_pos (pow_pos hi _) hB)
  rw [← neg_le_neg_iff, ← sum_neg_distrib]
  refine h.trans_eq ?_
  refine sum_congr rfl fun i hi => ?_
  rcases (hp i hi).eq_or_lt with h₀ | h₀
  · simp [← h₀]
  rw [log_div h₀.ne' (mul_pos (pow_pos h₀ _) hB).ne', log_mul (pow_pos h₀ _).ne' hB.ne',
    log_mul hB.ne' h₀.ne', log_pow]
  push_cast
  ring

private lemma pos_of_sum_pos_of_support_card_le {W : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hc : ((s.filter fun i => 0 < p i).card : ℝ) ≤ W) (hm : 0 < ∑ i ∈ s, p i) :
    0 < W := by
  have hn : (s.filter fun i => 0 < p i).Nonempty := by
    by_contra h
    apply hm.ne'
    apply sum_eq_zero
    intro i hi
    exact le_antisymm (not_lt.mp fun hpi => h ⟨i, mem_filter.mpr ⟨hi, hpi⟩⟩) (hp i hi)
  exact lt_of_lt_of_le (by exact_mod_cast card_pos.mpr hn) hc

private lemma conditional_nonneg {W : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hc : ((s.filter fun i => 0 < p i).card : ℝ) ≤ W) :
    let m := ∑ i ∈ s, p i
    0 ≤ m * ∑ i ∈ s, (p i / m) * log ((p i / m) / W⁻¹) := by
  intro m
  rcases (show 0 ≤ m from sum_nonneg hp).eq_or_lt with hm | hm
  · simp [← hm]
  have hw := pos_of_sum_pos_of_support_card_le hp hc hm
  apply mul_nonneg hm.le
  rw [← sum_filter_of_ne (p := fun i => 0 < p i) (by
    intro i hi hh
    exact (hp i hi).lt_of_ne fun h => hh (by simp [← h]))]
  apply sum_mul_log_div_nonneg (q := fun _ => W⁻¹)
  · exact fun i hi => div_nonneg (hp i (mem_filter.mp hi).1) hm.le
  · simp only [div_eq_mul_inv, ← sum_mul]
    rw [sum_filter_of_ne (fun i hi h => (hp i hi).lt_of_ne (Ne.symm h))]
    exact mul_inv_cancel₀ hm.ne'
  · exact fun _ _ => (inv_pos.mpr hw).le
  · rw [sum_const, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hc (inv_pos.mpr hw).le).trans_eq (mul_inv_cancel₀ hw.ne')
  · exact fun _ _ _ => inv_pos.mpr hw

private lemma conditional_chain {W : ℝ} (hp : ∀ i ∈ s, 0 ≤ p i)
    (hc : ((s.filter fun i => 0 < p i).card : ℝ) ≤ W) (hB : 0 < B) :
    let m := ∑ i ∈ s, p i
    m * log (m / (W / B)) + m * (∑ i ∈ s, (p i / m) * log ((p i / m) / W⁻¹)) =
      ∑ i ∈ s, p i * log (B * p i) := by
  intro m
  rw [show m * log (m / (W / B)) = ∑ i ∈ s, p i * log (m / (W / B)) from sum_mul ..,
    mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  rcases (hp i hi).eq_or_lt with h₀ | h₀
  · simp [← h₀]
  have hm : 0 < m := h₀.trans_le (single_le_sum hp hi)
  have hw := pos_of_sum_pos_of_support_card_le hp hc hm
  rw [← mul_assoc m, mul_div_cancel₀ _ hm.ne', log_div hm.ne' (div_pos hw hB).ne',
    log_div hw.ne' hB.ne', log_div (div_pos h₀ hm).ne' (inv_pos.mpr hw).ne',
    log_div h₀.ne' hm.ne', log_inv, log_mul hB.ne' h₀.ne']
  ring

variable [DecidableEq κ] {t : Finset κ} {f : ι → κ} {w : κ → ℝ}

/-- Relative entropy splits into a marginal term (against weights `w j / B`) and
a mean conditional term (against weights `1 / w j` on the fibre). Only the
positive atoms in a fibre count toward the capacity `w j`, which can be zero
on null fibres. All terms on a null fibre vanish. -/
theorem fiber_entropy_chain (hp : ∀ i ∈ s, 0 ≤ p i) (hf : ∀ i ∈ s, f i ∈ t) (hB : 0 < B)
    (hcard : ∀ j ∈ t, ((s.filter fun i => f i = j ∧ 0 < p i).card : ℝ) ≤ w j) :
    let m := fun j => ∑ i ∈ s with f i = j, p i
    (∑ j ∈ t, m j * log (m j / (w j / B))) +
      (∑ j ∈ t, m j * ∑ i ∈ s with f i = j, (p i / m j) * log ((p i / m j) / (w j)⁻¹)) =
      ∑ i ∈ s, p i * log (B * p i) := by
  intro m
  rw [← sum_add_distrib, ← sum_fiberwise_of_maps_to hf (fun i => p i * log (B * p i))]
  refine sum_congr rfl fun j hj => ?_
  exact conditional_chain (s := s.filter fun i => f i = j)
    (fun i hi => hp i (mem_filter.mp hi).1) (by rw [filter_filter]; exact hcard j hj) hB

/-- Collision and capacity bounds control both the relative entropy of an
observable and the expected conditional relative entropy along its fibres.
The capacities `w j` may exceed the numbers of positive atoms, as when each
conditional law is supported on a subset of an ambient uniform space. -/
theorem fiber_entropy_bounds (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, f i ∈ t) (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hcard : ∀ j ∈ t, ((s.filter fun i => f i = j ∧ 0 < p i).card : ℝ) ≤ w j)
    (hsum : ∑ j ∈ t, w j ≤ D * B) (hsq : ∑ i ∈ s, p i ^ 2 ≤ C / B) :
    let m := fun j => ∑ i ∈ s with f i = j, p i
    let marginal := ∑ j ∈ t, m j * log (m j / (w j / B))
    let cond := ∑ j ∈ t, m j * ∑ i ∈ s with f i = j, (p i / m j) * log ((p i / m j) / (w j)⁻¹)
    (-log D) ≤ marginal ∧ marginal ≤ log C ∧
      0 ≤ cond ∧ cond ≤ log C + log D ∧ marginal + cond ≤ log C := by
  intro m marginal cond
  have ha : marginal + cond ≤ log C :=
    (fiber_entropy_chain hp hf hB hcard).trans_le (sum_mul_log_mul_le_of_collision hp hp₁ hB hC hsq)
  have hm : -log D ≤ marginal := by
    apply neg_log_le_sum_mul_log_div (p := m) (q := fun j => w j / B) _ _ _ hD
    · simp only [div_eq_mul_inv, ← sum_mul]
      exact (mul_le_mul_of_nonneg_right hsum (inv_pos.mpr hB).le).trans_eq
        (mul_inv_cancel_right₀ hB.ne' D)
    · intro j hj hpos
      apply div_pos _ hB
      apply pos_of_sum_pos_of_support_card_le (s := s.filter fun i => f i = j)
        (fun i hi => hp i (mem_filter.mp hi).1) _ hpos
      rw [filter_filter]
      exact hcard j hj
    · exact fun j _ => sum_nonneg fun i hi => hp i (mem_filter.mp hi).1
    · exact (sum_fiberwise_of_maps_to hf p).trans hp₁
    · exact fun j hj => div_nonneg ((Nat.cast_nonneg _).trans (hcard j hj)) hB.le
  have hc : 0 ≤ cond := by
    apply sum_nonneg
    intro j hj
    exact conditional_nonneg (s := s.filter fun i => f i = j)
      (fun i hi => hp i (mem_filter.mp hi).1) (by rw [filter_filter]; exact hcard j hj)
  exact ⟨hm, (le_add_of_nonneg_right hc).trans ha, hc, by linarith only [hm, ha], ha⟩

variable {α : Type*} [DecidableEq α]

private lemma pushforward_sum {z : ι → α} {T : Finset α}
    (hp : ∀ i ∈ s, 0 ≤ p i)
    (hz : ∀ i ∈ s, 0 < p i → z i ∈ T)
    (hinj : ∀ i ∈ s, 0 < p i → ∀ j ∈ s, 0 < p j → z i = z j → i = j)
    {φ : ℝ → ℝ} (hφ : φ 0 = 0) :
    (∑ a ∈ T, φ (∑ i ∈ s with z i = a, p i)) = ∑ i ∈ s, φ (p i) := by
  rw [← sum_filter_of_ne (s := s) (f := fun i => φ (p i)) (p := fun i => 0 < p i) (by
    intro i hi hi'
    exact (hp i hi).lt_of_ne fun h => hi' (h ▸ hφ))]
  symm
  refine sum_of_injOn z ?_ ?_ ?_ ?_
  · intro i hi j hj eq
    exact hinj i (mem_filter.mp hi).1 (mem_filter.mp hi).2 j
      (mem_filter.mp hj).1 (mem_filter.mp hj).2 eq
  · exact fun i hi => hz i (mem_filter.mp hi).1 (mem_filter.mp hi).2
  · intro a _ hnot
    rw [sum_eq_zero, hφ]
    intro i hi
    obtain ⟨his, hia⟩ := mem_filter.mp hi
    exact le_antisymm (not_lt.mp fun hpi => hnot ⟨i, mem_filter.mpr ⟨his, hpi⟩, hia⟩)
      (hp i his)
  · intro i hi
    obtain ⟨his, hpi⟩ := mem_filter.mp hi
    rw [sum_eq_single_of_mem (s := s.filter fun j => z j = z i) i (mem_filter.mpr ⟨his, rfl⟩)]
    intro j hj hne
    obtain ⟨hjs, hji⟩ := mem_filter.mp hj
    exact le_antisymm (not_lt.mp fun hpj => hne (hinj j hjs hpj i his hpi hji)) (hp j hjs)

/-- Suppose an observable and a pair of labels jointly distinguish all positive
atoms. Given the observable, both labels live in the same known finite set.
The conditional joint laws on the full squares are normalized on all positive
fibres. Their mean divergence from the product of the two uniform laws and the
marginal cost obey the same collision bounds, even with forbidden pairs. -/
theorem paired_fiber_entropy_bounds {z : ι → α × α} {S : κ → Finset α}
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hf : ∀ i ∈ s, f i ∈ t)
    (hz : ∀ i ∈ s, 0 < p i → z i ∈ S (f i) ×ˢ S (f i))
    (hinj : ∀ i ∈ s, 0 < p i → ∀ j ∈ s, 0 < p j → f i = f j → z i = z j → i = j)
    (hB : 0 < B) (hC : 0 < C) (hD : 0 < D)
    (hsum : ∑ j ∈ t, ((S j).card : ℝ) ^ 2 ≤ D * B)
    (hsq : ∑ i ∈ s, p i ^ 2 ≤ C / B) :
    let m := fun j => ∑ i ∈ s with f i = j, p i
    let law := fun j a => (∑ i ∈ s with f i = j ∧ z i = a, p i) / m j
    let marginal := ∑ j ∈ t, m j * log (m j / (((S j).card : ℝ) ^ 2 / B))
    let cond := ∑ j ∈ t, m j * ∑ a ∈ S j ×ˢ S j,
      law j a * log (law j a / (((S j).card : ℝ)⁻¹ * ((S j).card : ℝ)⁻¹))
    (∀ j ∈ t, 0 < m j → ∑ a ∈ S j ×ˢ S j, law j a = 1) ∧
      -log D ≤ marginal ∧ marginal ≤ log C ∧
      0 ≤ cond ∧ cond ≤ log C + log D ∧ marginal + cond ≤ log C := by
  intro m law marginal cond
  have hcard (j) (_ : j ∈ t) : ((s.filter fun i => f i = j ∧ 0 < p i).card : ℝ)
      ≤ ((S j).card : ℝ) ^ 2 := by
    have h : (s.filter fun i => f i = j ∧ 0 < p i).card ≤ (S j ×ˢ S j).card := by
      apply card_le_card_of_injOn z
      · intro i hi
        obtain ⟨hi', he, hpi⟩ := mem_filter.mp hi
        exact he ▸ hz i hi' hpi
      · intro i hi l hl eq
        obtain ⟨hi', hi'', hpi⟩ := mem_filter.mp hi
        obtain ⟨hl', hl'', hpl⟩ := mem_filter.mp hl
        exact hinj i hi' hpi l hl' hpl (hi''.trans hl''.symm) eq
    rw [card_product, ← sq] at h
    exact_mod_cast h
  have hpush (j) (φ : ℝ → ℝ) (hφ : φ 0 = 0) :
      (∑ a ∈ S j ×ˢ S j, φ (law j a)) = ∑ i ∈ s with f i = j, φ (p i / m j) := by
    have h := pushforward_sum (s := s.filter fun i => f i = j)
      (z := z) (T := S j ×ˢ S j) (φ := fun x => φ (x / m j))
      (fun i hi => hp i (mem_filter.mp hi).1)
      (fun i hi hpi => (mem_filter.mp hi).2 ▸ hz i (mem_filter.mp hi).1 hpi)
      (fun i hi hpi l hl hpl => hinj i (mem_filter.mp hi).1 hpi l (mem_filter.mp hl).1 hpl
        ((mem_filter.mp hi).2.trans (mem_filter.mp hl).2.symm))
      (by rw [zero_div, hφ])
    simpa only [filter_filter, law] using h
  constructor
  · intro j _ hj
    rw [hpush j (fun x => x) rfl]
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ hj.ne'
  · have heq : cond = ∑ j ∈ t, m j * ∑ i ∈ s with f i = j,
        (p i / m j) * log ((p i / m j) / (((S j).card : ℝ) ^ 2)⁻¹) := by
      refine sum_congr rfl fun j _ => congrArg (m j * ·) ?_
      rw [sq, mul_inv]
      exact hpush j (fun x => x * log (x / (((S j).card : ℝ)⁻¹ * ((S j).card : ℝ)⁻¹)))
        (by rw [zero_mul])
    rw [heq]
    exact fiber_entropy_bounds hp hp₁ hf hB hC hD hcard hsum hsq

end InformationTheory
