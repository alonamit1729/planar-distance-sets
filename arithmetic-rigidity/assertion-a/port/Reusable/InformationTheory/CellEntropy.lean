module

public import Reusable.InformationTheory.RefiningEntropy
import Reusable.InformationTheory.ConditionalKL
import Mathlib.Tactic.Ring

/-!
# Lower bounds on the entropy of a statistic from reference cell masses

Compare the input law to a nonnegative reference weighted by the observed
cell probabilities. Its total mass is at most the maximal reference cell
mass. Gibbs' inequality then gives the entropy bound directly. In particular
no term involves the logarithm of a reference cell mass at an empty cell.
-/

public section

open Finset Real

namespace InformationTheory

variable {α β γ : Type*} {s : Finset α} {p q : α → ℝ} {M : ℝ}

/-- A statistic has entropy at least the min-entropy of its reference
law minus the original relative entropy. Only a bound on each fibre of
the reference measure is needed. The reference need not be normalized. -/
theorem neg_log_sub_kl_le_finsetLabelEntropy [DecidableEq β]
    (f : α → β) (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hq : ∀ i ∈ s, 0 ≤ q i) (hac : ∀ i ∈ s, 0 < p i → 0 < q i)
    (hM : 0 < M) (hmax : ∀ j ∈ s, ∑ i ∈ s with f i = f j, q i ≤ M) :
    -log M - ∑ i ∈ s, p i * log (p i / q i) ≤ finsetLabelEntropy s p f := by
  let m := fun y => ∑ j ∈ s with f j = y, p j
  have hm (y) : 0 ≤ m y := sum_nonneg fun j h => hp j (mem_filter.mp h).1
  have hm' (i) (hi : i ∈ s) (h : 0 < p i) : 0 < m (f i) :=
    h.trans_le (single_le_sum (fun j hj => hp j (mem_filter.mp hj).1)
      (mem_filter.mpr ⟨hi,rfl⟩))
  have hb : ∑ i ∈ s, q i * m (f i) ≤ M := by
    calc
      _ = ∑ i ∈ s, ∑ j ∈ s, if f j = f i then q i * p j else 0 := by
        simp only [m, sum_filter, mul_sum, mul_ite, mul_zero]
      _ = ∑ j ∈ s, (∑ i ∈ s with f i = f j, q i) * p j := by
        rw [sum_comm]
        simp only [sum_filter, sum_mul, ite_mul, zero_mul, eq_comm]
      _ ≤ ∑ j ∈ s, M * p j := sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_right (hmax j hj) (hp j hj)
      _ = M := by rw [← mul_sum, hp₁, mul_one]
  have h := neg_log_le_sum_mul_log_div (q := fun i => q i * m (f i)) hp hp₁
    (fun i hi => mul_nonneg (hq i hi) (hm _)) hM hb
    (fun i hi h => mul_pos (hac i hi h) (hm' i hi h))
  rw [finsetLabelEntropy, sub_le_iff_le_add, ← sum_neg_distrib, ← sum_add_distrib]
  refine h.trans_eq (sum_congr rfl fun i hi => ?_)
  rcases (hp i hi).eq_or_lt with h | h
  · simp [← h]
  have hq' := hac i hi h
  have hpos := hm' i hi h
  change _ = -(p i * log (m (f i))) + p i * log (p i / q i)
  rw [log_div h.ne' (mul_pos hq' hpos).ne', log_mul hq'.ne' hpos.ne', log_div h.ne' hq'.ne']
  ring

/-- Evaluating a composite statistic is equivalent to first aggregating
the weights on the intermediate labels. Only the labels of positive atoms
need occur in `t`. -/
theorem finsetLabelEntropy_comp_eq [DecidableEq β] [DecidableEq γ] {t : Finset β}
    (f : α → β) (g : β → γ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hf : ∀ i ∈ s, 0 < p i → f i ∈ t) :
    finsetLabelEntropy s p (g ∘ f) =
      finsetLabelEntropy t (fun y => ∑ i ∈ s with f i = y, p i) g := by
  simp only [finsetLabelEntropy, Function.comp_apply, sum_label_mass_filter hp hf g]
  exact congrArg Neg.neg (sum_label_mass_mul hp hf
    (fun y => log (∑ i ∈ s with g (f i) = g y, p i))).symm

/-- Suppose every cell has mass at most `M` for one uniform point.
The entropy of the two cell labels of an arbitrary random pair is at least
`-2 log M` minus the relative entropy of the point pair with respect to two
independent uniform points. The sampling space and the point-pair space
can be different. Zero weights and unoccupied cells are allowed. -/
theorem neg_two_mul_log_sub_kl_le_finsetLabelEntropy_pair
    [Fintype β] [DecidableEq β] [DecidableEq γ]
    (a : α → β × β) (f : β → γ)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hp₁ : ∑ i ∈ s, p i = 1)
    (hmax : ∀ c, ((univ.filter fun b => f b = c).card : ℝ) / Fintype.card β ≤ M) :
    let P := fun y => ∑ i ∈ s with a i = y, p i
    (-2) * log M - (∑ y, P y * log ((Fintype.card β : ℝ) ^ 2 * P y)) ≤
      finsetLabelEntropy s p (fun i => (f (a i).1, f (a i).2)) := by
  intro P
  let n : ℝ := Fintype.card β
  let g : β × β → γ × γ := fun y => (f y.1, f y.2)
  have hne : s.Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he, sum_empty] at hp₁
    exact zero_ne_one hp₁
  obtain ⟨i,_⟩ := hne
  have hn : 0 < n := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨(a i).1⟩)
  have hM : 0 < M := by
    refine lt_of_lt_of_le (div_pos ?_ hn) (hmax (f (a i).1))
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
  have hq : 0 < (n ^ 2)⁻¹ := inv_pos.mpr (pow_pos hn _)
  have hm (y : β × β) (_ : y ∈ univ) :
      ∑ z with g z = g y, (n ^ 2)⁻¹ ≤ M ^ 2 := by
    have hf : (univ.filter fun z => g z = g y) =
        (univ.filter fun b => f b = f y.1) ×ˢ (univ.filter fun b => f b = f y.2) := by
      ext z
      simp [g]
    rw [hf, sum_const, nsmul_eq_mul, card_product, Nat.cast_mul, ← div_eq_mul_inv,
      sq n, ← div_mul_div_comm, sq M]
    exact mul_le_mul (hmax _) (hmax _) (div_nonneg (Nat.cast_nonneg _) hn.le) hM.le
  have hP (y) (_ : y ∈ univ) : 0 ≤ P y :=
    sum_nonneg fun i hi => hp i (mem_filter.mp hi).1
  have hP₁ : ∑ y, P y = 1 := (sum_fiberwise s a p).trans hp₁
  have h := neg_log_sub_kl_le_finsetLabelEntropy (q := fun _ => (n ^ 2)⁻¹)
    g hP hP₁ (fun _ _ => hq.le) (fun _ _ _ => hq) (pow_pos hM 2) hm
  rw [← finsetLabelEntropy_comp_eq a g hp (fun _ _ _ => mem_univ _)] at h
  simpa only [n, g, Function.comp_def, log_pow, Nat.cast_ofNat, neg_mul, div_inv_eq_mul,
    mul_comm _ ((Fintype.card β : ℝ) ^ 2)] using h

end InformationTheory
