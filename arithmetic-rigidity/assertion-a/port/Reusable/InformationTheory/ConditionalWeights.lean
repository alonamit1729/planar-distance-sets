module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic

/-!
# Conditional weights for finite laws

Factor a law into the law of an observable and conditional weights summing
to one **on every fibre**. For a non-surjective observable we can do this
on an enlarged state space, extending the original law by zero. This choice
allows changing the marginal while keeping the conditional laws fixed.
-/

public section

open Finset

namespace InformationTheory

variable {A ι R : Type*} [DecidableEq ι] [Semifield R] [LinearOrder R]
  [IsStrictOrderedRing R] {t : Finset A} {s : Finset ι} {a : A → R}

/-- Disintegration over a finite partition with nonempty parts. At null parts
we choose the uniform distribution, so that the weights are normalized even
where the original law has no mass. -/
theorem exists_conditional_weights (f : A → ι) (hf : ∀ x ∈ t, f x ∈ s)
    (ha : ∀ x ∈ t, 0 ≤ a x) (ha₁ : ∑ x ∈ t, a x = 1)
    (hne : ∀ i ∈ s, (t.filter fun x => f x = i).Nonempty) :
    let p := fun i => ∑ x ∈ t with f x = i, a x
    (∀ i ∈ s, 0 ≤ p i) ∧ (∑ i ∈ s, p i) = 1 ∧
      ∃ w : A → R, (∀ x ∈ t, 0 ≤ w x) ∧
        (∀ i ∈ s, (∑ x ∈ t with f x = i, w x) = 1) ∧
        (∀ x ∈ t, p (f x) * w x = a x) := by
  intro p
  have hp (i : ι) : 0 ≤ p i := sum_nonneg fun x hx => ha x (mem_filter.mp hx).1
  let n := fun i => ((t.filter fun x => f x = i).card : R)
  let w := fun x => if p (f x) = 0 then (n (f x))⁻¹ else a x / p (f x)
  refine ⟨fun i _ => hp i, (sum_fiberwise_of_maps_to hf a).trans ha₁, w, ?_, ?_, ?_⟩
  · intro x hx
    unfold w
    split
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    exact div_nonneg (ha x hx) (hp _)
  · intro i hi
    by_cases h : p i = 0
    · have hn : 0 < n i := Nat.cast_pos.mpr (card_pos.mpr (hne i hi))
      rw [sum_congr rfl (g := fun _ => (n i)⁻¹) (fun x hx => by
        unfold w
        rw [(mem_filter.mp hx).2, ite_eq_left h]), sum_const, nsmul_eq_mul]
      exact mul_inv_cancel₀ hn.ne'
    rw [sum_congr rfl (g := fun x => a x * (p i)⁻¹) (fun x hx => by
      unfold w
      rw [(mem_filter.mp hx).2, ite_eq_right h, div_eq_mul_inv]), ← sum_mul]
    exact mul_inv_cancel₀ h
  · intro x hx
    by_cases h : p (f x) = 0
    · have hz : a x = 0 := (sum_eq_zero_iff_of_nonneg
        (fun y hy => ha y (mem_filter.mp hy).1)).mp h x (mem_filter.mpr ⟨hx, rfl⟩)
      rw [h, zero_mul, hz]
    unfold w
    rw [ite_eq_right h, mul_div_cancel₀ _ h]

/-- Add one extra state of weight zero for each label. Conditional weights
put mass one on this extra state exactly when the label has zero marginal.
The enlarged state space therefore admits a normalized conditional law even
when some fibres of the initial map were empty. -/
theorem exists_conditional_weights_disjSum (f : A → ι) (hf : ∀ x ∈ t, f x ∈ s)
    (ha : ∀ x ∈ t, 0 ≤ a x) (ha₁ : ∑ x ∈ t, a x = 1) :
    let p := fun i => ∑ x ∈ t with f x = i, a x
    let F : A ⊕ ι → ι := Sum.elim f id
    (∀ i ∈ s, 0 ≤ p i) ∧ (∑ i ∈ s, p i) = 1 ∧ (∀ x ∈ t.disjSum s, F x ∈ s) ∧
      ∃ w : A ⊕ ι → R, (∀ x ∈ t.disjSum s, 0 ≤ w x) ∧
        (∀ i ∈ s, (∑ x ∈ t.disjSum s with F x = i, w x) = 1) ∧
        (∀ x ∈ t.disjSum s, p (F x) * w x = Sum.elim a (fun _ => 0) x) ∧
        (∀ i ∈ s, w (.inr i) = if p i = 0 then 1 else 0) ∧
        (∀ x ∈ t, w (.inl x) = a x / p (f x)) := by
  intro p F
  have hp (i : ι) : 0 ≤ p i := sum_nonneg fun x hx => ha x (mem_filter.mp hx).1
  let w : A ⊕ ι → R :=
    Sum.elim (fun x => a x / p (f x)) (fun i => if p i = 0 then 1 else 0)
  refine ⟨fun i _ => hp i, (sum_fiberwise_of_maps_to hf a).trans ha₁, ?_,
    w, ?_, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · intro x hx
    cases x with
    | inl x => exact hf x (inl_mem_disjSum.mp hx)
    | inr i => exact inr_mem_disjSum.mp hx
  · intro x hx
    cases x with
    | inl x => exact div_nonneg (ha x (inl_mem_disjSum.mp hx)) (hp (f x))
    | inr i =>
      change 0 ≤ if p i = 0 then (1 : R) else 0
      split <;> simp
  · intro i hi
    rw [sum_filter, sum_disjSum]
    change (∑ x ∈ t, if f x = i then a x / p (f x) else 0) +
      (∑ j ∈ s, if j = i then (if p j = 0 then 1 else 0) else 0) = 1
    rw [sum_ite_eq', ite_eq_left hi, ← sum_filter, sum_congr rfl
      (g := fun x => a x * (p i)⁻¹) (fun x hx => by rw [(mem_filter.mp hx).2, div_eq_mul_inv]),
      ← sum_mul]
    change p i * (p i)⁻¹ + (if p i = 0 then 1 else 0) = 1
    by_cases h : p i = 0
    · simp [h]
    rw [ite_eq_right h, mul_inv_cancel₀ h, add_zero]
  · intro x hx
    cases x with
    | inl x =>
      change p (f x) * (a x / p (f x)) = a x
      by_cases h : p (f x) = 0
      · have hz : a x = 0 := (sum_eq_zero_iff_of_nonneg
          (fun y hy => ha y (mem_filter.mp hy).1)).mp h x
            (mem_filter.mpr ⟨inl_mem_disjSum.mp hx, rfl⟩)
        rw [h, zero_mul, hz]
      exact mul_div_cancel₀ _ h
    | inr i =>
      change p i * (if p i = 0 then 1 else 0) = 0
      by_cases h : p i = 0 <;> simp [h]

end InformationTheory
