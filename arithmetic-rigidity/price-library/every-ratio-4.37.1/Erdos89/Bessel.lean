module

public import Erdos89.Gram

@[expose] public section

/-!
# A finite Bessel estimate

The error term comes from the boundary of the averaging set U. The
proof uses only finite sums and applies to every subset A of U. No
uniformity of the points of A modulo an individual ideal is assumed.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

private theorem quad {E m M : ℝ} (hm : 0 ≤ m) (h : m ≤ M)
    (he : E ^ 2 ≤ m * (M * E + M * m^2)) : E ≤ 2 * M * m := by
  by_contra! hs
  have h₁ := mul_nonneg (sub_nonneg.mpr h) (mul_nonneg (hm.trans h) (sq_nonneg m))
  have h₂ := mul_pos (sub_pos.mpr hs)
    (show 0 < E + M * m by linarith [mul_nonneg (hm.trans h) hm])
  linarith only [h₁,h₂,he,sq_nonneg (M*m)]

section
variable {J R : Type*} {U A : Finset R} {I : Finset J} {τ : ℝ}

private def signed (a : ℝ) := if 0 ≤ a then (1:ℝ) else -1

private theorem abs_signed (a : ℝ) : |signed a| = 1 := by
  unfold signed
  split <;> norm_num

private theorem signed_mul (a : ℝ) : signed a * a = |a| := by
  unfold signed
  split
  · rename_i h
    rw [one_mul,abs_of_nonneg h]
  · rename_i h
    rw [abs_of_neg (lt_of_not_ge h),neg_one_mul]

private theorem sq_sum_bound [DecidableEq J] (g : J → R → ℝ) (b : J → ℝ)
    (hg : ∀ i ∈ I, ∀ j ∈ I,
      (∑ x ∈ U, g i x * g j x) ≤
        (if i = j then b i else 0) + τ) :
    (∑ x ∈ U, (∑ i ∈ I, g i x)^2) ≤ (∑ i ∈ I, b i) + I.card ^ 2 * τ := by
  calc
    _ = ∑ i ∈ I, ∑ j ∈ I, ∑ x ∈ U, g i x * g j x := by
      simp only [sq,sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i ∈ I, ∑ j ∈ I, ((if i = j then b i else 0) + τ) :=
      sum_le_sum fun i hi => sum_le_sum (hg i hi)
    _ = _ := by
      simp only [sum_add_distrib,sum_ite_eq,sum_const,nsmul_eq_mul]
      rw [sum_ite_of_true (fun i hi => hi),sq,mul_assoc]

/-- The diagonal estimate and the approximation error control all the
absolute first moments at once. -/
theorem bessel_finite [DecidableEq J] (f : J → R → ℝ) (hu : A ⊆ U)
    (h : ∀ i ∈ I, ∀ j ∈ I,
      |∑ x ∈ U, f i x * f j x| ≤
        (if i = j then (U.card : ℝ) * |∑ x ∈ A, f i x| else 0) + τ)
    {M : ℝ} (hM : (U.card : ℝ) ≤ M) (he : (I.card : ℝ)^2 * τ ≤ M * A.card ^ 2) :
    (∑ i ∈ I, |∑ x ∈ A, f i x|) ≤ 2 * M * A.card := by
  let a := fun i => ∑ x ∈ A, f i x
  let g := fun i x => signed (a i) * f i x
  have hg : ∀ i ∈ I, ∀ j ∈ I, (∑ x ∈ U, g i x * g j x) ≤
      (if i = j then (U.card : ℝ) * |a i| else 0) + τ := by
    intro i hi j hj
    apply le_trans _ (h i hi j hj)
    simp only [g,mul_mul_mul_comm (signed (a i)) _ (signed (a j)),← mul_sum]
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul,abs_signed,abs_signed,one_mul,one_mul]
  have hsum : (∑ i ∈ I, |a i|) = ∑ x ∈ A, ∑ i ∈ I, g i x := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    unfold g
    rw [← mul_sum]
    exact (signed_mul _).symm
  have hsize : (A.card : ℝ) ≤ M :=
    (Nat.cast_le.mpr (card_le_card hu)).trans hM
  apply quad (Nat.cast_nonneg _) hsize
  calc
    _ = (∑ x ∈ A, ∑ i ∈ I, g i x)^2 := congrArg (· ^ 2) hsum
    _ ≤ (A.card : ℝ) * ∑ x ∈ A, (∑ i ∈ I, g i x)^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (A.card : ℝ) * ∑ x ∈ U, (∑ i ∈ I, g i x)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hu
        fun _ _ _ => sq_nonneg _) (Nat.cast_nonneg _)
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      have hb := sq_sum_bound g (fun i => U.card * |a i|) hg
      rw [← mul_sum] at hb
      exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right hM
        (sum_nonneg fun _ _ => abs_nonneg _)) he)

private theorem inner_estimate (A U : Finset R) (f g : R → R → ℝ) (b : R → R → ℝ)
    (h : ∀ x y, |(∑ z ∈ U, f x z * g y z) - b x y| ≤ τ) :
    |(∑ z ∈ U, (∑ x ∈ A, f x z) * ∑ y ∈ A, g y z) - ∑ x ∈ A, ∑ y ∈ A, b x y|
      ≤ (A.card : ℝ)^2 * τ := by
  have he : (∑ z ∈ U, (∑ x ∈ A, f x z) * ∑ y ∈ A, g y z) =
      ∑ x ∈ A, ∑ y ∈ A, ∑ z ∈ U, f x z * g y z := by
    simp only [sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ _x ∈ A, ∑ _y ∈ A, τ := by
      refine sum_le_sum fun x _ => ?_
      rw [← sum_sub_distrib]
      exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun y _ => h x y)
    _ = _ := by rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,sq,mul_assoc]

theorem bessel_kernels [DecidableEq J] (f : J → R × R → ℝ) (hu : A ⊆ U)
    (h : ∀ i ∈ I, ∀ j ∈ I, ∀ x y,
      |(∑ z ∈ U, f i (x,z) * f j (y,z)) -
        U.card * (if i = j then f i (x,y) else 0)| ≤ τ)
    {M : ℝ} (hM : (U.card : ℝ) ≤ M) (he : (I.card : ℝ)^2 * τ ≤ M) :
    (∑ i ∈ I, |∑ p ∈ A ×ˢ A, f i p|) ≤ 2 * M * A.card := by
  let F := fun i z => ∑ x ∈ A, f i (x,z)
  have eq (i : J) : ∑ p ∈ A ×ˢ A, f i p = ∑ z ∈ A, F i z :=
    (sum_product ..).trans sum_comm
  simp_rw [eq]
  apply bessel_finite F hu (τ := (A.card : ℝ)^2 * τ) _ hM
  · rw [mul_left_comm,mul_comm ((A.card : ℝ)^2)]
    exact mul_le_mul_of_nonneg_right he (sq_nonneg _)
  intro i hi j hj
  have h' := inner_estimate A U (fun x z => f i (x,z)) (fun y z => f j (y,z))
    (fun x y => U.card * (if i = j then f i (x,y) else 0)) (h i hi j hj)
  have haux (a b c : ℝ) (h : |a-b| ≤ c) : |a| ≤ |b| + c := by
    have := abs_add_le b (a-b)
    rw [add_sub_cancel] at this
    exact this.trans (add_le_add le_rfl h)
  apply (haux _ _ _ h').trans
  apply add_le_add_left
  split
  next hij =>
    simp only [hij,← mul_sum,abs_mul,abs_of_nonneg (Nat.cast_nonneg _ : (0:ℝ) ≤ U.card)]
    exact le_of_eq (congrArg (fun t : ℝ => U.card * |t|) (sum_comm))
  next _ => simp

end
end Erdos89.Sieve
