module

public import Erdos89.SievePoly

@[expose] public section

/-!
# Orthogonality of centered congruence kernels

The local function is q times the indicator of equality minus one.
It has zero mean, and divides by q under convolution to give itself.
These two identities suffice in place of Fourier analysis. Products on
different supports are orthogonal under a complete residue average.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

section
variable {Y : Type*} [Fintype Y]

def center (x y : Y) : ℝ :=
  (if y = x then (Fintype.card Y : ℝ) else 0) - 1

theorem center_eq (x : Y) : center x x = (Fintype.card Y : ℝ) - 1 := by
  simp [center]

theorem center_ne {x y : Y} (hne : y ≠ x) : center x y = -1 := by simp [center,hne]

theorem center_symm (x y : Y) : center x y = center y x := by
  simp only [center,eq_comm]

theorem center_abs (x y : Y) : |center x y| ≤ (Fintype.card Y : ℝ) := by
  have hc : (1:ℝ) ≤ Fintype.card Y := by
    have : Nonempty Y := ⟨x⟩
    exact_mod_cast (Fintype.card_pos : 1 ≤ Fintype.card Y)
  by_cases h : y = x
  · rw [h,center_eq,abs_le]
    constructor <;> linarith
  · rw [center_ne h, abs_neg, abs_one]
    exact hc

@[simp] theorem center_sum (x : Y) : ∑ z, center x z = 0 := by
  simp [center,sum_sub_distrib]

theorem center_convolution (x y : Y) :
    ∑ z, center x z * center y z = (Fintype.card Y : ℝ) * center x y := by
  calc
    _ = ∑ z : Y, ((if z = x then (Fintype.card Y : ℝ) * center y z else 0) -
        center y z) := by
      refine sum_congr rfl fun z _ => ?_
      unfold center
      rw [sub_mul,one_mul,ite_mul,zero_mul]
    _ = _ := by rw [sum_sub_distrib,center_sum,sub_zero,sum_ite_eq',if_pos (mem_univ _),
      center_symm y x]

end

variable {ι R : Type*} {Y : ι → Type*} [∀ i, Fintype (Y i)]

/-- The centered kernel of a residue map. -/
def kernel (res : ∀ i, R → Y i) (i : ι) (a : R × R) := center (res i a.1) (res i a.2)

/-- A tuple of residues at a finite set of coordinates. -/
abbrev Tuple (Y : ι → Type*) (S : Finset ι) := (i : S) → Y i

theorem term_bound (res : ∀ i, R → Y i) (S : Finset ι) (x y : R) :
    |term (kernel res) S (x,y)| ≤ ∏ i ∈ S, (Fintype.card (Y i) : ℝ) := by
  rw [term,Finset.abs_prod]
  exact prod_le_prod₀ (fun _ _ => abs_nonneg _) fun _ _ => center_abs _ _

section
variable [DecidableEq ι] (res : ∀ i, R → Y i)

def part (S : Finset ι) (x : R) (i : ι) (r : Y i) :=
  if i ∈ S then center (res i x) r else (1:ℝ)

theorem part_product {S U : Finset ι} (hs : S ⊆ U) (x y : R) :
    (∏ i : U, part res S x i (res i y)) = term (kernel res) S (x,y) := by
  rw [← prod_subtype U (fun _ => Iff.rfl) (fun i => part res S x i (res i y))]
  unfold part
  rw [← prod_filter,filter_mem_eq_inter,inter_eq_right.mpr hs]
  rfl

theorem part_complete (S T : Finset ι) (x y : R) :
    (∏ i : ↥(S ∪ T), ∑ r : Y i, part res S x i r * part res T y i r) =
      (Fintype.card (Tuple Y (S ∪ T)) : ℝ) *
        (if S = T then term (kernel res) S (x,y) else 0) := by
  split
  next he =>
    subst T
    rw [union_idempotent]
    unfold Tuple
    rw [Fintype.card_pi, Nat.cast_prod,term,
      prod_subtype S (fun _ => Iff.rfl), ← prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    simp only [part,i.property,if_true,kernel]
    exact center_convolution _ _
  next he =>
    rw [mul_zero]
    have hex : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
      by_contra! h
      apply he
      ext i
      exact ⟨(h i).1,(h i).2⟩
    obtain ⟨i,hi⟩ := hex
    rcases hi with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · apply prod_eq_zero (mem_univ (⟨i,mem_union.mpr (Or.inl h₁)⟩ : ↥(S ∪ T)))
      simp [part,h₁,h₂]
    · apply prod_eq_zero (mem_univ (⟨i,mem_union.mpr (Or.inr h₁)⟩ : ↥(S ∪ T)))
      simp [part,h₁,h₂]

/-- This requires only representatives for the tuple of residues. In
particular the ambient set is not assumed to be a group. -/
theorem complete_gram (S T : Finset ι) (x y : R)
    (rep : Tuple Y (S ∪ T) → R) (hrep : ∀ a, ∀ i : ↥(S ∪ T), res i (rep a) = a i) :
    (∑ a, term (kernel res) S (x,rep a) * term (kernel res) T (y,rep a)) =
      (Fintype.card (Tuple Y (S ∪ T)) : ℝ) *
        (if S = T then term (kernel res) S (x,y) else 0) := by
  rw [← part_complete res S T x y,Fintype.prod_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← part_product res (subset_union_left : S ⊆ S ∪ T),
      ← part_product res (subset_union_right : T ⊆ S ∪ T),← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by rw [hrep a i]

end
end Erdos89.Sieve
