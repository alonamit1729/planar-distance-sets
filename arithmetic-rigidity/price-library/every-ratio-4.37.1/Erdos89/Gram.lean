module

public import Erdos89.ResidueKernels

@[expose] public section

/-!
# From complete averages to estimates on finite sets

If the inner set U and each translate under consideration lie in V, the
difference between their sums is at most twice the size of V minus U
times a uniform bound on the summand. This lets us use different systems
of residue representatives for different pairs of supports.
-/

noncomputable section
open Finset
open scoped Classical

namespace Erdos89.Sieve

section

variable {R J : Type*} {U V : Finset R} {M : ℝ}

theorem sdiff_sum_bound {f : R → ℝ} (hf : ∀ z, |f z| ≤ M) (h : U ⊆ V) :
    |(∑ z ∈ V, f z) - ∑ z ∈ U, f z| ≤ ((V.card : ℝ) - U.card) * M := by
  rw [← sum_sdiff_eq_sub h]
  apply (abs_sum_le_sum_abs ..).trans
  have hcard : ((V \ U).card : ℝ) = V.card - (U.card : ℝ) := by
    rw [card_sdiff_of_subset h,Nat.cast_sub (card_le_card h)]
  apply (sum_le_card_nsmul _ _ M (fun z _ => hf z)).trans
  rw [nsmul_eq_mul,hcard]

theorem sum_shift_bound [AddGroup R] {f : R → ℝ} (hf : ∀ z, |f z| ≤ M) (h : U ⊆ V)
    {a : R} (ha : ∀ z ∈ U, z + a ∈ V) :
    |(∑ z ∈ U, f z) - ∑ z ∈ U, f (z + a)| ≤ 2 * ((V.card : ℝ) - U.card) * M := by
  have hi : Function.Injective (· + a) := fun _ _ e => add_right_cancel e
  have h' : U.image (· + a) ⊆ V := image_subset_iff.mpr ha
  have h₁ := sdiff_sum_bound hf h
  have h₂ := sdiff_sum_bound hf h'
  rw [card_image_of_injective _ hi, sum_image hi.injOn] at h₂
  rw [abs_sub_comm] at h₁
  apply (abs_sub_le _ (∑ z ∈ V, f z) _).trans
  linarith

theorem sum_average_bound [AddGroup R] [Fintype J] [Nonempty J]
    {f : R → ℝ} (hf : ∀ z, |f z| ≤ M) (h : U ⊆ V)
    (a : J → R) (ha : ∀ j, ∀ z ∈ U, z + a j ∈ V) {b : ℝ}
    (hb : ∀ z : R, ∑ j, f (z + a j) = Fintype.card J * b) :
    |(∑ z ∈ U, f z) - U.card * b| ≤ 2 * ((V.card : ℝ) - U.card) * M := by
  have hp : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  apply le_of_mul_le_mul_left _ hp
  have heq (t : ℝ) : (Fintype.card J : ℝ) * |t| = |(Fintype.card J : ℝ) * t| := by
    rw [abs_mul,abs_of_pos hp]
  rw [heq]
  have he : (Fintype.card J : ℝ) * ((∑ z ∈ U, f z) - U.card * b) =
      ∑ j : J, ((∑ z ∈ U, f z) - ∑ z ∈ U, f (z + a j)) := by
    rw [sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,sum_comm]
    simp_rw [hb]
    rw [sum_const,nsmul_eq_mul]
    ring
  rw [he]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (sum_le_card_nsmul _ _ _ (fun j _ => sum_shift_bound hf h (ha j)))
  rw [card_univ,nsmul_eq_mul]

end

section

variable {ι R : Type*} [DecidableEq ι] [AddCommGroup R] {Y : ι → Type*}
  [∀ i, AddCommGroup (Y i)] [∀ i, Fintype (Y i)]
  (res : ∀ i, R → Y i) (hadd : ∀ i, ∀ x y, res i (x+y) = res i x + res i y)
  {S T : Finset ι} (a : Tuple Y (S ∪ T) → R)
  (ha : ∀ j, ∀ i : ↥(S ∪ T), res i (a j) = j i)

include hadd ha in
theorem shifted_complete_gram (x y z : R) :
    (∑ j, term (kernel res) S (x,z+a j) * term (kernel res) T (y,z+a j)) =
      (Fintype.card (Tuple Y (S ∪ T)) : ℝ) *
        (if S = T then term (kernel res) S (x,y) else 0) := by
  let v : Tuple Y (S ∪ T) := fun i => res i z
  let b := fun j : Tuple Y (S ∪ T) => z + a (j - v)
  have hb : ∀ j, ∀ i : ↥(S ∪ T), res i (b j) = j i := by
    intro j i
    unfold b
    rw [hadd,ha,Pi.sub_apply]
    change res i z + (j i - res i z) = _
    abel
  rw [← complete_gram res S T x y b hb]
  exact ((Equiv.subRight v).sum_comp (fun j =>
    term (kernel res) S (x,z+a j) * term (kernel res) T (y,z+a j))).symm

include hadd ha in
theorem gram_bound {U V : Finset R} (h : U ⊆ V)
    (hv : ∀ j, ∀ z ∈ U, z + a j ∈ V)
    {Q : ℝ} (hs : (∏ i ∈ S, (Fintype.card (Y i) : ℝ)) ≤ Q)
    (ht : (∏ i ∈ T, (Fintype.card (Y i) : ℝ)) ≤ Q) (x y : R) :
    |(∑ z ∈ U, term (kernel res) S (x,z) * term (kernel res) T (y,z)) -
      U.card * (if S = T then term (kernel res) S (x,y) else 0)| ≤
        2 * ((V.card : ℝ) - U.card) * Q ^ 2 := by
  apply sum_average_bound _ h a hv (shifted_complete_gram res hadd a ha x y)
  intro z
  rw [abs_mul,sq]
  have h₁ := (term_bound res S x z).trans hs
  have h₂ := (term_bound res T y z).trans ht
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

end
end Erdos89.Sieve
