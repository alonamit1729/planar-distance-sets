module

public import Mathlib.Analysis.Complex.Norm

/-!
# Exchanging nodes of complex Lagrange interpolation

Weight a set of nodes by the squared modulus of its Vandermonde determinant.
A Lagrange coefficient multiplied by this weight is the complex conjugate
of the weighted coefficient for the reverse exchange. The identity holds
even for repeated nodes under the field convention for division by zero.
-/

@[expose] public noncomputable section

namespace Lagrange

open Finset
open scoped ComplexConjugate

variable {ι : Type*} [DecidableEq ι] {B : Finset ι} {x y : ι}

/-- Squared modulus of the Vandermonde determinant, expressed without
choosing an ordering of the nodes. -/
def weight (z : ι → ℂ) (B : Finset ι) : ℝ :=
  ∏ i ∈ B, ∏ j ∈ B.erase i, ‖z i - z j‖

/-- The Vandermonde weight of distinct nodes is strictly positive. -/
theorem weight_pos {z : ι → ℂ} (hz : Set.InjOn z B) : 0 < weight z B := by
  refine prod_pos fun i hi => prod_pos fun j hj => norm_pos_iff.mpr (sub_ne_zero.mpr ?_)
  obtain ⟨hne, hj⟩ := mem_erase.mp hj
  exact fun e => hne (hz hj hi e.symm)

/-- Adding a node multiplies the weight by the squared modulus of the
product of its differences from the old nodes. -/
theorem weight_insert (z : ι → ℂ) (hx : x ∉ B) :
    weight z (insert x B) = weight z B * Complex.normSq (∏ j ∈ B, (z x - z j)) := by
  have h : ∀ i ∈ B, (∏ j ∈ (insert x B).erase i, ‖z i - z j‖) =
      ‖z x - z i‖ * ∏ j ∈ B.erase i, ‖z i - z j‖ := by
    intro i hi
    have hxi : x ≠ i := fun he => hx (he ▸ hi)
    rw [erase_insert_of_ne hxi, prod_insert (notMem_mono (erase_subset i B) hx),
      norm_sub_rev (z i) (z x)]
  unfold weight
  rw [prod_insert hx, erase_insert hx, prod_congr rfl h, prod_mul_distrib,
    map_prod, ← mul_assoc, mul_comm _ (∏ i ∈ B, ∏ j ∈ B.erase i, ‖z i - z j‖)]
  simp only [← Complex.norm_mul_self_eq_normSq, prod_mul_distrib]

private theorem normSq_mul_div_swap (u v : ℂ) :
    (Complex.normSq v : ℂ) * (u / v) = (Complex.normSq u : ℂ) * conj (v / u) := by
  rw [← Complex.mul_conj, ← Complex.mul_conj, map_div₀]
  by_cases hu : u = 0
  · simp [hu]
  by_cases hv : v = 0
  · simp [hv]
  rw [mul_comm v (conj v), mul_assoc, mul_div_cancel₀ _ hv, mul_assoc,
    mul_div_cancel₀ _ ((map_ne_zero _).mpr hu), mul_comm]

/-- Weighted conjugate symmetry of Lagrange coefficients on exchanging
one old node for one new node. -/
theorem weight_swap (z : ι → ℂ) (hy : y ∈ B) (hx : x ∉ B) :
    (weight z B : ℂ) * (∏ j ∈ B.erase y, (z x - z j) / (z y - z j)) =
      (weight z (insert x (B.erase y)) : ℂ) *
        conj (∏ j ∈ (insert x (B.erase y)).erase x, (z y - z j) / (z x - z j)) := by
  have hx' := notMem_mono (erase_subset y B) hx
  have hy' := weight_insert z (notMem_erase y B)
  rw [insert_erase hy] at hy'
  rw [hy', weight_insert z hx', erase_insert hx', prod_div_distrib, prod_div_distrib,
    Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, mul_assoc, normSq_mul_div_swap]

end Lagrange
