module

public import Reusable.Algebra.LagrangeAverage

/-!
# Projection identities for weighted interpolation

The columns are scaled polynomial evaluations, so applying the average a
second time fixes them. By Hermitian symmetry the squared norm of a row
is the corresponding diagonal entry. Summing those inclusion probabilities
gives the common size of the interpolation sets.
-/

public section

namespace Lagrange

open Finset
open scoped ComplexConjugate

variable {ι : Type*} [DecidableEq ι]
variable {z : ι → ℂ} {w : ι → ℝ} {S : Finset ι} {k : ℕ} {x : ι}

/-- The average of the interpolants is idempotent on the scaled nodal data. -/
theorem average_idempotent (hz : Set.InjOn z S) (hw : ∀ i ∈ S, 0 < w i)
    (hk₀ : 0 < k) (hk : k ≤ S.card) (x y : ι) :
    ∑ t ∈ S, average z w S k x t * average z w S k t y = average z w S k x y := by
  obtain ⟨p, hp, he⟩ := average_column hz w hk₀ y
  simp_rw [he]
  exact average_reproduce hz hw hk hp x

/-- Each squared row norm equals the inclusion probability of that node. -/
theorem average_row_norm_sq (hz : Set.InjOn z S) (hw : ∀ i ∈ S, 0 < w i)
    (hk₀ : 0 < k) (hk : k ≤ S.card) (hx : x ∈ S) :
    ∑ y ∈ S, ‖average z w S k x y‖ ^ 2 =
      (∑ B ∈ S.powersetCard k with x ∈ B, nodeWeight z w B) / totalWeight z w S k := by
  apply Complex.ofReal_injective
  rw [← average_self hz hw hx, ← average_idempotent hz hw hk₀ hk x x]
  refine (map_sum Complex.ofRealHom _ _).trans (sum_congr rfl ?_)
  intro y hy
  rw [Complex.sq_norm, average_conj hz hw hy hx]
  exact (Complex.mul_conj _).symm

/-- The squared Frobenius norm of the projection is the number of nodes
used by each interpolant, even with columns extended by zero outside `S`. -/
theorem average_frobenius [Fintype ι] (hz : Set.InjOn z S) (hw : ∀ i ∈ S, 0 < w i)
    (hk₀ : 0 < k) (hk : k ≤ S.card) :
    ∑ x ∈ S, ∑ y, ‖average z w S k x y‖ ^ 2 = (k : ℝ) := by
  have hZ := (totalWeight_pos hz hw hk).ne'
  calc
    _ = ∑ x ∈ S, (∑ B ∈ S.powersetCard k with x ∈ B, nodeWeight z w B) /
          totalWeight z w S k := by
      refine sum_congr rfl fun x hx => ?_
      rw [← average_row_norm_sq hz hw hk₀ hk hx]
      symm
      refine sum_subset (subset_univ _) ?_
      intro y _ hy
      rw [average_eq_zero hy, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    _ = ((k : ℝ) * totalWeight z w S k) / totalWeight z w S k := by
      simp only [div_eq_mul_inv, ← sum_mul]
      congr 1
      simp_rw [sum_filter]
      rw [sum_comm, totalWeight, mul_sum]
      refine sum_congr rfl ?_
      intro B hB
      obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
      rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, sum_const, hc, nsmul_eq_mul]
    _ = _ := mul_div_cancel_right₀ _ hZ

end Lagrange
