module
public import Reusable.Algebra.LagrangeAverageProjection
public import Reusable.LinearAlgebra.LineProjections
public import Reusable.Combinatorics.BalanceSubsets
import Mathlib.Tactic.Ring

/-! # Local interpolation on a linear hypergraph

One common change of scale makes weighted interpolation on every block a
reconstruction operator with controlled aggregate diagonal. Each pair of
different coordinates is shared by at most one block.
-/
public section
namespace Submodule
open Finset Finset.SubsetWeight Lagrange Module
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def rootScale (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    (ι → ℂ) ≃ₗ[ℂ] (ι → ℂ) where
  toFun f i := (Real.sqrt (w i) : ℂ) * f i
  invFun f i := (Real.sqrt (w i) : ℂ)⁻¹ * f i
  left_inv _ := funext fun i => inv_mul_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw i))) _
  right_inv _ := funext fun i => mul_inv_cancel_left₀
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw i))) _
  map_add' _ _ := funext fun _ => mul_add _ _ _
  map_smul' _ _ := funext fun _ => mul_left_comm _ _ _

omit [Fintype ι] in
private theorem norm_average_diag {S : Finset ι} {z : ι → ℂ} {w : ι → ℝ}
    {k : ℕ} {i : ι} (hz : Set.InjOn z S) (hw : ∀ i, 0 < w i)
    (hk₀ : 0 < k) (hk : k ≤ S.card) (hi : i ∈ S) :
    ‖average z w S k i i‖ = marginal S k (weight z) w i := by
  have ep := average_row_norm_sq hz (fun j _ => hw j) hk₀ hk hi
  rw [average_self hz (fun j _ => hw j) hi,Complex.norm_real,Real.norm_of_nonneg]
  · rfl
  rw [← ep]
  exact sum_nonneg fun _ _ => sq_nonneg _


/-- On a linear hypergraph of minimum degree r whose blocks have size
at least twice k, a space of functions locally given by polynomials of
degree below k has dimension at most sixteen times k times the number of
blocks divided by r squared. The node labels need only separate points
within each block. -/
theorem finrank_le_of_interpolated_blocks (W : Submodule ℂ (ι → ℂ)) (L : Finset κ)
    (S : κ → Finset ι) (z : ι → ℂ) {k : ℕ} {r : ℝ}
    (hk : 0 < k) (hr : 0 < r) (hd : ∀ l ∈ L, 2*k ≤ (S l).card)
    (hz : ∀ l ∈ L, Set.InjOn z (S l))
    (hcover : ∀ i, r ≤ ((L.filter fun l => i ∈ S l).card : ℝ))
    (hpair : ∀ i j, i ≠ j → ∀ l ∈ L.filter (fun t => i ∈ S t),
      ∀ b ∈ L.filter (fun t => i ∈ S t), j ∈ S l → j ∈ S b → l = b)
    (hp : ∀ l ∈ L, ∀ f ∈ W, ∃ p : Polynomial ℂ, p.natDegree < k ∧
      ∀ i ∈ S l, f i = p.eval (z i)) :
    (finrank ℂ W : ℝ) ≤ 16 * L.card * k / r ^ 2 := by
  obtain ⟨w,hw,hm⟩ := exists_balanced L S k (fun _ => weight z) hd
    (fun l hl B hB => weight_pos ((hz l hl).mono
      (coe_subset.mpr (mem_powersetCard.mp hB).1)))
  let e := rootScale w hw
  have hs (l) (hl : l ∈ L) : k ≤ (S l).card := by have := hd l hl; omega
  rw [← e.finrank_map_eq W]
  refine finrank_le_of_line_projections _ L S (fun l => average z w (S l) k)
    hr hcover hpair ?_ (fun _ _ _ _ _ hj => average_eq_zero hj) ?_
    (fun l hl => (average_frobenius (hz l hl) (fun j _ => hw j) hk (hs l hl)).le)
  · rintro l hl _ ⟨v,hv,rfl⟩ i _
    obtain ⟨p,hp,he⟩ := hp l hl v hv
    change ↑(Real.sqrt (w i)) * v i = ∑ j, average z w (S l) k i j * (↑(Real.sqrt (w j)) * v j)
    rw [← sum_subset (subset_univ (S l)) (fun j _ hj => by rw [average_eq_zero hj,zero_mul])]
    rename_i hi
    rw [he i hi, ← average_reproduce (hz l hl) (fun j _ => hw j) (hs l hl) hp i]
    exact sum_congr rfl fun j hj => by rw [he j hj]
  · intro i
    refine (norm_sum_le _ _).trans (le_trans ?_ (hm i))
    exact (sum_congr rfl fun l hl => norm_average_diag
      (hz l (mem_filter.mp hl).1) hw hk (hs l (mem_filter.mp hl).1) (mem_filter.mp hl).2).le

end Submodule
