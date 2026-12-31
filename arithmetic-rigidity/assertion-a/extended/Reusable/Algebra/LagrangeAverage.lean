module

public import Reusable.Algebra.LagrangeSwap
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# A weighted average of Lagrange interpolation operators

On a finite set of distinct complex nodes with positive real masses, average
interpolation on all subsets of a given size. Use the product of the masses
and the squared modulus of the Vandermonde determinant as the subset weight.
After conjugation by the diagonal of square roots of the masses, the average
is Hermitian. A node exchange relates the two off-diagonal sums term by term.
-/

@[expose] public noncomputable section

namespace Lagrange

open Finset Polynomial
open scoped ComplexConjugate

variable {ι : Type*} [DecidableEq ι]
variable {z : ι → ℂ} {w : ι → ℝ} {S B : Finset ι} {k : ℕ} {x y : ι}

/-- Squared Vandermonde weight multiplied by the masses at the chosen nodes. -/
def nodeWeight (z : ι → ℂ) (w : ι → ℝ) (B : Finset ι) : ℝ :=
  weight z B * ∏ i ∈ B, w i

/-- Total mass of the weighted subsets of cardinality `k`. -/
def totalWeight (z : ι → ℂ) (w : ι → ℝ) (S : Finset ι) (k : ℕ) : ℝ :=
  ∑ B ∈ S.powersetCard k, nodeWeight z w B

/-- The total weight is positive when there are at least `k` distinct nodes
with strictly positive masses. -/
theorem totalWeight_pos (hz : Set.InjOn z S) (hw : ∀ i ∈ S, 0 < w i) (hk : k ≤ S.card) :
    0 < totalWeight z w S k := by
  refine sum_pos ?_ (powersetCard_nonempty.mpr hk)
  intro B hB
  have hs := (mem_powersetCard.mp hB).1
  exact mul_pos (weight_pos (hz.mono (coe_subset.mpr hs))) (prod_pos fun i hi => hw i (hs hi))

/-- Unnormalized sum of interpolation coefficients from `y` to `x`.
Only subsets containing the data node `y` contribute. -/
def weightedSum (z : ι → ℂ) (w : ι → ℝ) (S : Finset ι) (k : ℕ) (x y : ι) : ℂ :=
  ∑ B ∈ S.powersetCard k with y ∈ B, (nodeWeight z w B : ℂ) * (Lagrange.basis B z y).eval (z x)

/-- Weighted average of the Lagrange interpolants, conjugated by the
diagonal matrix of square roots of the node masses. -/
def average (z : ι → ℂ) (w : ι → ℝ) (S : Finset ι) (k : ℕ) (x y : ι) : ℂ :=
  weightedSum z w S k x y / (totalWeight z w S k : ℂ) *
    ((Real.sqrt (w x) : ℂ) / (Real.sqrt (w y) : ℂ))

private theorem cast_sum {α : Type*} (s : Finset α) (f : α → ℝ) :
    (↑(∑ i ∈ s, f i) : ℂ) = ∑ i ∈ s, (f i : ℂ) :=
  map_sum Complex.ofRealHom f s

private theorem eval_basis_as_prod (z : ι → ℂ) (B : Finset ι) (x y : ι) :
    (Lagrange.basis B z y).eval (z x) =
      ∏ j ∈ B.erase y, ((z x - z j) / (z y - z j)) := by
  rw [Lagrange.basis, eval_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, div_eq_mul_inv, mul_comm]

private theorem term_swap (z : ι → ℂ) (w : ι → ℝ) (hy : y ∈ B) (hx : x ∉ B) :
    (nodeWeight z w B : ℂ) * (Lagrange.basis B z y).eval (z x) * (w x : ℂ) =
      conj ((nodeWeight z w (insert x (B.erase y)) : ℂ) *
        (Lagrange.basis (insert x (B.erase y)) z x).eval (z y)) * (w y : ℂ) := by
  rw [eval_basis_as_prod, eval_basis_as_prod, map_mul, Complex.conj_ofReal]
  unfold nodeWeight
  rw [← B.mul_prod_erase w hy, prod_insert (notMem_mono (erase_subset y B) hx)]
  simp only [Complex.ofReal_mul]
  rw [mul_right_comm (weight z B : ℂ), weight_swap z hy hx]
  ring

private theorem weightedSum_off (z : ι → ℂ) (w : ι → ℝ) (S : Finset ι) (k : ℕ)
    (hne : x ≠ y) :
    weightedSum z w S k x y =
      ∑ B ∈ S.powersetCard k with y ∈ B ∧ x ∉ B,
        (nodeWeight z w B : ℂ) * (Lagrange.basis B z y).eval (z x) := by
  symm
  refine sum_subset ?_ ?_
  · intro B hB
    obtain ⟨hb, hy, -⟩ := mem_filter.mp hB
    exact mem_filter.mpr ⟨hb, hy⟩
  · intro B hB h
    obtain ⟨hb, hy⟩ := mem_filter.mp hB
    have hx : x ∈ B := by
      by_contra hn
      exact h (mem_filter.mpr ⟨hb, hy, hn⟩)
    rw [eval_basis_of_ne hne.symm hx, mul_zero]

private theorem swap_mem (hx : x ∈ S) (hne : x ≠ y) (B : Finset ι)
    (hB : B ∈ (S.powersetCard k).filter fun b => y ∈ b ∧ x ∉ b) :
    insert x (B.erase y) ∈ (S.powersetCard k).filter fun b => x ∈ b ∧ y ∉ b := by
  obtain ⟨hb, hy, hn⟩ := mem_filter.mp hB
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hb
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨?_, ?_⟩, mem_insert_self _ _, ?_⟩
  · exact insert_subset hx ((erase_subset _ _).trans hs)
  · rw [card_insert_of_notMem (notMem_mono (erase_subset y B) hn), card_erase_add_one hy, hc]
  · simp [hne.symm]

private theorem swap_inv (B : Finset ι)
    (hB : B ∈ (S.powersetCard k).filter fun b => y ∈ b ∧ x ∉ b) :
    insert y ((insert x (B.erase y)).erase x) = B := by
  obtain ⟨-, hy, hx⟩ := mem_filter.mp hB
  rw [erase_insert (notMem_mono (erase_subset y B) hx), insert_erase hy]

private theorem weightedSum_balance (z : ι → ℂ) (w : ι → ℝ) (k : ℕ)
    (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) :
    weightedSum z w S k x y * (w x : ℂ) = conj (weightedSum z w S k y x) * (w y : ℂ) := by
  rw [weightedSum_off z w S k hne, weightedSum_off z w S k hne.symm, map_sum, sum_mul, sum_mul]
  refine sum_nbij' (fun B => insert x (B.erase y)) (fun B => insert y (B.erase x))
    (swap_mem hx hne) (swap_mem hy hne.symm) swap_inv swap_inv ?_
  intro B hB
  obtain ⟨-, hyB, hxB⟩ := mem_filter.mp hB
  exact term_swap z w hyB hxB

/-- A diagonal entry equals the weighted inclusion probability of the node. -/
theorem average_self (hz : Set.InjOn z S) (hw : ∀ i ∈ S, 0 < w i) (hx : x ∈ S) :
    average z w S k x x =
      (((∑ B ∈ S.powersetCard k with x ∈ B, nodeWeight z w B) / totalWeight z w S k : ℝ) : ℂ) := by
  have hx' := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw x hx))
  rw [average, div_self hx', mul_one, Complex.ofReal_div, cast_sum]
  congr 1
  refine sum_congr rfl ?_
  intro B hB
  obtain ⟨hb, h⟩ := mem_filter.mp hB
  rw [eval_basis_self (hz.mono (coe_subset.mpr (mem_powersetCard.mp hb).1)) h, mul_one]

/-- The interpolation average is Hermitian on the original nodes. -/
theorem average_conj (hz : Set.InjOn z S) (hw : ∀ i ∈ S, 0 < w i)
    (hx : x ∈ S) (hy : y ∈ S) :
    average z w S k x y = conj (average z w S k y x) := by
  by_cases hne : x = y
  · subst y
    rw [average_self hz hw hx, Complex.conj_ofReal]
  have hx' := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw x hx))
  have hy' := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw y hy))
  have h := weightedSum_balance z w k hx hy hne
  rw [← Real.sq_sqrt (hw x hx).le, ← Real.sq_sqrt (hw y hy).le,
    Complex.ofReal_pow, Complex.ofReal_pow] at h
  rw [average, average, map_mul, map_div₀, map_div₀, Complex.conj_ofReal, Complex.conj_ofReal,
    Complex.conj_ofReal, div_mul_eq_mul_div, div_mul_eq_mul_div, mul_div_assoc',
    mul_div_assoc']
  exact congrArg (· / (totalWeight z w S k : ℂ)) ((div_eq_div_iff hy' hx').mpr
    (by simpa only [pow_two, mul_assoc] using h))

/-- A node outside the sample set contributes a zero column. -/
theorem average_eq_zero (hy : y ∉ S) :
    average z w S k x y = 0 := by
  have he : ((S.powersetCard k).filter fun B => y ∈ B) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro B h
    obtain ⟨hb, hyb⟩ := mem_filter.mp h
    exact hy ((mem_powersetCard.mp hb).1 hyb)
  rw [average, weightedSum, he, sum_empty, zero_div, zero_mul]

private theorem weightedSum_reproduce (hz : Set.InjOn z S) (w : ι → ℝ)
    {p : Polynomial ℂ} (hp : p.natDegree < k) (x : ι) :
    ∑ y ∈ S, weightedSum z w S k x y * p.eval (z y) =
      (totalWeight z w S k : ℂ) * p.eval (z x) := by
  simp_rw [weightedSum, sum_filter, sum_mul, ite_mul, zero_mul]
  rw [sum_comm, totalWeight, cast_sum, sum_mul]
  refine sum_congr rfl ?_
  intro B hB
  obtain ⟨hs, hc⟩ := mem_powersetCard.mp hB
  have hd : p.degree < (B.card : WithBot ℕ) := by
    rw [hc]
    exact degree_le_natDegree.trans_lt (by exact_mod_cast hp)
  have e := congrArg (Polynomial.eval (z x)) (eq_interpolate (hz.mono (coe_subset.mpr hs)) hd)
  rw [interpolate_apply, eval_finsetSum] at e
  simp only [eval_mul, eval_C] at e
  rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hs, e, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

/-- Reproduction of all polynomials of degree below `k` in the scaled
coordinates. The evaluation point need not lie in the sample set. -/
theorem average_reproduce (hz : Set.InjOn z S) (hw : ∀ i ∈ S, 0 < w i) (hk : k ≤ S.card)
    {p : Polynomial ℂ} (hp : p.natDegree < k) (x : ι) :
    ∑ y ∈ S, average z w S k x y * ((Real.sqrt (w y) : ℂ) * p.eval (z y)) =
      (Real.sqrt (w x) : ℂ) * p.eval (z x) := by
  have hZ := Complex.ofReal_ne_zero.mpr (totalWeight_pos hz hw hk).ne'
  calc
    _ = ((∑ y ∈ S, weightedSum z w S k x y * p.eval (z y)) / (totalWeight z w S k : ℂ)) *
        (Real.sqrt (w x) : ℂ) := by
      rw [div_eq_mul_inv, sum_mul, sum_mul]
      refine sum_congr rfl ?_
      intro y hy
      have hy' := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (hw y hy))
      rw [average, mul_assoc, ← mul_assoc ((Real.sqrt (w x) : ℂ) / _),
        div_mul_cancel₀ _ hy', div_eq_mul_inv]
      ring
    _ = _ := by
      rw [weightedSum_reproduce hz w hp, mul_div_cancel_left₀ _ hZ, mul_comm]

/-- Each column is the evaluation of a polynomial of degree below `k`,
multiplied pointwise by the square root of the node mass. -/
theorem average_column (hz : Set.InjOn z S) (w : ι → ℝ) (hk : 0 < k) (y : ι) :
    ∃ p : Polynomial ℂ, p.natDegree < k ∧
      ∀ x, average z w S k x y = (Real.sqrt (w x) : ℂ) * p.eval (z x) := by
  refine ⟨C ((totalWeight z w S k : ℂ)⁻¹ * (Real.sqrt (w y) : ℂ)⁻¹) *
    ∑ B ∈ S.powersetCard k with y ∈ B, C (nodeWeight z w B : ℂ) * Lagrange.basis B z y,
    ?_, ?_⟩
  · refine lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans
      (natDegree_sum_le_of_forall_le _ _ ?_)) (Nat.sub_lt hk Nat.one_pos)
    intro B hB
    obtain ⟨hb, hy⟩ := mem_filter.mp hB
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp hb
    apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_basis (hz.mono (coe_subset.mpr hs)) hy, hc]
  · intro x
    rw [average, weightedSum, eval_mul, eval_C, eval_finsetSum]
    simp only [eval_mul, eval_C, div_eq_mul_inv]
    ring

end Lagrange
