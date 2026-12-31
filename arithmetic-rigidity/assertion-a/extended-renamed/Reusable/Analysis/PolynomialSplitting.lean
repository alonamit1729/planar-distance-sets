module

public import Mathlib.Algebra.Module.Defs
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Topology.Algebra.Order.Polynomial

/-!
# Additive splittings of functions polynomial on lines

A nowhere-zero function with no nontrivial periods is assumed to split
multiplicatively along an additive projection. Any direction along which
the growth on each line is subquartic must belong to one of the summands.
The projection only needs to commute with natural multiples.
-/

public section

open Filter Polynomial
open scoped Topology

namespace Polynomial

/-- A polynomial over a field that has two distinct values but no zero
must have degree at least two. -/
theorem two_le_natDegree_of_eval_ne {K : Type*} [Field K] {p : K[X]}
    (hp : ∀ t, p.eval t ≠ 0) {x y : K} (hxy : p.eval x ≠ p.eval y) :
    2 ≤ p.natDegree := by
  by_contra! hdeg
  obtain ⟨a, b, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one (show p.natDegree ≤ 1 by omega)
  by_cases ha : a = 0
  · simp [ha] at hxy
  · apply hp (-b / a)
    rw [eval_add, eval_mul, eval_C, eval_X, eval_C, mul_div_cancel₀ _ ha, neg_add_cancel]

end Polynomial

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [TopologicalSpace K] [OrderTopology K]

private theorem no_small_product {q r s : K[X]} (hq : ∀ t, 0 < q.eval t)
    (hr : ∀ t, 0 < r.eval t) (hq' : q.eval 1 ≠ q.eval 0) (hr' : r.eval 1 ≠ r.eval 0)
    {c : K} (he : ∀ n : ℕ, s.eval (n : K) * c = q.eval (n : K) * r.eval (n : K))
    (hs : Tendsto (fun t => s.eval t / t ^ 4) atTop (𝓝 0)) : False := by
  have hqr : q * r = s * C c := by
    apply eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
    rintro _ ⟨n, rfl⟩
    simp only [Set.mem_ofPred_eq, eval_mul, eval_C, he]
  have hdiv : Tendsto (fun t => (q * r).eval t / (X ^ 4 : K[X]).eval t) atTop (𝓝 0) := by
    simpa only [hqr, eval_mul, eval_C, eval_pow, eval_X, mul_div_right_comm, zero_mul] using
      hs.mul_const c
  have hq0 : q ≠ 0 := fun h => by simpa [h] using hq 0
  have hr0 : r ≠ 0 := fun h => by simpa [h] using hr 0
  have hlt := natDegree_lt_natDegree (mul_ne_zero hq0 hr0)
    ((div_tendsto_atTop_zero_iff_degree_lt (pow_ne_zero 4 X_ne_zero)).mp hdiv)
  rw [natDegree_X_pow, natDegree_mul hq0 hr0] at hlt
  exact hlt.not_ge (add_le_add (two_le_natDegree_of_eval_ne (fun t => (hq t).ne') hq')
    (two_le_natDegree_of_eval_ne (fun t => (hr t).ne') hr'))

namespace Function

/-- For a positive function polynomial on lines and without a nonzero period, an
additive projection splitting it into a product annihilates or fixes every direction
whose translates all yield subquartic growth. No scalar linearity of the projection
is required. The two nonconstant restrictions can use different base points. -/
theorem eq_zero_or_eq_of_split {E : Type*} [AddCommGroup E] [Module K E] {p : E → K}
    (hp : ∀ z, 0 < p z) (hl : ∀ z w : E, ∃ q : Polynomial K, ∀ t : K, q.eval t = p (z + t • w))
    (hn : ∀ r : E, r ≠ 0 → ∃ x, p (x + r) ≠ p x) (T : E →+ E) (ht : ∀ x, T (T x) = T x)
    (hf : ∀ z, p z * p 0 = p (T z) * p (z - T z))
    (w : E) (hw : ∀ z, Tendsto (fun t : K => p (z + t • w) / t ^ 4) atTop (𝓝 0)) :
    T w = 0 ∨ T w = w := by
  by_contra! h
  obtain ⟨x, hx⟩ := hn (T w) h.1
  obtain ⟨y, hy⟩ := hn (w - T w) (sub_ne_zero.mpr h.2.symm)
  have hx' : p (T x + T w) ≠ p (T x) := by
    intro he
    apply hx
    apply mul_right_cancel₀ (hp 0).ne'
    rw [hf, map_add, ht, add_sub_add_right_eq_sub, he, ← hf]
  have hy' : p (y - T y + (w - T w)) ≠ p (y - T y) := by
    intro he
    apply hy
    apply mul_right_cancel₀ (hp 0).ne'
    rw [hf, map_add, map_sub, ht, sub_self, add_zero, ← sub_add_eq_add_sub, he, ← hf]
  let z := T x + (y - T y)
  have htz : T z = T x := by simp [z, ht]
  have huz : z - T z = y - T y := by
    rw [htz]
    exact add_sub_cancel_left _ _
  obtain ⟨q,hq⟩ := hl (T x) (T w)
  obtain ⟨r,hr⟩ := hl (y - T y) (w - T w)
  obtain ⟨s,hs⟩ := hl z w
  apply no_small_product (q := q) (r := r) (s := s) (c := p 0)
  · intro t
    rw [hq]
    exact hp _
  · intro t
    rw [hr]
    exact hp _
  · simpa only [hq, one_smul, zero_smul, add_zero] using hx'
  · simpa only [hr, one_smul, zero_smul, add_zero] using hy'
  · intro n
    simp only [hq, hr, hs, Nat.cast_smul_eq_nsmul]
    rw [hf, map_add, map_nsmul, add_sub_add_comm, huz, htz, nsmul_sub]
  · simpa only [hs] using hw z

end Function
