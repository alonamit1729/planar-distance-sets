module

public import Reusable.LinearAlgebra.WeightedRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Dimension bounds from local reconstruction on a linear hypergraph

Each block supplies rows reconstructing the coordinates on it, using only
that block. Remove the diagonal of the aggregate matrix and rescale each
row to recover the identity on the given subspace. Distinct blocks may
meet, but a pair of distinct coordinates cannot occur in two blocks, so
the off-diagonal squared norms add with no cross terms.
-/

public section

namespace Submodule
open Finset Module

variable {𝕜 ι κ : Type*} [RCLike 𝕜]

private theorem sparse_row_bound (s : Finset κ) (f : κ → 𝕜)
    (h : ∀ l ∈ s, ∀ k ∈ s, f l ≠ 0 → f k ≠ 0 → l = k) :
    ‖∑ l ∈ s, f l‖ ^ 2 ≤ ∑ l ∈ s, ‖f l‖ ^ 2 := by
  by_cases hz : ∀ l ∈ s, f l = 0
  · rw [sum_eq_zero hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    exact sum_nonneg fun _ _ => sq_nonneg _
  push Not at hz
  obtain ⟨k,hk,hne⟩ := hz
  rw [sum_eq_single_of_mem k hk fun l hl h₀ =>
    by_contra fun hn => h₀ (h l hl k hk hn hne)]
  exact single_le_sum (f := fun l => ‖f l‖ ^ 2) (fun _ _ => sq_nonneg _) hk

variable [Fintype ι] [DecidableEq ι]

/-- A fixed subspace reconstructed on blocks of a linear hypergraph has
dimension at most the total squared row norm divided by the squared gap
from the aggregate diagonal to the incidence count. The blocks need not
carry orthogonal projections. -/
theorem finrank_le_of_local_rows (W : Submodule 𝕜 (ι → 𝕜)) (L : Finset κ)
    (S : κ → Finset ι) (a : κ → ι → ι → 𝕜) {r : ℝ} (hr : 0 < r)
    (hpair : ∀ i j, i ≠ j → ∀ l ∈ L.filter (fun t => i ∈ S t),
      ∀ k ∈ L.filter (fun t => i ∈ S t), j ∈ S l → j ∈ S k → l = k)
    (hfix : ∀ l ∈ L, ∀ v ∈ W, ∀ i ∈ S l, v i = ∑ j, a l i j * v j)
    (hsupp : ∀ l ∈ L, ∀ i ∈ S l, ∀ j ∉ S l, a l i j = 0)
    (hgap : ∀ i, r ≤ ‖((L.filter (fun l => i ∈ S l)).card : 𝕜) -
      ∑ l ∈ L.filter (fun t => i ∈ S t), a l i i‖) :
    (finrank 𝕜 W : ℝ) ≤ (∑ l ∈ L, ∑ i ∈ S l, ∑ j, ‖a l i j‖ ^ 2) / r ^ 2 := by
  let I := fun i => L.filter (fun t => i ∈ S t)
  let B := fun i j => ∑ l ∈ I i, a l i j
  let D := fun i => ((I i).card : 𝕜) - B i i
  let A := fun i j => (B i j - if j = i then B i i else 0) / D i
  have hn (i) : D i ≠ 0 := norm_pos_iff.mp (hr.trans_le (hgap i))
  have fixed (v) (hv : v ∈ W) (i) : v i = ∑ j, A i j * v j := by
    have agg : (∑ j, B i j * v j) = ((I i).card : 𝕜) * v i := by
      simp only [B, sum_mul]
      rw [sum_comm]
      calc
        _ = ∑ _l ∈ I i, v i := by
          refine sum_congr rfl fun l hl => ?_
          obtain ⟨hl',hi⟩ := mem_filter.mp hl
          exact (hfix l hl' v hv i hi).symm
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    simp only [A, div_mul_eq_mul_div, ← sum_div, sub_mul, sum_sub_distrib, ite_mul,
      zero_mul, sum_ite_eq', mem_univ, ite_true, agg]
    rw [← sub_mul, mul_div_cancel_left₀ _ (hn i)]
  have sq (i j) : ‖A i j‖ ^ 2 * r ^ 2 ≤ ∑ l ∈ I i, ‖a l i j‖ ^ 2 := by
    calc
      _ ≤ ‖A i j‖ ^ 2 * ‖D i‖ ^ 2 := mul_le_mul_of_nonneg_left
        ((sq_le_sq₀ hr.le (norm_nonneg _)).mpr (hgap i)) (sq_nonneg _)
      _ = ‖B i j - if j = i then B i i else 0‖ ^ 2 := by
        rw [← mul_pow, ← norm_mul, show A i j * D i = _ from div_mul_cancel₀ _ (hn i)]
      _ ≤ _ := by
        by_cases he : i = j
        · subst j
          rw [ite_eq_left rfl, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
          exact sum_nonneg fun _ _ => sq_nonneg _
        rw [ite_eq_right (Ne.symm he), sub_zero]
        apply sparse_row_bound (I i) (fun l => a l i j)
        intro l hl k hk hl' hk'
        apply hpair i j he l hl k hk
        · exact by_contra fun hj =>
            hl' (hsupp l (mem_filter.mp hl).1 i (mem_filter.mp hl).2 j hj)
        · exact by_contra fun hj =>
            hk' (hsupp k (mem_filter.mp hk).1 i (mem_filter.mp hk).2 j hj)
  rw [le_div_iff₀ (sq_pos_of_pos hr)]
  refine (mul_le_mul_of_nonneg_right (W.finrank_le_sum_sq_norm_of_fixed A fixed)
    (sq_nonneg r)).trans ?_
  simp only [sum_mul]
  refine (sum_le_sum fun i _ => sum_le_sum fun j _ => sq i j).trans_eq ?_
  calc
    _ = ∑ i, ∑ l ∈ L, if i ∈ S l then ∑ j, ‖a l i j‖ ^ 2 else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm, ← sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← sum_filter]
      simp

/-- If every coordinate belongs to at least `r` blocks and the aggregate
diagonal norm is at most three quarters of its incidence count, the local
squared norm budget `d` yields a dimension bound with constant 16. -/
theorem finrank_le_of_line_projections (W : Submodule 𝕜 (ι → 𝕜)) (L : Finset κ)
    (S : κ → Finset ι) (a : κ → ι → ι → 𝕜) {r d : ℝ} (hr : 0 < r)
    (hcover : ∀ i, r ≤ ((L.filter (fun l => i ∈ S l)).card : ℝ))
    (hpair : ∀ i j, i ≠ j → ∀ l ∈ L.filter (fun t => i ∈ S t),
      ∀ k ∈ L.filter (fun t => i ∈ S t), j ∈ S l → j ∈ S k → l = k)
    (hfix : ∀ l ∈ L, ∀ v ∈ W, ∀ i ∈ S l, v i = ∑ j, a l i j * v j)
    (hsupp : ∀ l ∈ L, ∀ i ∈ S l, ∀ j ∉ S l, a l i j = 0)
    (hdiag : ∀ i, ‖∑ l ∈ L.filter (fun t => i ∈ S t), a l i i‖ ≤
      3 / 4 * ((L.filter (fun l => i ∈ S l)).card : ℝ))
    (hbudget : ∀ l ∈ L, (∑ i ∈ S l, ∑ j, ‖a l i j‖ ^ 2) ≤ d) :
    (finrank 𝕜 W : ℝ) ≤ 16 * L.card * d / r ^ 2 := by
  have hr' : 0 < r / 4 := by linarith
  refine (W.finrank_le_of_local_rows L S a hr' hpair hfix hsupp ?_).trans ?_
  · intro i
    refine le_trans ?_ (norm_sub_norm_le _ _)
    rw [RCLike.norm_natCast]
    linarith [hcover i, hdiag i]
  calc
    _ ≤ (∑ _l ∈ L, d) / (r / 4) ^ 2 :=
      div_le_div_of_nonneg_right (sum_le_sum hbudget) (sq_nonneg _)
    _ = _ := by
      rw [sum_const, nsmul_eq_mul]
      ring

end Submodule
