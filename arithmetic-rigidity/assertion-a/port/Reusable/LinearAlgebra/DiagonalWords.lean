module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Ring

/-!
# Simultaneous approximation of diagonal word orbits

A coordinate-eliminating difference of two rows preserves control on a
common set of representatives. Each step uses products one letter shorter.
No assumptions on the conditioning of the ambient coordinate frame enter.
-/
public section

open Finset
namespace Finset
variable {ι γ : Type*} [Fintype ι] [Fintype γ]

/-- All pointwise products of up to `k` of the diagonal multipliers.
This includes the identity even for an empty alphabet. -/
@[expose] noncomputable def diagonalWords (u : γ → ι → ℂ) : ℕ → Finset (ι → ℂ)
  | 0 => {1}
  | k+1 => diagonalWords u k ∪
      ((diagonalWords u k) ×ˢ univ).image (fun p => p.1 * u p.2)

/-- The empty word belongs to every level. -/
theorem one_mem_diagonalWords (u : γ → ι → ℂ) (k : ℕ) :
    1 ∈ diagonalWords u k := by
  induction k with
  | zero => simp [diagonalWords]
  | succ k ih => rw [diagonalWords]; exact mem_union_left _ ih

/-- Kill column `i` by subtracting a scalar multiple of the row.
One representative for all the words of length at most `k+1` also
serves for the resulting rows at depth `k`. -/
theorem norm_diagonalWords_residual_le {u : γ → ι → ℂ} {k : ℕ} {a x : ι → ℂ}
    {r U : ℝ}
    (h : ∀ w ∈ diagonalWords u (k+1), ‖(a*w) ⬝ᵥ x‖ ≤ r)
    (i : ι) (g : γ) (hg : ‖u g i‖ ≤ U) (w : ι → ℂ) (hw : w ∈ diagonalWords u k) :
    ‖((a*u g - u g i • a)*w) ⬝ᵥ x‖ ≤ r*(1+U) := by
  have h₁ : w ∈ diagonalWords u (k+1) := by rw [diagonalWords]; exact mem_union_left _ hw
  have h₂ : w*u g ∈ diagonalWords u (k+1) := by
    rw [diagonalWords]
    exact mem_union_right _ (mem_image.mpr ⟨(w,g),mem_product.mpr ⟨hw,mem_univ _⟩,rfl⟩)
  rw [sub_mul, mul_right_comm, mul_assoc, smul_mul_assoc,sub_dotProduct,smul_dotProduct,
    smul_eq_mul]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add (h _ h₂) (mul_le_mul hg (h _ h₁) (norm_nonneg _) ((norm_nonneg _).trans hg))).trans_eq
    (by ring)

/-- Restricting or reindexing the alphabet introduces no new words. -/
theorem diagonalWords_comp_subset {γ' : Type*} [Fintype γ'] (u : γ → ι → ℂ)
    (f : γ' → γ) (k : ℕ) : diagonalWords (u ∘ f) k ⊆ diagonalWords u k := by
  induction k with
  | zero => simp [diagonalWords]
  | succ k ih =>
    rw [diagonalWords, diagonalWords]
    intro v hv
    rcases mem_union.mp hv with hw | hw
    · exact mem_union_left _ (ih hw)
    obtain ⟨⟨w,j⟩,h,rfl⟩ := mem_image.mp hw
    exact mem_union_right _ (mem_image.mpr
      ⟨(w,f j), mem_product.mpr ⟨ih (mem_product.mp h).1, mem_univ _⟩, rfl⟩)

end Finset
