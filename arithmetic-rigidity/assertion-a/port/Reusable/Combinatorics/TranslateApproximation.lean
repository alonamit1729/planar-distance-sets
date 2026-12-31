module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Accumulation of errors shared by several translates

Compare every translate to a common function on all translates of
one finite test set. The resulting differences can be added with a
linear error cost. Only the initial test set is needed in the conclusion.
-/

public section
open scoped Pointwise
namespace Finset
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- If translates of a function by elements of U admit a common approximation
over every translate of X, a sum of m differences moves the original function
by at most 2m times the error in the sum of absolute values over X. -/
theorem sum_abs_sub_le_of_translate_approx (X U : Finset G) (g h : G → ℝ)
    {δ : ℝ} (ha : ∀ u ∈ U, ∀ b : G, ∑ x ∈ X, |g (x+b+u) - h (x+b)| ≤ δ)
    (m : ℕ) {w : G} (hw : w ∈ m • (U-U)) :
    ∑ x ∈ X, |g (x+w) - g x| ≤ 2 * m * δ := by
  induction m generalizing w with
  | zero =>
    rw [zero_smul,mem_zero] at hw
    simp [hw]
  | succ m ih =>
    rw [succ_nsmul] at hw
    obtain ⟨z,hz,d,hd,rfl⟩ := mem_add.mp hw
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_sub.mp hd
    have h₁ := ha u hu (z-v)
    have h₂ := ha v hv (z-v)
    calc
      _ ≤ ∑ x ∈ X, ((|g (x+(z-v)+u) - h (x+(z-v))| +
          |g (x+(z-v)+v) - h (x+(z-v))|) + |g (x+z) - g x|) := by
        refine sum_le_sum fun x _ => ?_
        have he : x + (z-v) + v = x + z := by abel
        have he' : x + (z-v) + u = x + (z+(u-v)) := by abel
        rw [he,he',abs_sub_comm (g (x+z)) (h _)]
        exact (abs_sub_le _ (g (x+z)) _).trans
          (add_le_add_left (abs_sub_le _ _ _) _)
      _ ≤ δ + δ + 2 * m * δ := by
        rw [sum_add_distrib,sum_add_distrib]
        exact add_le_add (add_le_add h₁ h₂) (ih hz)
      _ = _ := by push_cast; ring

/-- A function equal to one on X, vanishing outside S, and admitting
a common approximation as above forces all m-fold sums of differences
into S − X. -/
theorem nsmul_sub_subset_of_translate_approx (X U S : Finset G) (g h : G → ℝ)
    (hg : ∀ x ∈ X, g x = 1) (hs : ∀ t, t ∉ S → g t = 0)
    {δ : ℝ} (ha : ∀ u ∈ U, ∀ b : G, ∑ x ∈ X, |g (x+b+u) - h (x+b)| ≤ δ)
    (m : ℕ) (hm : 2 * m * δ < X.card) :
    m • (U-U) ⊆ S - X := by
  intro w hw
  have ht := (sum_abs_sub_le_of_translate_approx X U g h ha m hw).trans_lt hm
  by_contra hn
  have he : ∀ x ∈ X, |g (x+w) - g x| = 1 := by
    intro x hx
    have ho : x+w ∉ S := fun hi => hn (mem_sub.mpr ⟨_,hi,x,hx,by abel⟩)
    rw [hs _ ho,hg x hx,zero_sub,abs_neg,abs_one]
  rw [sum_congr rfl he,sum_const,nsmul_eq_mul,mul_one] at ht
  exact ht.false

end Finset
