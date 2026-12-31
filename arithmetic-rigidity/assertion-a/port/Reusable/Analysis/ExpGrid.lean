module

public import Reusable.Analysis.ExpReweight
public import Reusable.Analysis.ComplexPiGrid
public import Reusable.Analysis.GridLogCount
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Rectangular grids in a product of complex lines

Use real and imaginary bins independently. The coarsest side length
controls the four-point error and the finest side controls the count.
-/
public section
open Finset Real ContinuousLinearMap
namespace Complex
variable {ι : Type*} [Fintype ι]

/-- Integer cell coordinates with side lengths `Real.exp (-a i)`. -/
@[expose] noncomputable def expGrid (a : ι → ℝ) (x : ι → ℂ) : ι × Bool → ℤ :=
  gridIndex 0 1 (piRealify (expWeight a x))

/-- Equal label differences approximate equal displacements in sup norm. -/
theorem norm_sub_sub_le_of_expGrid_sub_eq (a : ι → ℝ) {F : ℝ}
    (ha : ∀ i, F ≤ a i) (x s y t : ι → ℂ)
    (he : expGrid a x - expGrid a s = expGrid a y - expGrid a t) :
    ‖(x - s) - (y - t)‖ ≤ Real.exp (-F) * 4 := by
  have h := norm_sub_sub_le_of_gridIndex_sub_eq
    (expWeight a x) (expWeight a s) (expWeight a y) (expWeight a t) he
  rw [← map_sub,← map_sub,← map_sub] at h
  have h' := norm_expWeight_apply_le (-a) (A := -F) (fun i => neg_le_neg (ha i))
    (expWeight a ((x-s)-(y-t)))
  rw [expWeight_neg_cancel] at h'
  exact h'.trans (mul_le_mul_of_nonneg_left h (exp_pos _).le)

/-- The count is uniform over observations in a fixed sup ball. -/
theorem card_image_expGrid_le {Y : Type*} [DecidableEq ι]
    (S : Finset Y) (a : ι → ℝ) (v : Y → ι → ℂ)
    {B A : ℝ} (hBA : 0 ≤ B + A) (ha : ∀ i, a i ≤ A)
    (hv : ∀ y ∈ S, ‖v y‖ ≤ Real.exp B) :
    ((S.image fun y => expGrid a (v y)).card : ℝ) ≤
      Real.exp (2 * (Fintype.card ι : ℝ) * (Real.log 4 + (B + A))) := by
  by_cases hs : S.Nonempty
  · apply (log_le_iff_le_exp (Nat.cast_pos.mpr (card_pos.mpr (hs.image _)))).mp
    have h₀ := log_card_image_gridIndex_le S
      (fun y => ⇑(piRealify (expWeight a (v y)))) 0
      (show 0 ≤ B + A + 0 by simpa using hBA) (by
        intro y hy i
        apply (abs_piRealify_apply_le _ i).trans
        apply (norm_expWeight_apply_le a ha (v y)).trans
        rw [add_comm B,Real.exp_add]
        exact mul_le_mul_of_nonneg_left (hv y hy) (exp_pos _).le)
    simpa only [neg_zero,Real.exp_zero,add_zero,Fintype.card_prod,Fintype.card_bool,
      Nat.cast_mul,Nat.cast_ofNat,mul_comm (Fintype.card ι : ℝ) 2,expGrid] using h₀
  · rw [not_nonempty_iff_eq_empty.mp hs,image_empty,card_empty,Nat.cast_zero]
    exact (exp_pos _).le

end Complex
