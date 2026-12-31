module

public import Application.PointBlock
public import Reusable.Order.GridOverlap
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Terminal grid covering for the entropy telescope of §§8 and 29

The last complete grid step and the terminal reference grid can have
independent shifts. Rounding the number of complete steps costs at most
`d * (2J + log 3)` in the logarithm of the covering count. All cardinalities
refer to cells actually met by the finite point set.
-/

public section

open Finset Real

namespace PriceEntropy.NestedGrid

variable {I X Y Z : Type*} [Fintype I] [DecidableEq I] [Fintype X]
  [DecidableEq Y] [DecidableEq Z]

/-- Covering hypothesis of `planar_grid_step` for two axis-parallel grids.
The only comparison of their side lengths is the upper bound on the ratio. -/
theorem terminal_cover (z : X → I → ℝ) (a b : I → ℝ) {δ w J : ℝ}
    (hδ : 0 < δ) (hw : 0 < w) (hJ : 0 ≤ J) (hr : w / δ ≤ exp (2 * J)) (k : I → ℤ) :
    (((univ.filter fun x => gridIndex b w (z x) = k).image
      fun x => gridIndex a δ (z x)).card : ℝ) ≤
        exp (Fintype.card I * (2 * J + log 3)) := by
  refine (card_image_gridIndex_filter_le univ z a b hδ hw k).trans ?_
  rw [exp_nat_mul, exp_add, exp_log (by norm_num : (0 : ℝ) < 3)]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [hr, one_le_exp (by linarith : 0 ≤ 2 * J)]) _

omit [Fintype X] in
private theorem image_card_mono {f : X → Y} {g : X → Z} (s : Finset X)
    (h : ∀ x y, g x = g y → f x = f y) : (s.image f).card ≤ (s.image g).card := by
  have he (i : ↥(s.image f)) : ∃ x ∈ s, f x = i.val := mem_image.mp i.property
  choose x hx hfx using he
  let F (i : ↥(s.image f)) : ↥(s.image g) := ⟨g (x i), mem_image_of_mem _ (hx i)⟩
  have hi : Function.Injective F := by
    intro i j hij
    apply Subtype.ext
    exact (hfx i).symm.trans ((h _ _ (congrArg Subtype.val hij)).trans (hfx j))
  exact card_le_card_of_injective hi

/-- Terminal covering for arbitrary codes of the last and reference cells.
A refinement of the last label or coarsening of the reference label is allowed.
This includes reindexing just the occupied cells of either grid. -/
theorem terminal_cover_codes (z : X → I → ℝ) (a b : I → ℝ) {δ w J : ℝ}
    (hδ : 0 < δ) (hw : 0 < w) (hJ : 0 ≤ J) (hr : w / δ ≤ exp (2 * J))
    (cell : X → Y) (last : X → Z)
    (hc : ∀ x y, gridIndex a δ (z x) = gridIndex a δ (z y) → cell x = cell y)
    (hl : ∀ x y, last x = last y → gridIndex b w (z x) = gridIndex b w (z y))
    (i : Z) :
    (((univ.filter fun x => last x = i).image cell).card : ℝ) ≤
      exp (Fintype.card I * (2 * J + log 3)) := by
  let s := univ.filter fun x => last x = i
  by_cases hs : s.Nonempty
  · obtain ⟨y,hy⟩ := hs
    have hsub : s ⊆ univ.filter fun x => gridIndex b w (z x) = gridIndex b w (z y) :=
      fun x hx => mem_filter.mpr ⟨mem_univ _, hl x y
        ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)⟩
    have hb := (image_card_mono (g := fun x => gridIndex a δ (z x)) s hc).trans
      (card_le_card (image_mono _ hsub))
    exact (Nat.cast_le.mpr hb).trans (terminal_cover z a b hδ hw hJ hr _)
  · change ((s.image cell).card : ℝ) ≤ _
    rw [not_nonempty_iff_eq_empty.mp hs, image_empty, card_empty, Nat.cast_zero]
    exact (exp_pos _).le

/-- At the last complete scale `exp (-2mJ)` the covering bound follows
from the upper rounding inequality on `T` alone. The reference scale is
`exp (-T)`. -/
theorem terminal_cover_steps (z : X → I → ℝ) (a b : I → ℝ) {T J : ℝ} {m : ℕ}
    (hJ : 0 ≤ J) (ht : T ≤ 2 * ((m : ℝ) + 1) * J) (i : I → ℤ) :
    (((univ.filter fun x => gridIndex b (exp (-(2 * m * J))) (z x) = i).image
      fun x => gridIndex a (exp (-T)) (z x)).card : ℝ) ≤
        exp (Fintype.card I * (2 * J + log 3)) := by
  refine terminal_cover z a b (exp_pos _) (exp_pos _) hJ ?_ i
  rw [← exp_sub, exp_le_exp]
  linarith

set_option synthInstance.maxSize 4096 in
/-- For `r` paired blocks the logarithmic cover cost is at most `16rJ` when
`J ≥ 1`, uniformly over all orderings of real and complex fields. -/
theorem terminal_cover_cost_le (K : ℕ → Type) [∀ n, RCLike (K n)] (r : ℕ)
    {J : ℝ} (hJ : 1 ≤ J) :
    (Module.finrank ℝ (TangentSum K r) : ℝ) * (2 * J + log 3) ≤ 16 * r * J := by
  have h := past_dimension_le K r
  rw [paired_dimension, Nat.cast_mul, Nat.cast_ofNat] at h
  have hd : (Module.finrank ℝ (TangentSum K r) : ℝ) ≤ 4 * r := by linarith
  have hu : 2 * J + log 3 ≤ 4 * J := by
    linarith only [hJ, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
  rw [mul_comm _ (2 * J + log 3)]
  exact (mul_le_mul hu hd (Nat.cast_nonneg _) (by positivity)).trans_eq
    (by ring)

end PriceEntropy.NestedGrid
