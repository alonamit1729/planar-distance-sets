module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Counting shifts of half-open grids intersecting a box

On each axis the possible cell indices between two endpoints form an integer
interval. Multiplying its cardinality estimates gives a bound independent of
the relative positions of the two grids. No divisibility of the widths is
required.
-/

@[expose] public section

open Finset

variable {I X : Type*}

/-- Coordinate labels of a translated half-open grid of side `δ`. -/
noncomputable def Real.gridIndex (a : I → ℝ) (δ : ℝ) (v : I → ℝ) : I → ℤ :=
  fun i => ⌊(v i - a i) / δ⌋

/-- The integer label represents the half-open interval anchored at its lower endpoint. -/
theorem Real.gridIndex_eq_iff {a v : I → ℝ} {δ : ℝ} (hδ : 0 < δ) {k : I → ℤ} :
    Real.gridIndex a δ v = k ↔ ∀ i,
      a i + k i * δ ≤ v i ∧ v i < a i + (k i + 1 : ℝ) * δ := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rw [Real.gridIndex, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ]
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h,h'⟩
    exact ⟨by linarith, by linarith⟩

private theorem floor_interval_card {u v : ℝ} (h : u ≤ v) :
    ((Icc ⌊u⌋ ⌊v⌋).card : ℝ) ≤ v - u + 2 := by
  have hh : ⌊u⌋ ≤ ⌊v⌋ + 1 := (Int.floor_mono h).trans (by omega)
  rw [← Int.cast_natCast, Int.card_Icc_of_le _ _ hh, Int.cast_sub, Int.cast_add, Int.cast_one]
  linarith only [Int.floor_le v, Int.lt_floor_add_one u]

namespace Finset

variable [Fintype I] [DecidableEq I]

/-- A box of side `w` meets at most `(w/δ + 2)^d` cells of a translated
grid of side `δ` on any finite point set. The box may include its boundary. -/
theorem card_image_gridIndex_le (s : Finset X) (z : X → I → ℝ) (a l : I → ℝ)
    {δ w : ℝ} (hδ : 0 < δ) (hw : 0 ≤ w)
    (h : ∀ x ∈ s, ∀ i, l i ≤ z x i ∧ z x i ≤ l i + w) :
    ((s.image fun x => Real.gridIndex a δ (z x)).card : ℝ) ≤ (w / δ + 2) ^ Fintype.card I := by
  let u i := (l i - a i) / δ
  let t := fun i => Icc ⌊u i⌋ ⌊u i + w / δ⌋
  have hsub : (s.image fun x => Real.gridIndex a δ (z x)) ⊆ Fintype.piFinset t := by
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨hl,hu⟩ := h x hx i
    apply mem_Icc.mpr
    refine ⟨Int.floor_mono (div_le_div_of_nonneg_right (sub_le_sub_right hl _) hδ.le),
      Int.floor_mono ?_⟩
    unfold u
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) hδ.le
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  rw [Fintype.card_piFinset, Nat.cast_prod, ← card_univ, ← prod_const]
  apply prod_le_prod₀ (fun i _ => Nat.cast_nonneg _)
  intro i _
  exact (floor_interval_card (le_add_of_nonneg_right
    (div_nonneg hw hδ.le) : u i ≤ u i + w / δ)).trans_eq (by linarith)

/-- Any single cell of one grid meets a bounded number of cells of
another, even when the origins are unrelated. -/
theorem card_image_gridIndex_filter_le (s : Finset X) (z : X → I → ℝ) (a b : I → ℝ)
    {δ w : ℝ} (hδ : 0 < δ) (hw : 0 < w) (k : I → ℤ) :
    (((s.filter fun x => Real.gridIndex b w (z x) = k).image
      fun x => Real.gridIndex a δ (z x)).card : ℝ) ≤ (w / δ + 2) ^ Fintype.card I := by
  refine card_image_gridIndex_le _ z a (fun i => b i + k i * w) hδ hw.le ?_
  intro x hx i
  obtain ⟨hl,hu⟩ := (Real.gridIndex_eq_iff hw).mp (mem_filter.mp hx).2 i
  exact ⟨hl, by linarith⟩

end Finset
