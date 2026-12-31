module

public import Reusable.LinearAlgebra.SamplingRows
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-!
# Simultaneous diameter control from sparse separated pairs

A finite family of linear functionals may have different exceptional
pairs for each functional. Select a norming subfamily before discarding
points, so the loss depends only on the ambient dimension.
-/

public section

namespace Finset

/-- If each row separates fewer than `b * |E|` ordered pairs at scale
`s`, deleting at most `b` points for each ambient coordinate suffices
to bound all the projected diameters simultaneously. No rank assumption
on the rows or injectivity assumption on the sample is needed. -/
theorem exists_subset_diameter_of_few_far_pairs {Y ι : Type*} [DecidableEq Y] [Fintype ι]
    (E : Finset Y) (z : Y → ι → ℂ) (S : Finset (ι → ℂ)) {s b : ℝ}
    (hs : 0 < s) (hb : 0 ≤ b)
    (hfar : ∀ a ∈ S, (((E ×ˢ E).filter fun p =>
      s ≤ ‖a ⬝ᵥ z p.1 - a ⬝ᵥ z p.2‖).card : ℝ) < b * E.card) :
    ∃ P ⊆ E, (E.card : ℝ) - P.card ≤ (Fintype.card ι : ℝ) * b ∧
      ∀ a ∈ S, ∀ x ∈ P, ∀ y ∈ P,
        ‖a ⬝ᵥ z x - a ⬝ᵥ z y‖ ≤ 2 * (2 : ℝ)^(Fintype.card ι) * s := by
  obtain ⟨T,hT,hcard,hnorm⟩ := exists_norming_rows (univ : Finset ι) S (fun a => a)
  rw [card_univ] at hcard hnorm
  have hrow (a) (ha : a ∈ T) : ∃ B : Finset Y, (B.card : ℝ) ≤ b ∧
      ∀ x ∈ E, x ∉ B → ∀ y ∈ E, y ∉ B → ‖a ⬝ᵥ z x - a ⬝ᵥ z y‖ ≤ 2 * s := by
    let D (p : Y) := E.filter fun x => s ≤ ‖a ⬝ᵥ z p - a ⬝ᵥ z x‖
    have havg : ∑ p ∈ E, ((D p).card : ℝ) < ∑ _ ∈ E, b := by
      have h := hfar a (hT ha)
      rw [card_filter,sum_product,Nat.cast_sum] at h
      rw [sum_const,nsmul_eq_mul,mul_comm]
      simpa only [D,card_filter] using h
    obtain ⟨p,_,hp⟩ := exists_lt_of_sum_lt havg
    refine ⟨D p,hp.le,?_⟩
    intro x hx hx' y hy hy'
    have hnear (u) (hu : u ∈ E) (hu' : u ∉ D p) : ‖a ⬝ᵥ z p - a ⬝ᵥ z u‖ < s :=
      lt_of_not_ge fun he => hu' (mem_filter.mpr ⟨hu,he⟩)
    have h := norm_sub_le_norm_sub_add_norm_sub (a ⬝ᵥ z x) (a ⬝ᵥ z p) (a ⬝ᵥ z y)
    rw [norm_sub_rev (a ⬝ᵥ z x) (a ⬝ᵥ z p)] at h
    exact h.trans (by linarith only [hnear x hx hx', hnear y hy hy'])
  choose! B hB hdiam using hrow
  let V := T.biUnion B
  refine ⟨E \ V, sdiff_subset, ?_, ?_⟩
  · have hsum : (E.card : ℝ) ≤ ((E \ V).card : ℝ) + V.card := by
      exact_mod_cast (card_le_card_sdiff_add_card (s := E) (t := V))
    have hV : (V.card : ℝ) ≤ (Fintype.card ι : ℝ) * b := by
      refine (Nat.cast_le.mpr (card_biUnion_le (s := T) (t := B))).trans ?_
      rw [Nat.cast_sum]
      refine (sum_le_sum hB).trans ?_
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hb
    linarith only [hsum,hV]
  intro a ha x hx y hy
  obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
  obtain ⟨hy,hy'⟩ := mem_sdiff.mp hy
  have htest (u) (hu : u ∈ T) : ‖u ⬝ᵥ (z x - z y)‖ ≤ 2 * s := by
    rw [dotProduct_sub]
    exact hdiam u hu x hx (fun h => hx' (mem_biUnion.mpr ⟨u,hu,h⟩))
      y hy (fun h => hy' (mem_biUnion.mpr ⟨u,hu,h⟩))
  rw [← dotProduct_sub]
  exact (hnorm (z x - z y) (2 * s) (mul_pos zero_lt_two hs).le htest a ha).trans
    (by linarith only [hs])

end Finset
