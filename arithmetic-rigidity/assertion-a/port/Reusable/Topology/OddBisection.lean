module
import Reusable.Topology.BorsukUlam
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Lattice
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset

/-!
# Simultaneous finite bisection from the odd-map zero principle

The score for a strict positive majority is a sum of products of positive
parts. This avoids tie choices, perturbed samples, or any continuity
assumption on the finite data index. Subtracting the antipodal score
produces a continuous odd map.
-/

public section
namespace Real
open Finset

private noncomputable def majority {X : Type} (s : Finset X) (v : X → ℝ) : ℝ :=
  ∑ t ∈ s.powerset.filter (fun t => s.card < 2 * t.card), ∏ i ∈ t, max 0 (v i)

private theorem majority_pos {X : Type} (s : Finset X) (v : X → ℝ) :
    0 < majority s v ↔ s.card < 2 * (s.filter fun i => 0 < v i).card := by
  unfold majority
  rw [sum_pos_iff_of_nonneg (fun _ _ => prod_nonneg fun _ _ => le_max_left _ _)]
  constructor
  · rintro ⟨t,ht,hpos⟩
    obtain ⟨hsub,hsize⟩ := mem_filter.mp ht
    refine lt_of_lt_of_le hsize (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro i hi
    refine mem_filter.mpr ⟨mem_powerset.mp hsub hi, ?_⟩
    by_contra! hn
    exact hpos.ne' (prod_eq_zero hi (max_eq_left hn))
  · intro h
    refine ⟨s.filter (fun i => 0 < v i), mem_filter.mpr
      ⟨mem_powerset.mpr (filter_subset _ _), h⟩, prod_pos ?_⟩
    intro i hi
    exact lt_max_of_lt_right (mem_filter.mp hi).2

private theorem balanced {X : Type} (s : Finset X) (v w : X → ℝ)
    (h : ∀ i, w i = - v i) (he : majority s v = majority s w) :
    2 * (s.filter fun i => 0 < v i).card ≤ s.card ∧
      2 * (s.filter fun i => v i < 0).card ≤ s.card := by
  have hw : (s.filter fun i => 0 < w i) = (s.filter fun i => v i < 0) := by
    ext i
    simp [h]
  have ht := (majority_pos s v).symm.trans ((show 0 < majority s v ↔ 0 < majority s w
    by rw [he]).trans (majority_pos s w))
  rw [hw] at ht
  have hneg : (s.filter fun i => v i < 0).card ≤
      (s.filter fun i => ¬ 0 < v i).card := by
    apply card_le_card
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,hn.not_gt⟩
  have heq := card_filter_add_card_filter_not (s := s) (fun i => 0 < v i)
  omega

/-- Simultaneously bisect finitely many finite sets by the signs of
continuous odd tests. Zeros count on neither side, even if a whole set
falls on the zero locus. -/
theorem exists_bisect_odd {I J X : Type} [Fintype I] [Fintype J]
    (hn : Fintype.card J < Fintype.card I) (P : J → Finset X)
    (f : X → (I → ℝ) → ℝ) (hc : ∀ p, Continuous (f p))
    (ho : ∀ p x, f p (-x) = - f p x) :
    ∃ x, x ≠ 0 ∧ ∀ j, 2 * ((P j).filter fun p => 0 < f p x).card ≤ (P j).card ∧
      2 * ((P j).filter fun p => f p x < 0).card ≤ (P j).card := by
  let m (j : J) (x : I → ℝ) := majority (P j) fun p => f p x
  have hm (j : J) : Continuous (m j) := by
    unfold m majority
    exact continuous_finsetSum _ fun _ _ =>
      continuous_finsetProd _ fun p _ => continuous_const.max (hc p)
  let g (x : I → ℝ) (j : J) := m j x - m j (-x)
  have hg : Continuous g := continuous_pi fun j =>
    (hm j).sub ((hm j).comp continuous_neg)
  have hg' (x) : g (-x) = -g x := by
    funext j
    simp [g]
  obtain ⟨x, hx, he⟩ := hg.exists_ne_zero_of_odd hg' (by
    simpa only [Module.finrank_fintype_fun_eq_card] using hn)
  refine ⟨x, hx, fun j => balanced (P j) (fun p => f p x) (fun p => f p (-x))
    (fun p => ho p x) ?_⟩
  exact sub_eq_zero.mp (congrFun he j)

end Real
