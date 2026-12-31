module

public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

/-!
# Selecting a radius by the mass of a finite sample

Use the least eligible radius among pairs of sample points. A smaller
ball at an arbitrary center can be recentered on a sample point at a
cost of at most a factor two in radius.
-/

public section

namespace Finset

/-- In an injective finite metric sample, any real count threshold above
one and at most the sample size is achieved by a positive-radius closed
ball. Every closed ball of one quarter the radius has smaller count,
even when its center need not be a sample point. -/
theorem exists_mass_radius {Y E : Type*} [MetricSpace E]
    (S : Finset Y) (Z : Y → E) (hZ : Function.Injective Z)
    {m : ℝ} (hm : 1 < m) (hs : m ≤ (S.card : ℝ)) :
    ∃ c : E, ∃ r : ℝ, 0 < r ∧ m ≤ ((S.filter fun x => dist (Z x) c ≤ r).card : ℝ) ∧
      ∀ b : E, ((S.filter fun x => dist (Z x) b ≤ r/4).card : ℝ) < m := by
  let B := fun (b : E) (r : ℝ) => S.filter fun x => dist (Z x) b ≤ r
  let R := fun p : Y × Y => dist (Z p.2) (Z p.1)
  let P := (S ×ˢ S).filter fun p => m ≤ ((B (Z p.1) (R p)).card : ℝ)
  have hmp := zero_lt_one.trans hm
  have hne : S.Nonempty := card_pos.mp (Nat.cast_pos.mp (hmp.trans_le hs))
  have hP : P.Nonempty := by
    obtain ⟨x,hx⟩ := hne
    obtain ⟨y,hy,hmax⟩ := S.exists_max_image (fun z => dist (Z z) (Z x)) ⟨x,hx⟩
    refine ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,?_⟩⟩
    exact hs.trans (Nat.cast_le.mpr (card_le_card fun z hz => mem_filter.mpr ⟨hz,hmax z hz⟩))
  obtain ⟨p,hp,hmin⟩ := P.exists_min_image R hP
  have hmass := (mem_filter.mp hp).2
  have hr : 0 < R p := by
    by_contra! h
    have hzero (x) (hx : x ∈ B (Z p.1) (R p)) : x = p.1 :=
      hZ (dist_eq_zero.mp (le_antisymm ((mem_filter.mp hx).2.trans h) dist_nonneg))
    have hcard : (B (Z p.1) (R p)).card ≤ 1 :=
      card_le_one.mpr fun x hx y hy => (hzero x hx).trans (hzero y hy).symm
    exact hm.not_ge (hmass.trans (by exact_mod_cast hcard))
  refine ⟨Z p.1,R p,hr,hmass,?_⟩
  intro b
  by_contra! h
  let A := B b (R p / 4)
  have ha : A.Nonempty := card_pos.mp (Nat.cast_pos.mp (hmp.trans_le h))
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy,hmax⟩ := A.exists_max_image (fun z => dist (Z z) (Z x)) ⟨x,hx⟩
  have hxy : (x,y) ∈ P := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hy).1⟩,?_⟩
    refine h.trans (Nat.cast_le.mpr (card_le_card ?_))
    exact fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,hmax z hz⟩
  have hd : R (x,y) ≤ R p / 4 + R p / 4 := by
    refine (dist_triangle (Z y) b (Z x)).trans (add_le_add (mem_filter.mp hy).2 ?_)
    rw [dist_comm]
    exact (mem_filter.mp hx).2
  linarith only [hr,hmin _ hxy,hd]

end Finset
