module
public import Reusable.Combinatorics.ComplexIncidenceCore
import Reusable.Combinatorics.IncidenceScale
import Reusable.Combinatorics.BipartiteCore
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Complex point-line incidences via weighted polynomial interpolation -/

public section
namespace Complex
open Finset

/-- The Szemerédi–Trotter inequality for arbitrary complex points and
nonvertical complex lines. Lines are encoded by slope and intercept.
There is no generic position condition on the points. -/
theorem graph_incidence_le (P L : Finset (ℂ × ℂ)) :
    (∑ a ∈ L, ((P.filter fun y => y.2 = a.1 * y.1 + a.2).card : ℝ)) ≤
      32 * (((P.card : ℝ) * L.card) ^ (2 / 3 : ℝ) + P.card + L.card) := by
  rcases P.eq_empty_or_nonempty with h|hp
  · rw [h]
    simp only [filter_empty,card_empty,Nat.cast_zero,sum_const_zero]
    positivity
  rcases L.eq_empty_or_nonempty with h|hl
  · rw [h,sum_empty]
    positivity
  let I := ∑ a ∈ L, ((P.filter fun y => y.2 = a.1 * y.1 + a.2).card : ℝ)
  have hn : (0:ℝ) < P.card := by exact_mod_cast card_pos.mpr hp
  have hm : (0:ℝ) < L.card := by exact_mod_cast card_pos.mpr hl
  by_contra! h
  obtain ⟨hr,t,ht,hlo,hhi⟩ := Real.exists_incidence_scale hm hn h
  let r := I / (3 * (P.card:ℝ))
  let s := I / (3 * (L.card:ℝ))
  change 1 < r at hr
  change 4 * (t:ℝ) ≤ s at hlo
  change 32 * (L.card:ℝ) < t * r^2 at hhi
  have hi : 0 < I := by
    have hb : 3 * (P.card:ℝ) * 1 < I := (lt_div_iff₀' (by positivity : (0:ℝ) < 3 * P.card)).mp hr
    exact (by positivity : (0:ℝ) < 3 * P.card * 1).trans hb
  have hi' : r * (P.card:ℝ) + s * L.card < I := by
    have e : r * (P.card:ℝ) + s * L.card = 2 * I / 3 := by
      unfold r s
      field_simp
      ring
    linarith only [e,hi]
  let R := fun y a : ℂ × ℂ => y.2 = a.1 * y.1 + a.2
  obtain ⟨A,_,B,hsub,_,hb,h₁,h₂⟩ := P.exists_bipartite_core L R
    (zero_le_one.trans hr.le) ((by positivity : 0 ≤ 4 * (t:ℝ)).trans hlo) hi'
  let z := fun i : A => i.val.1
  let w := fun i : A => i.val.2
  have hiA : Function.Injective (fun i => (z i,w i)) := Subtype.val_injective
  have dc (i : A) : r ≤ ((B.filter fun a => w i = a.1 * z i + a.2).card : ℝ) :=
    (h₁ i i.property).le
  have ds (a) (ha : a ∈ B) : 4*t ≤ (univ.filter fun i => w i = a.1 * z i + a.2).card := by
    change 4*t ≤ (A.attach.filter fun i => R i.val a).card
    rw [filter_attach (fun i => R i a),card_map,card_attach]
    exact_mod_cast hlo.trans (h₂ a ha).le
  have hc := graph_incidence_core z w B hiA hb hr ht dc ds
  exact hhi.not_ge (hc.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card hsub)) (by norm_num)))

end Complex
