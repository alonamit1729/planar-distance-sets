module

public import Application.HighSpatial
import all Application.GraphFromIncidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Summing spatial rich-point counts over finite covers

An incident pair of distinct nonhorizontal lines determines the point.
This supplies the small multiplicity case. The same estimate is used on
the cells of a partition and on the plane classes of its zero set.
-/

public section

open Finset
namespace PriceEntropy.ComplexGraphIncidence

private theorem rich_spatial {B j : ℝ} (g : ComplexGraphIncidence B)
    (hb : 1 ≤ B) (hj : 2 ≤ j) (P : Finset (ℂ × ℝ)) (L : Finset (ℂ × ℂ))
    (hr : ∀ p ∈ P, j ≤ (through L p : ℝ)) :
    (P.card : ℝ) ≤ (4 * B) ^ 3 * (L.card : ℝ) ^ 2 / j ^ 3 +
      (4 * B) ^ 3 * L.card / j := by
  refine rich_graph_scale hb (by positivity) (by positivity) hj ?_ ?_
  · let meet (z : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ × ℝ :=
      let t := ((z.2.1 - z.1.1) / (z.1.2 - z.2.2)).re
      (z.1.1 + (t : ℂ) * z.1.2, t)
    have hs : P ⊆ (L ×ˢ L).image meet := by
      intro p hp
      have h2 : 2 ≤ through L p := by exact_mod_cast hj.trans (hr p hp)
      obtain ⟨a, ha, b, hb', hab⟩ := one_lt_card.mp h2
      obtain ⟨hal, hpa⟩ := mem_filter.mp ha
      obtain ⟨hbl, hpb⟩ := mem_filter.mp hb'
      have he := hpa.symm.trans hpb
      have hn : a.2 ≠ b.2 := by
        intro h
        rw [h] at he
        exact hab (Prod.ext (add_right_cancel he) h)
      have ht : (b.1 - a.1) / (a.2 - b.2) = (p.2 : ℂ) := by
        rw [div_eq_iff (sub_ne_zero.mpr hn)]
        calc
          _ = (b.1 + (p.2 : ℂ) * b.2) - a.1 - (p.2 : ℂ) * b.2 := by ring
          _ = _ := by rw [← he]; ring
      refine mem_image.mpr ⟨(a,b), mem_product.mpr ⟨hal,hbl⟩, ?_⟩
      simp only [meet, ht, Complex.ofReal_re, ← hpa]
    have hc := (card_le_card hs).trans card_image_le
    rw [card_product, ← sq] at hc
    exact_mod_cast hc
  · have hm := (sum_le_sum hr).trans (g.spatial P L)
    rw [sum_const, nsmul_eq_mul, mul_comm (P.card : ℝ),
      mul_comm (P.card : ℝ)] at hm
    linarith only [hm]

/-- For rich points of local families it suffices to bound the largest
local line count and the total count with repetitions. -/
theorem rich_cover {B j s N : ℝ} (g : ComplexGraphIncidence B)
    (hb : 1 ≤ B) (hj : 2 ≤ j) (hs : 0 ≤ s)
    (P : Finset (ℂ × ℝ)) (U : Finset (Finset (ℂ × ℂ)))
    (hcap : ∀ L ∈ U, (L.card : ℝ) ≤ s)
    (hsum : (∑ L ∈ U, (L.card : ℝ)) ≤ N) :
    ((U.biUnion fun L => P.filter fun p => j ≤ (through L p : ℝ)).card : ℝ) ≤
    ((4 * B) ^ 3 * s / j ^ 3 + (4 * B) ^ 3 / j) * N := by
  let R (L : Finset (ℂ × ℂ)) := P.filter fun p => j ≤ (through L p : ℝ)
  let c := (4 * B) ^ 3 * s / j ^ 3 + (4 * B) ^ 3 / j
  have hb' : 0 < B := zero_lt_one.trans_le hb
  have hj' : 0 < j := zero_lt_two.trans_le hj
  calc
    _ ≤ ((∑ L ∈ U, (R L).card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
    _ = ∑ L ∈ U, ((R L).card : ℝ) := Nat.cast_sum _ _
    _ ≤ ∑ L ∈ U, c * L.card := by
      refine sum_le_sum fun L hL => ?_
      have h := g.rich_spatial hb hj (R L) L (fun p hp => (mem_filter.mp hp).2)
      refine h.trans ?_
      have hsq := mul_le_mul_of_nonneg_right (hcap L hL) (Nat.cast_nonneg (α := ℝ) L.card)
      rw [← sq] at hsq
      calc
        _ ≤ (4 * B) ^ 3 * (s * L.card) / j ^ 3 + (4 * B) ^ 3 * L.card / j := by
          gcongr
        _ = _ := by unfold c; ring
    _ = c * (∑ L ∈ U, (L.card : ℝ)) := by rw [mul_sum]
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (by unfold c; positivity)

end PriceEntropy.ComplexGraphIncidence
