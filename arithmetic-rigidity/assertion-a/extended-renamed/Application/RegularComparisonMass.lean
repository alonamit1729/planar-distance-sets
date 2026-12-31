module

public import Application.UniformSegmentsCondition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous retention of points, segments and comparisons in §7.1

The double-hit inequality applies to the good ordered segments, with
both endpoint and segment exclusions. Charge the further comparisons
removed by the collision estimate on the original uniform segment law.
-/

public section

open Finset Real

namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {z : Y → ℂ}
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)

private theorem regular_segment_loss (hn : 2 ≤ n) (P : Finset Y) (D : Finset (Y × Y)) :
    1 - (((P.offDiag \ D).card : ℝ) / (orderedSegments Y).card)^2 ≤
      8 * (n - P.card) / n + 4 * (D.card : ℝ) / n^2 := by
  let d := P.offDiag \ D
  let m := ((orderedSegments Y).card : ℝ)
  have hn' : 0 < n := by linarith
  have hm : n^2 / 2 ≤ m := by
    unfold m
    rw [card_orderedSegments]
    nlinarith
  have hm' : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hp : (P.card : ℝ) ≤ n := Nat.cast_le.mpr (card_le_univ _)
  have hcard : (P.offDiag.card : ℝ) ≤ (d.card : ℝ) + D.card := by
    exact_mod_cast (card_le_card_sdiff_add_card (s := P.offDiag) (t := D))
  rw [offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul] at hcard
  have hmiss : m - d.card ≤ 2 * n * (n - P.card) + D.card := by
    unfold m
    rw [card_orderedSegments]
    nlinarith only [hcard, hp, sq_nonneg (n - P.card)]
  change 1 - ((d.card : ℝ) / m)^2 ≤ _
  calc
    _ ≤ 2 * ((m - d.card) / m) := by
      rw [sub_div, div_self hm'.ne']
      linarith only [sq_nonneg (1 - (d.card : ℝ) / m)]
    _ ≤ 2 * ((2 * n * (n - P.card) + D.card) / (n^2 / 2)) := by
      have hnonneg := sub_nonneg.mpr hp
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) hmiss (by positivity) hm)
        zero_le_two
    _ = _ := by field_simp; ring

/-- Bound the mass discarded by restricting all four endpoints to `P`,
removing either segment in `D` and excluding comparisons in `U`. No
support restriction is needed on either exceptional set. -/
theorem regular_comparison_mass (hz : Function.Injective z) (hn : 2 ≤ n)
    (hd : ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    (P : Finset Y) (D : Finset (Y × Y)) (U : Finset ((Y × Y) × (Y × Y))) :
    let Q := (allComparisons z).filter fun q => (q.1.1,q.2.1) ∈ (P ×ˢ P) \ D ∧
      (q.1.2,q.2.2) ∈ (P ×ˢ P) \ D ∧ q ∉ U
    1 - ∑ q ∈ Q, uniformSegmentWeight z q ≤
      8 * (n - P.card) / n + 4 * (D.card : ℝ) / n^2 + 2 * √((U.card : ℝ) / (n^3 * (L^(9/20:ℝ)))) := by
  intro Q
  let d := P.offDiag \ D
  have hsub : d ⊆ orderedSegments Y := sdiff_subset.trans (offDiag_mono (subset_univ P))
  have hgood : d ⊆ (P ×ˢ P) \ D := by
    intro p hp
    obtain ⟨hm,hD⟩ := mem_sdiff.mp hp
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hm
    exact mem_sdiff.mpr ⟨mem_product.mpr ⟨ha,hb⟩,hD⟩
  let V := U ∩ allComparisons z
  have hV : V ⊆ allComparisons z := inter_subset_right
  have hLog : 0 < L := Real.log_pos (by linarith only [hn])
  have hU : ∑ q ∈ V, uniformSegmentWeight z q ≤ 2 * √((U.card : ℝ) / (n^3 * (L^(9/20:ℝ)))) := by
    refine (uniformSegmentWeight_count_le hz hn hd
      (fun q hq => (mem_allComparisons hz).mp (hV hq))).trans ?_
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card inter_subset_left)) (by positivity))) zero_le_two
  have hcover : ((allComparisons z).filter fun q =>
      (q.1.1,q.2.1) ∈ d ∧ (q.1.2,q.2.2) ∈ d) ⊆ Q ∪ V := by
    intro q hq
    obtain ⟨hc,ha,hb⟩ := mem_filter.mp hq
    by_cases hu : q ∈ U
    · exact mem_union_right _ (mem_inter.mpr ⟨hu,hc⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hc,hgood ha,hgood hb,hu⟩)
  have hvalid : Q ∪ V ⊆ allComparisons z := union_subset (filter_subset _ _) hV
  have hmass := (uniformSegmentWeight_subset z hsub).2.2.trans
    (sum_le_sum_of_subset_of_nonneg hcover (fun q hq _ =>
      (uniformSegmentWeight_pos z q (hvalid hq)).le))
  have hadd : ∑ q ∈ Q ∪ V, uniformSegmentWeight z q ≤
      (∑ q ∈ Q, uniformSegmentWeight z q) + ∑ q ∈ V, uniformSegmentWeight z q := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun q hq =>
      (uniformSegmentWeight_pos z q (hV (mem_inter.mp hq).2)).le)
  linarith only [hmass.trans hadd, hU, regular_segment_loss hn P D]

end PriceEntropy
