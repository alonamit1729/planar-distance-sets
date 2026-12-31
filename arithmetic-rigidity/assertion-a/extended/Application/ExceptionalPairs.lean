module

public import Application.UniformSegmentsCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exceptional ordered pairs for the extraction in §5.3

Compare the exceptional segments with themselves. The cost of discarded
comparisons can be charged in probability or in counting measure.
No independence of the endpoints, or of the two segments, is required.
-/
public section
open Finset Real InformationTheory
namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {x : Y → ℂ}
local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)

private theorem bad_segment_count {d : Finset (Y × Y)}
    (hd : d ⊆ orderedSegments Y) {T : Finset Pairs}
    (ht : ∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ d → (q.1.2,q.2.2) ∈ d → q ∈ T) :
    (d.card : ℝ)^2 ≤ T.card * ((segmentLengths x).card : ℝ) := by
  rcases d.eq_empty_or_nonempty with rfl|h
  · simp; positivity
  let f := segmentLength x
  have hm : ((sameFiberPairs d d f).card:ℝ) ≤ T.card := by
    apply Nat.cast_le.mpr
    let u := Equiv.prodProdProdComm Y Y Y Y
    refine card_le_card_of_injOn u ?_ u.injective.injOn
    intro p hp
    obtain ⟨hs,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hs
    exact ht (u p) (mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_product.mpr ⟨hd ha,hd hb⟩,he⟩,rfl⟩) ha hb
  have hc := sum_le_sqrt_mul_of_card_le_of_sum_sq_le (Subset.refl _) hm
    (sum_sq_uniformFiberWeight ℝ f d).le
  rw [sum_uniformFiberWeight ℝ f h] at hc
  have hs := pow_le_pow_left₀ zero_le_one hc 2
  rw [one_pow, Real.sq_sqrt (by positivity),← mul_div_assoc,
    le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (card_pos.mpr h)) _),one_mul] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (card_le_card (image_mono f hd))) (Nat.cast_nonneg _))

/-- If every comparison of two exceptional segments falls in the probability
exceptions `U` or the counting exceptions `V`, the same exceptional relation
(including possible diagonal pairs) satisfies both bounds simultaneously. -/
theorem exceptional_pairs_of_comparisons (hx : Function.Injective x) (hn : 2 ≤ n)
    (hd : ((segmentLengths x).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    {P : Finset Y} {B : Finset (Y × Y)} (hb : B ⊆ P ×ˢ P)
    {U V : Finset Pairs} (hv : ∀ q ∈ V, IsComparison x q)
    (he : ∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ B → (q.1.2,q.2.2) ∈ B → q ∈ U ∪ V) :
    (B.card : ℝ) ≤ P.card + √(((U.card:ℝ) + V.card) * (segmentLengths x).card) ∧
    (B.card : ℝ) ≤ P.card + n * (n - 1) * √((∑ q ∈ U, uniformSegmentWeight x q) +
      2 * √((V.card:ℝ) / (n^3 * (L^(9/20:ℝ))))) := by
  let d := B ∩ orderedSegments Y
  have hd' : d ⊆ orderedSegments Y := inter_subset_right
  have hB : (B.card:ℝ) ≤ P.card + (d.card:ℝ) := by
    have h : (B \ orderedSegments Y).card ≤ P.card := by
      apply card_le_card_of_injOn Prod.fst
      · exact fun a ha => (mem_product.mp (hb (mem_sdiff.mp ha).1)).1
      have hh (a) (ha : a ∈ B \ orderedSegments Y) : a.1 = a.2 := by
        by_contra ho
        exact (mem_sdiff.mp ha).2 (mem_offDiag.mpr ⟨mem_univ _,mem_univ _,ho⟩)
      intro a ha b hb heq
      exact Prod.ext heq ((hh a ha).symm.trans (heq.trans (hh b hb)))
    exact_mod_cast (card_sdiff_add_card_inter B (orderedSegments Y)).symm.trans_le
      (Nat.add_le_add_right h _)
  have ht : ∀ q ∈ allComparisons x, (q.1.1,q.2.1) ∈ d → (q.1.2,q.2.2) ∈ d → q ∈ U ∪ V :=
    fun q hq ha hb => he q hq (mem_inter.mp ha).1 (mem_inter.mp hb).1
  constructor
  · exact hB.trans (add_le_add le_rfl (le_sqrt_of_sq_le ((bad_segment_count hd' ht).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast card_union_le U V) (Nat.cast_nonneg _)))))
  have hp (q : Pairs) : 0 ≤ uniformSegmentWeight x q := by
    unfold uniformSegmentWeight uniformFiberWeight; positivity
  have hu : ∑ q ∈ U ∪ V, uniformSegmentWeight x q ≤
      (∑ q ∈ U, uniformSegmentWeight x q) + ∑ q ∈ V, uniformSegmentWeight x q := by
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg (fun q _ => hp q))
  have hsub := (uniformSegmentWeight_subset x hd').2.2
  have hr := hsub.trans ((sum_le_sum_of_subset_of_nonneg (t:=U ∪ V)
    (fun q hq => ht q (mem_filter.mp hq).1 (mem_filter.mp hq).2.1 (mem_filter.mp hq).2.2)
    (fun q _ _ => hp q)).trans (hu.trans (add_le_add le_rfl
      (uniformSegmentWeight_count_le hx hn hd hv))))
  rw [card_orderedSegments] at hr
  have hpos : 0 < n * (n - 1) := mul_pos (by linarith) (by linarith)
  exact hB.trans (add_le_add le_rfl ((div_le_iff₀ hpos).mp
    (le_sqrt_of_sq_le hr) |>.trans_eq (mul_comm _ _)))

end PriceEntropy
