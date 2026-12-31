module

public import Application.CellRemoval
public import Application.UniformSegmentsCondition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# A positive-mass comparison family with many matched source cells

Restrict the original uniform-segment law after the one-system tests.
All matches, including those of retained comparisons, are evaluated using
the original motion labels. No reweighting of the individual cells is needed.
-/

public section

open Finset Real InformationTheory

namespace PriceEntropy

variable {Y G : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq G]
  {x : Y → ℂ} {s : Finset ((Y × Y) × (Y × Y))} {K : ℝ}

local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)
local notation "h" => (log L)^100

/-- A mass-three-quarters family of comparisons on `S` retains mass at least
one half after imposing the matched-source bound on every occurring motion.
Energy inputs are on the full point set and on the individual cells only. -/
theorem exists_rich_comparisons (S : Finset Y) (cell : Y → G)
    (hn : 2 ≤ n) (hL : 65537 ≤ L) (hh : 1 ≤ h)
    (hK : 0 ≤ K) (hsmall : 4 * K * exp (-h) ≤ 1/64) (hx : Function.Injective x)
    (hc : ∀ q ∈ s, IsComparison x q)
    (hv : ∀ q : ↥s, q.val.1 ∈ S ×ˢ S ∧ q.val.2 ∈ S ×ˢ S)
    (hm : 3/4 ≤ ∑ q ∈ s, uniformSegmentWeight x q)
    (hd : ((segmentLengths x).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    (he : ((sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x)).card : ℝ)
      ≤ K * n^3) :
    let X := S.image cell
    let C := fun i => S.filter fun p => cell p = i
    let μ := fun i => ((C i).card : ℝ)/n
    let f := fun p : Y × Y => (cell p.1, cell p.2)
    let k := fun j : ↥(motionLabels x s) => ((allMatches x j).card : ℝ)
    let D := fun j : ↥(motionLabels x s) => allMatches x j ∩ (S ×ˢ S)
    let U := fun j => (D j).image f
    (∀ j, (X.card : ℝ) ≤ k j) →
    (∀ i ∈ X, ((sameFiberPairs (C i).offDiag (C i).offDiag (segmentLength x)).card : ℝ)
        ≤ K * (C i).card^3) →
    (∀ i ∈ X, μ i * X.card ≤ exp (h/100)) →
    (∀ j, ∀ i ∈ X, (((U j).filter fun v => v.1 = i).card : ℝ) ≤ exp (h/100)) →
    ∃ d : Finset ((Y × Y) × (Y × Y)), d ⊆ s ∧ 1/2 ≤ ∑ q ∈ d, uniformSegmentWeight x q ∧
      ∀ a : ↥s, a.val ∈ d → let j := labelOf x a
        (X.card : ℝ) ≤ exp (5*h) * ((D j).image fun v => cell v.1).card := by
  intro X C μ f k D U hk hi hμ hb
  have hn' : 0 < n := by linarith only [hn]
  have hl : 0 < L := by linarith only [hL]
  let F := univ.filter fun q : ↥s => let j := labelOf x q
    q.val.1 ∈ S ×ˢ S ∧ (X.card : ℝ) ≤ k j ∧
      exp (5*h) * ((D j).image fun v => cell v.1).card < (X.card : ℝ)
  let B := F.image Subtype.val
  have hB : B ⊆ s := by
    intro q hq
    obtain ⟨p,_,rfl⟩ := mem_image.mp hq
    exact p.property
  have hs : (B.card : ℝ) ≤ 4 * K * n^3 * exp (-h) :=
    (Nat.cast_le.mpr card_image_le).trans (card_few_source_cells_le S S cell h hn'
      (Nat.cast_le.mpr (card_le_univ S)) Subset.rfl hh hK hx hc he hi hμ (fun j _ => hb j))
  have hratio : (B.card : ℝ) / (n^3 * (L^(9/20:ℝ))) ≤ (1/32 : ℝ)^2 := by
    rw [div_le_iff₀ (by positivity)]
    have hsqrt : 16 ≤ (L^(9/20:ℝ)) := (threshold_gt_sixteen hL).le
    calc
      _ ≤ 4 * K * n^3 * exp (-h) := hs
      _ = 4 * K * exp (-h) * n^3 := by ring
      _ ≤ 1/64 * n^3 := mul_le_mul_of_nonneg_right hsmall (by positivity)
      _ = (1/32 : ℝ)^2 * (n^3 * 16) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsqrt (by positivity)) (sq_nonneg _)
  have hmass := uniformSegmentWeight_count_le hx hn hd (s := B) (fun q hq => hc q (hB hq))
  have hsqrt := sqrt_le_iff.mpr ⟨by norm_num, hratio⟩
  refine ⟨s \ B, sdiff_subset, ?_, ?_⟩
  · rw [sum_sdiff_eq_sub hB]
    linarith only [hm, hmass, hsqrt]
  · intro a ha
    apply le_of_not_gt
    intro hf
    exact (mem_sdiff.mp ha).2 (mem_image_of_mem _ (show a ∈ F from
      mem_filter.mpr ⟨mem_univ _,(hv a).1,hk _,hf⟩))

end PriceEntropy
