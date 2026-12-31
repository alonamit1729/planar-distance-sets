module

public import Application.RichMotionEnergy
import Reusable.InformationTheory.CrossFiberPairs
import Mathlib.Tactic.Positivity

/-!
# Comparison cost of deleting both segments inside a family of small cells

Apply Cauchy–Schwarz to each cell against the full configuration and sum.
Only the total occupancy is charged, so the cells are allowed to overlap.
Both segment orders are handled in the original indexing by matches.
-/

public section
open Finset InformationTheory Real
namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y] {z : Y → ℂ} {C : ℝ}

local notation "flipPairs" => Equiv.prodProdProdComm Y Y Y Y

/-- Price §29.1. Discard every comparison for which either ordered segment
lies entirely in a listed cell. If each cell occupies at most a fraction
`δ²` and total occupancy is at most `100` times the population, the count
loss is at most `200δ` times the full segment energy upper bound. -/
theorem card_cell_comparisons {ι : Type*} (hC : 0 ≤ C)
    (hz : Function.Injective z) (hn : 2 ≤ (Fintype.card Y : ℝ)) (h : RichMotionBound z C)
    (A : Finset ι) (s : ι → Finset Y) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsize : ∀ i ∈ A, ((s i).card : ℝ) ≤ Fintype.card Y * δ^2)
    (hsum : (∑ i ∈ A, ((s i).card : ℝ)) ≤ 100 * (Fintype.card Y : ℝ)) :
    ∃ U : Finset ((Y × Y) × (Y × Y)),
      (U.card : ℝ) ≤ 200*C*(1+2*log ((Fintype.card Y:ℝ)/2))*(Fintype.card Y:ℝ)^3*δ ∧
      ∀ q ∈ allComparisons z, q ∉ U → ∀ i ∈ A,
        ¬ (q.1.1 ∈ s i ∧ q.2.1 ∈ s i) ∧ ¬ (q.1.2 ∈ s i ∧ q.2.2 ∈ s i) := by
  let n := (Fintype.card Y : ℝ)
  let B := C * (1 + 2 * log (n/2))
  have hlog : 0 ≤ log (n/2) := log_nonneg (by unfold n; linarith)
  have hB : 0 ≤ B := by unfold B; positivity
  have hn' : 0 ≤ n := Nat.cast_nonneg _
  let P := fun i => sameFiberPairs (s i).offDiag (orderedSegments Y) (segmentLength z)
  have hfull : ((sameFiberPairs (orderedSegments Y) (orderedSegments Y)
      (segmentLength z)).card : ℝ) ≤ B * n^3 := by
    simpa only [card_univ, orderedSegments, B, n] using h.segment_energy hz hn hC univ
  have hbound (i) (hi : i ∈ A) : ((P i).card : ℝ) ≤ B * n^2 * δ * (s i).card := by
    let m := ((s i).card : ℝ)
    have hm : 0 ≤ m := Nat.cast_nonneg _
    refine (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp ?_
    calc
      ((P i).card : ℝ)^2 ≤
          ((sameFiberPairs (s i).offDiag (s i).offDiag (segmentLength z)).card : ℝ) *
          ((sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength z)).card : ℝ) := by
        rw [← Nat.cast_pow, ← Nat.cast_mul]
        exact Nat.cast_le.mpr (card_sameFiberPairs_sq_le _ _ _)
      _ ≤ B * m^3 * (B * n^3) :=
        mul_le_mul (h.segment_energy hz hn hC (s i)) hfull (Nat.cast_nonneg _) (by positivity)
      _ = B^2 * m^2 * n^3 * m := by ring
      _ ≤ B^2 * m^2 * n^3 * (n * δ^2) := mul_le_mul_of_nonneg_left (hsize i hi) (by positivity)
      _ = (B * n^2 * δ * m)^2 := by ring
  let V := A.biUnion P
  have hV : (V.card : ℝ) ≤ B * n^2 * δ * (100*n) := by
    calc
      _ ≤ ∑ i ∈ A, ((P i).card : ℝ) := by
        rw [← Nat.cast_sum]
        exact Nat.cast_le.mpr card_biUnion_le
      _ ≤ ∑ i ∈ A, B * n^2 * δ * ((s i).card : ℝ) := sum_le_sum hbound
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum (by positivity)
  refine ⟨(V ∪ V.image Prod.swap).image flipPairs,?_,?_⟩
  · calc
      _ ≤ ((V.card : ℝ) + (V.card : ℝ)) := by
        rw [← Nat.cast_add]
        exact Nat.cast_le.mpr (card_image_le.trans ((card_union_le ..).trans
          (Nat.add_le_add_left card_image_le _)))
      _ ≤ _ := by
        change _ ≤ 200*C*(1+2*log (n/2))*n^3*δ
        unfold B at hV
        linarith only [hV]
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨⟨hx,hy⟩,he⟩ := And.imp_left mem_product.mp (mem_filter.mp hp)
    intro hnot i hi
    constructor
    · rintro ⟨ha,hb⟩
      apply hnot
      refine mem_image_of_mem _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hi,?_⟩))
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_offDiag.mpr ⟨ha,hb,(mem_offDiag.mp hx).2.2⟩,hy⟩,he⟩
    · rintro ⟨ha,hb⟩
      apply hnot
      refine mem_image_of_mem _ (mem_union_right _ (mem_image.mpr ⟨p.swap,?_,rfl⟩))
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      exact mem_filter.mpr ⟨mem_product.mpr
        ⟨mem_offDiag.mpr ⟨ha,hb,(mem_offDiag.mp hy).2.2⟩,hx⟩,he.symm⟩

end PriceEntropy
