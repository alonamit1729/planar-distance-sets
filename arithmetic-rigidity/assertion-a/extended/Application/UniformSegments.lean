module

public import Application.PlanarComparison
public import Reusable.InformationTheory.UniformFiberPairs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The uniform segment law in Price §§2.3 and 8.1

A comparison is indexed by its two matches `((x,x'),(y,y'))`. Sampling
and counting use its two segments `((x,y),(x',y'))`. Transposing the middle
two indices transfers the law without losing coincidences such as fixed
points or a segment compared to itself.
-/

@[expose] public section

open Finset InformationTheory

namespace PriceEntropy

variable {X : Type*} [Fintype X] {z : X → ℂ}
local notation "Pairs" => ((X × X) × (X × X))
local notation "flipPairs" => Equiv.prodProdProdComm X X X X

/-- Ordered segments on the point indices, excluding the diagonal. -/
def orderedSegments (X : Type*) [Fintype X] : Finset (X × X) := univ.offDiag

/-- The length used as the conditioning key for the second draw. -/
noncomputable def segmentLength (z : X → ℂ) (p : X × X) : ℝ := ‖z p.2 - z p.1‖

/-- Distinct lengths of ordered nondegenerate segments of an injective configuration. -/
noncomputable def segmentLengths (z : X → ℂ) : Finset ℝ :=
  (orderedSegments X).image (segmentLength z)

/-- The population size `m = n(n-1)`, with both orders counted. -/
theorem card_orderedSegments (X : Type*) [Fintype X] :
    ((orderedSegments X).card : ℝ) = Fintype.card X * ((Fintype.card X : ℝ) - 1) := by
  rw [orderedSegments, offDiag_card, card_univ, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  ring

/-- Each occupied key is the distance of two distinct point indices and conversely. -/
theorem mem_segmentLengths {r : ℝ} :
    r ∈ segmentLengths z ↔ ∃ x y : X, x ≠ y ∧ ‖z y - z x‖ = r := by
  simp [segmentLengths, orderedSegments, segmentLength]

/-- The atom weight of Π₀ on comparisons, in the match indexing of `directMotion`. -/
noncomputable def uniformSegmentWeight (z : X → ℂ) (q : Pairs) : ℝ :=
  uniformFiberWeight ℝ (orderedSegments X) (segmentLength z) (flipPairs q)

/-- The weight is `1/(m m_ℓ)`, where `m_ℓ` counts all ordered segments
of the first segment's length. -/
theorem uniformSegmentWeight_formula (z : X → ℂ) (q : Pairs) :
    uniformSegmentWeight z q = 1 /
      ((Fintype.card X * ((Fintype.card X : ℝ) - 1)) *
        ((orderedSegments X).filter fun p => segmentLength z p = ‖z q.2.1 - z q.1.1‖).card) := by
  rw [← card_orderedSegments]
  rfl

variable [DecidableEq X]

/-- The full set of ordered comparisons, reindexed by the two matches. -/
noncomputable def allComparisons (z : X → ℂ) : Finset Pairs :=
  (sameFiberPairs (orderedSegments X) (orderedSegments X) (segmentLength z)).image flipPairs

omit [Fintype X] [DecidableEq X] in
private theorem target_ne (hz : Function.Injective z) {q : Pairs} (hq : IsComparison z q) :
    q.1.2 ≠ q.2.2 := by
  intro he
  have h := hq.2
  rw [he, sub_self, norm_zero, norm_eq_zero, sub_eq_zero] at h
  exact hq.1 (hz h.symm)

/-- For injectively indexed points the population is exactly the comparison
predicate used by the planar incidence and entropy theorems. -/
theorem mem_allComparisons (hz : Function.Injective z) {q : Pairs} :
    q ∈ allComparisons z ↔ IsComparison z q := by
  constructor
  · intro hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    exact ⟨(mem_offDiag.mp (mem_product.mp (mem_filter.mp hp).1).1).2.2, (mem_filter.mp hp).2⟩
  · intro h
    exact mem_image.mpr ⟨flipPairs q, mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_offDiag.mpr ⟨mem_univ _,mem_univ _,h.1⟩,
       mem_offDiag.mpr ⟨mem_univ _,mem_univ _,target_ne hz h⟩⟩, h.2⟩, rfl⟩

/-- Every comparison in the population has positive mass. -/
theorem uniformSegmentWeight_pos (z : X → ℂ) (q : Pairs) (hq : q ∈ allComparisons z) :
    0 < uniformSegmentWeight z q := by
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
  exact uniformFiberWeight_pos ℝ (segmentLength z) hp

/-- The atom weights sum to one for at least two points. -/
theorem sum_uniformSegmentWeight (z : X → ℂ) (hn : (2 : ℝ) ≤ Fintype.card X) :
    ∑ q ∈ allComparisons z, uniformSegmentWeight z q = 1 := by
  have h : 0 < ((orderedSegments X).card : ℝ) := by
    rw [card_orderedSegments]
    exact mul_pos (by linarith) (by linarith)
  rw [allComparisons, sum_image (flipPairs).injective.injOn]
  exact sum_uniformFiberWeight ℝ (segmentLength z) (card_pos.mp (Nat.cast_pos.mp h))

/-- Exact collision sum `D(P)/m²` for the uniform segment law. -/
theorem sum_sq_uniformSegmentWeight (z : X → ℂ) :
    ∑ q ∈ allComparisons z, uniformSegmentWeight z q ^ 2 =
      (segmentLengths z).card / (Fintype.card X * ((Fintype.card X : ℝ) - 1)) ^ 2 := by
  rw [allComparisons, sum_image (flipPairs).injective.injOn, ← card_orderedSegments]
  exact sum_sq_uniformFiberWeight ℝ (segmentLength z) (orderedSegments X)

/-- Uniformity of both segment marginals and the double-hit lower bound
of (8.1) for every set of ordered segments. -/
theorem uniformSegmentWeight_subset (z : X → ℂ) {d : Finset (X × X)}
    (hd : d ⊆ orderedSegments X) :
    let ρ := d.card / ((orderedSegments X).card : ℝ)
    (∑ q ∈ allComparisons z with (q.1.1,q.2.1) ∈ d, uniformSegmentWeight z q) = ρ ∧
    (∑ q ∈ allComparisons z with (q.1.2,q.2.2) ∈ d, uniformSegmentWeight z q) = ρ ∧
    ρ ^ 2 ≤ ∑ q ∈ allComparisons z with (q.1.1,q.2.1) ∈ d ∧ (q.1.2,q.2.2) ∈ d,
      uniformSegmentWeight z q := by
  intro ρ
  let S := orderedSegments X
  let f := segmentLength z
  let C := sameFiberPairs S S f
  have h₁ : C.filter (fun p => p.1 ∈ d) = sameFiberPairs d S f := by
    ext p
    simp only [C, sameFiberPairs, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨_,b⟩,e⟩,a⟩ => ⟨⟨a,b⟩,e⟩,
      fun ⟨⟨a,b⟩,e⟩ => ⟨⟨⟨hd a,b⟩,e⟩,a⟩⟩
  have h₂ : C.filter (fun p => p.2 ∈ d) = sameFiberPairs S d f := by
    ext p
    simp only [C, sameFiberPairs, mem_filter, mem_product]
    exact ⟨fun ⟨⟨⟨a,_⟩,e⟩,b⟩ => ⟨⟨a,b⟩,e⟩,
      fun ⟨⟨a,b⟩,e⟩ => ⟨⟨⟨a,hd b⟩,e⟩,b⟩⟩
  have h₃ : C.filter (fun p => p.1 ∈ d ∧ p.2 ∈ d) = sameFiberPairs d d f := by
    ext p
    simp only [C, sameFiberPairs, mem_filter, mem_product]
    exact ⟨fun ⟨⟨_,e⟩,a,b⟩ => ⟨⟨a,b⟩,e⟩,
      fun ⟨⟨a,b⟩,e⟩ => ⟨⟨⟨hd a,hd b⟩,e⟩,a,b⟩⟩
  have hm := uniformFiberWeight_marginals ℝ f hd
  simp only [allComparisons, filter_image, sum_image (flipPairs).injective.injOn,
    Equiv.prodProdProdComm_apply]
  rw [h₁, h₂, h₃]
  exact ⟨hm.1, hm.2, sq_density_le_uniformFiberWeight ℝ f hd⟩

omit [DecidableEq X] in
/-- Interchanging the segments or reversing either segment preserves both
comparison validity and the weight. -/
theorem uniformSegmentWeight_symmetries (hz : Function.Injective z) {q : Pairs}
    (hq : IsComparison z q) :
    let swap := (q.1.swap, q.2.swap)
    let r := ((q.2.1,q.1.2),(q.1.1,q.2.2))
    let r' := ((q.1.1,q.2.2),(q.2.1,q.1.2))
    (IsComparison z swap ∧ uniformSegmentWeight z swap = uniformSegmentWeight z q) ∧
    (IsComparison z r ∧ uniformSegmentWeight z r = uniformSegmentWeight z q) ∧
    (IsComparison z r' ∧ uniformSegmentWeight z r' = uniformSegmentWeight z q) := by
  intro swap r r'
  refine ⟨⟨⟨target_ne hz hq, hq.2.symm⟩, ?_⟩, ⟨⟨hq.1.symm, ?_⟩, ?_⟩, ⟨hq.1, ?_⟩, rfl⟩
  · simp only [uniformSegmentWeight_formula, swap, Prod.fst_swap, hq.2]
  · exact (norm_sub_rev _ _).trans hq.2
  · simp only [uniformSegmentWeight_formula, r, norm_sub_rev (z q.1.1) (z q.2.1)]
  · exact hq.2.trans (norm_sub_rev _ _)

end PriceEntropy
