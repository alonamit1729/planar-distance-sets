module

public import Application.FirstCrossingGrid
public import Application.PopularPairCost

/-!
# First crossing from heavy-endpoint comparisons

Only the original distance population, the two omission counts, and
the per-grid heavy comparison count enter the selection of this grid.
-/

public section
open Finset MatchMass Real
open Complex (planeCoords)
namespace PriceEntropy

variable {Y : Type*} [Fintype Y] [DecidableEq Y]
local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)

/-- Extract a common square grid and whole cells of comparable mass
directly from the counts of omitted segments, omitted comparisons and
heavy mismatches on the comparisons retained in `Q`. -/
theorem exists_planar_mass_band_of_comparisons {z Z : Y → ℂ}
    (Q U : Finset Pairs) (D : Finset (Y × Y))
    {C v T ε a A : ℝ} (hz : Function.Injective z) (hZ : Function.Injective Z)
    (hn : 2 ≤ n) (hd : ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)))
    (hv : 1/n < v) (hv' : v ≤ 1) (hT : 1 ≤ T)
    (hQ : Q ⊆ allComparisons z)
    (homit : ∀ q ∈ allComparisons z, (q.1.1,q.2.1) ∉ D → (q.1.2,q.2.2) ∉ D → q ∈ Q ∪ U)
    (hD : (D.card : ℝ) ≤ a*n^2) (hU : (U.card : ℝ) ≤ A*n^3)
    (he : a + 1/n + √((A + (8*C+1)) / (L^(9/20:ℝ))) ≤ ε)
    (hheavy : ∀ (o : Fin 2 → ℝ) (δ : ℝ), 0 < δ →
      let f := fun x => gridIndex o δ (planeCoords (Z x))
      let μ i := ((univ.filter fun x => f x = i).card : ℝ) / n
      ((Q.filter fun q => HeavyMismatch T (v/100) (μ (f q.1.1)) (μ (f q.2.1))).card : ℝ) ≤
        (8*C+1)*n^3) :
    ∃ (o : Fin 2 → ℝ) (δ : ℝ), 0 < δ ∧
      let f := fun x => gridIndex o δ (planeCoords (Z x))
      ∃ E : Finset Y, n - E.card ≤ 4*ε*n ∧ (∀ y, f y ∈ E.image f → y ∈ E) ∧
        (∀ i ∈ E.image f,
          let m := ((E.filter fun y => f y = i).card : ℝ) / n
          v/(100*T) ≤ m ∧ m ≤ v*T) ∧
        ((E.image f).card : ℝ) ≤ 100*T/v := by
  refine exists_planar_mass_band hZ (zero_lt_two.trans_le hn) hv hv' hT ?_
  intro o δ hδ f μ
  let bad (p : Y × Y) := HeavyMismatch T (v/100) (μ (f p.1)) (μ (f p.2))
  let B := univ.filter bad
  let V := Q.filter fun q => bad (q.1.1,q.2.1)
  have hb : B ⊆ (univ : Finset Y) ×ˢ univ := by rw [univ_product_univ]; exact subset_univ _
  have hV : (V.card : ℝ) ≤ (8*C+1)*n^3 := hheavy o δ hδ
  have hm (q) (hq : q ∈ V) : IsComparison z q :=
    (mem_allComparisons hz).mp (hQ (mem_filter.mp hq).1)
  refine (popular_pair_count hz hn hd hb hm ?_ hD hU hV).trans
    (mul_le_mul_of_nonneg_right he (sq_nonneg _))
  intro q hq h₁ h₂
  rcases mem_union.mp (homit q hq (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).2) with h|h
  · exact mem_union_right _ (mem_filter.mpr ⟨h,(mem_filter.mp (mem_sdiff.mp h₁).1).2⟩)
  · exact mem_union_left _ h

end PriceEntropy
