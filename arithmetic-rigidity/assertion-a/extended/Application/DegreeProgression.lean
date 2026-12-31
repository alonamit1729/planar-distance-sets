module

public import Application.DegreeAffine
public import Application.LongProgression
import Mathlib.Tactic.Linarith

/-!
# From the arithmetic and geometric inputs of §8.5 to the contradiction
-/

public section
open MeasureTheory Real Finset WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 10000000

open scoped Pointwise

/-- Combine the discrete proof of (8.8) with the actual grid construction
and the affine obstruction at both degree scales. -/
theorem no_degree_progression {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C : ℝ}
    (hC : 1 ≤ C) (spatial : SpatialBound C)
    (M : ℝ) (hM : 6400 ≤ M)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ}
    (hn : Tendsto (fun i => (n i : ℝ)) l atTop)
    (hr₀ : ∀ᶠ i in l, log (log (2 * (n i : ℝ))) ^ 2 ≤ r i)
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * log (log (2 * (n i : ℝ))) ^ 2) :
    let L₀ i := log (2 * (n i : ℝ))
    let Q i := log (L₀ i)
    ∀ᶠ i in l, ∀ [_inst : NeZero (r i)] (f : Fin (r i) → F)
      {Y : Type} [Fintype Y] [DecidableEq Y]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (S : Finset Y)
      (T A : ℝ)
      (blocks : ∀ b : Fin (r i), PointBlock (K (f b)) Y ↥(motionLabels x s) (Q i)),
      let k := fun n => K (f (blockIndex (r i) n))
      let p := fun n => blocks (blockIndex (r i) n)
      let dim := Module.finrank ℝ (TangentSum k (r i))
      ∀ (e : TangentSum k (r i) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin dim)) (a : Fin dim → ℝ)
        (N E : ↥(motionLabels x s) → TangentSum k (r i) →L[ℝ] TangentSum k (r i))
        (b : ↥(motionLabels x s) → TangentSum k (r i)),
      let cell y := gridIndex a (exp (-T)) (e (pointPrefix p (r i) y))
      Fintype.card Y = n i → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (n i : ℝ) / k₀) →
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) →
      ((segmentLengths x).card : ℝ) ≤ (n i : ℝ) / ((L₀ i)^(9/20:ℝ)) →
      (∀ y ∈ S, ‖pointPrefix p (r i) y‖ ≤ exp (10 * r i * A)) →
      (∀ j, ∀ v ∈ allMatches x j ∩ (S ×ˢ S), pointPrefix p (r i) v.2 =
        (comparisonSlope p (r i) j + N j + E j) (pointPrefix p (r i) v.1) + b j) →
      (∀ j (u h : Fin (r i)), u ≤ h → ∀ v, N j (PiLp.single 2 h v) u = 0) →
      (∀ j, ‖N j‖ ≤ exp (-A / 2)) → (∀ j, ‖E j‖ ≤ exp (-10 * T)) →
      ((A = L₀ i ^ (3/10000 : ℝ) ∧ T = L₀ i ^ (1/1000 : ℝ)) ∨
        (A = Q i ^ 3000 ∧ T = L₀ i ^ (1/20000 : ℝ))) →
      (n i : ℝ) ≤ 2 * (S.card : ℝ) →
      (∀ a ∈ S.image cell, ((S.filter fun y => cell y = a).card : ℝ) ≤
        n i * exp (Q i ^ 100 / 100) / (S.image cell).card) →
      ((S.image cell - S.image cell).card : ℝ) ≤ exp (Q i ^ 100 / 100) * (S.image cell).card →
      LongProgression (S.image cell) (Q i) T M →
      1 - (∑ q ∈ s, uniformSegmentWeight x q) ≤ M / L₀ i ^ (1/400 : ℝ) → False := by
  classical
  intro L₀ Q
  have hl : Tendsto L₀ l atTop := tendsto_log_atTop.comp
    (hn.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
  filter_upwards [no_degree_affine K hC spatial M hM hn hr₀ hr,
    hl.eventually (eventually_long_grid_size M (by linarith only [hM])),
    hl.eventually (eventually_ge_atTop 1),hr,hn.eventually (eventually_gt_atTop 0)]
    with i hi hsize hl' hri hni
  intro _ f Y _ _ x s S T A blocks k p dim e a N E b cell hcard hx hc hk hs hd
    hz hact hN hn' he hchoice hs' hf hX prog hw
  have hx' : (S.image cell).Nonempty :=
    (card_pos.mp (Nat.cast_pos.mp (show (0 : ℝ) < S.card by
      linarith only [hni,hs']))).image _
  have hdim : (dim : ℝ) ≤ 40 * Q i ^ 2 := by
    have hb : (dim : ℝ) ≤ 4 * r i := point_dimension_le k (r i)
    change (r i : ℝ) ≤ 10 * Q i ^ 2 at hri
    linarith only [hri,hb]
  have hpos : 0 < dim := Module.finrank_pos
  have ht : L₀ i ^ (1/20000 : ℝ) ≤ T ∧ T ≤ L₀ i ^ (1/1000 : ℝ) := by
    have h := rpow_le_rpow_of_exponent_le hl'
      (show (1 : ℝ)/20000 ≤ 1/1000 by norm_num)
    rcases hchoice with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨h,le_rfl⟩
    · exact ⟨le_rfl,h⟩
  exact hi f x s S T A blocks e a N E b hcard hx hc hk hs hd hz hact hN hn' he hchoice
    hs' hf (hsize _ hpos hdim ht.1 ht.2 hx' hX prog) hw

end PriceEntropy
