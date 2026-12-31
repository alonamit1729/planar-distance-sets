module

public import Application.RegularFamily
public import Application.EmbeddingAction
public import Application.RegularComparisonMass
import Application.RegularComparisonRate
import Application.CoordinateBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Starting simultaneous embeddings in the original segment law -/

public section
open Finset Real Filter
namespace PriceEntropy

set_option maxHeartbeats 600000 in
/-- The first paragraph of §7.1 for actual embeddings. The two spatial
incidence estimates are the only external mathematical inputs.
The coordinate disks need not yet satisfy the projection estimates. -/
theorem eventually_start_embeddings {B D : ℝ} (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y ι F : Type*} [Fintype Y] [DecidableEq Y] [Fintype ι] [Field F]
      (e : F →+* ℂ) (z₀ : Y → F) (σ : ι → F →+* ℂ),
      let n := (Fintype.card Y:ℝ)
      let z := e ∘ z₀
      let h := (log L)^3
      let J := middleMotions z (exp (L^(3/20:ℝ)))
      let C := max (D+1) 1 * (8*B)^2
      L = log (2*n) → 2 ≤ n → Function.Injective z₀ →
      ((segmentLengths z).card:ℝ) ≤ n / (L^(9/20:ℝ)) → (Fintype.card ι:ℝ) ≤ (log L)^10 →
      ∃ (a t : ↥J → F) (b : ι → ℂ) (R : ι → ℝ) (P : Finset Y) (E : Finset (Y × Y))
          (U : Finset ((Y × Y) × (Y × Y))) (G : Finset ↥J),
        let V := fun i x => (σ i (z₀ x)-b i)/(R i:ℂ)
        let u := fun i j => σ i (a j)
        let Q := regularComparisons z P E U
        (∀ j, e (a j) = j.val.1 ∧ e (t j) = j.val.2) ∧
        (∀ i, 0 < R i) ∧ CommonCoordinates z L J V u P ∧
        n - P.card ≤ n/L^(1/20:ℝ) ∧
        (E.card:ℝ) ≤ Fintype.card ι * n^2 * exp (-h) ∧
        (U.card:ℝ) ≤ 12*C * L^(3/20:ℝ) * n^3 ∧
        (∀ x ∈ P, ∀ y ∈ P, (x,y) ∉ E → ∀ i, exp (-1035*h) ≤ ‖V i x-V i y‖) ∧
        (∀ j ∈ G, ∀ i, u i j ≠ 0 ∧ |log ‖u i j‖| ≤ 2071*h) ∧
        (∀ q ∈ Q, ∃ j ∈ G, ∃ j' ∈ G,
          j.val = directMotion z q ∧ j'.val = directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∧
          ∀ i, u i j' = -u i j) ∧
        1 - ∑ q ∈ Q, uniformSegmentWeight z q ≤ 1/L^(1/20:ℝ) ∧
        1/2 ≤ ∑ q ∈ Q, uniformSegmentWeight z q := by
  let C := max (D+1) 1 * (8*B)^2
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  have hA : 0 ≤ 12*C := by positivity
  filter_upwards [eventually_common_coordinates hB hSS hTwo,
    eventually_comparison_ends hC, eventually_regular_comparison_rate hA,
    eventually_coordinate_budget (le_refl (0:ℝ)) (le_refl (0:ℝ)),
    eventually_ge_atTop (1:ℝ)] with L hcom hends hrate hbud hl
  intro Y ι F _ _ _ _ e z₀ σ n z h J _ hL hn hz₀ hd hr
  have hz : Function.Injective z := e.injective.comp hz₀
  obtain ⟨a,t,hat,ha⟩ := exists_embedding_action e z₀ hz₀ (exp (L^(3/20:ℝ)))
  let u := fun i j => σ i (a j)
  obtain ⟨b,R,P,hR,hcoord⟩ := hcom z (fun i => σ i ∘ z₀) u (fun i j => σ i (t j)) hL hn hz
    (fun i => (σ i).injective.comp hz₀) hd (fun i => ha (σ i))
  obtain ⟨U,hU,hm⟩ := hends z hL hn hz (hTwo.richMotionBound hz hB hSS)
  obtain ⟨h₁,h₂,_⟩ := hbud hn hL
  obtain ⟨E,G,hE,hs,hg,hord⟩ := hcoord.exists_regular_family hz h₁ h₂ U hm
  have hu : (U.card:ℝ) ≤ 12*C * L^(4/25:ℝ) * n^3 := hU.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_le hl (by norm_num)) hA) (by positivity))
  obtain ⟨hp,hq,hhalf⟩ := hrate hn (Nat.cast_nonneg _) hr (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    hcoord.loss hE hu
  have hmass := regular_comparison_mass hz hn (by rw [← hL]; exact hd) P E U
  rw [← hL] at hmass
  have hbound := hmass.trans hq
  refine ⟨a,t,b,R,P,E,U,G,hat,hR,hcoord,hp,hE,hU,hs,hg,hord,hbound,?_⟩
  unfold regularComparisons
  linarith only [hbound,hhalf]

end PriceEntropy
