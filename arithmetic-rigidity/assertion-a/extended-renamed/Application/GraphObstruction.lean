module

public import Application.PlanarAffineGap
public import Application.CubicalLayout
import Mathlib.Tactic.Linarith

/-!
# Obstruction to sublinear conditional entropy deficit in planar comparisons
The field word, orthonormal coordinates and group labels may vary with
the scale. The spatial point-line incidence estimate is an external input.
-/

public section
open Asymptotics
open MeasureTheory Real Finset InformationTheory WithLp Filter Topology
namespace PriceEntropy

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 7000000


/-- The affine graph obstruction of Proposition 4.1 in point coordinates
with a cubical partition. Even without a boundary estimate, every sublinear
error is eventually smaller than the deficit for every admissible law. -/
theorem affine_graph_obstruction {F : Type} [Fintype F] [Nonempty F]
    (K : F → Type) [∀ f, RCLike (K f)] {C C₀ : ℝ} (C₁ : ℝ)
    (hC : 1 ≤ C) (h₀ : 0 ≤ C₀) (spatial : SpatialBound C)
    {ι : Type*} {l : Filter ι} {n r : ι → ℕ} {Q V J A : ι → ℝ}
    (hQ : Tendsto Q l atTop) (ha : ∀ᶠ i in l, 1 ≤ A i)
    (hV : ∀ᶠ i in l, Q i ^ 30 ≤ V i)
    (hVL : ∀ᶠ i in l, V i ≤ log (2 * (n i : ℝ)) ^ (2 / 25 : ℝ))
    (hr : ∀ᶠ i in l, (r i : ℝ) ≤ 10 * Q i ^ 2)
    (hJ : ∀ᶠ i in l, Q i ^ 12 ≤ J i)
    (hA : (fun i => A i + log (V i)) =o[l] fun i => (r i : ℝ))
    {ε : ι → ℝ} (hε : ε =o[l] fun i => (r i : ℝ)) :
    ∀ᶠ i in l, ∀ [_inst : NeZero (r i)] (f : Fin (r i) → F)
      {Y Λ : Type} [Fintype Y] [DecidableEq Y] [Fintype Λ] [DecidableEq Λ]
      (x : Y → ℂ) (s : Finset ((Y × Y) × (Y × Y))) (d : ↥s → ℝ)
      (S : Finset Y) (group : ↥s → Λ) (m : ℕ)
      (p : ∀ b : Fin (r i), PointBlock (K (f b)) Y ↥(motionLabels x s) (Q i)),
      let k := fun n => K (f (blockIndex (r i) n))
      ∀ (fine : ↥s → Fin (Module.finrank ℝ (Past k (r i))) → Fin (m ^ 2)),
      Fintype.card Y = n i → Function.Injective x →
      (∀ q ∈ s, IsComparison x q) →
      (∀ q ∈ s, let g := directMotion x q
                let k := ((directMatches x g.1 g.2).card : ℝ)
                let k₀ := exp (log (2 * (n i : ℝ)) ^ (3 / 20 : ℝ))
                k₀ ≤ k ∧ k ≤ (n i : ℝ) / k₀) →
      (∀ a : ↥s, a.val.1 ∈ S ×ˢ S ∧ a.val.2 ∈ S ×ˢ S) →
      (∀ a, 0 < d a) → ∑ a, d a = 1 →
      (∑ a, d a ^ 2 ≤ exp (A i) / ((n i : ℝ) ^ 3 * log (2 * (n i : ℝ)))) →

      CubicalLayout (K := k) (fun n => p (blockIndex (r i) n)) (r i) (J i) (V i)
        C₀ C₁ (labelOf x) (fun a => a.val) (allMatches x) S group m fine →
      ε i < 4 * (Module.finrank ℝ (TangentSum k (r i)) : ℝ) * J i -
        (-(∑ a, d a * log ((∑ b with group b = group a ∧ fine b = fine a, d b) /
          ∑ b with group b = group a, d b))) := by
  classical
  obtain ⟨δ,hδ,H⟩ := planar_affine_gap K hC h₀ spatial hQ ha hV hVL hr hJ hA
  filter_upwards [H,hε.bound hδ,hr,hQ.eventually (eventually_ge_atTop (2*C₁)),
    hQ.eventually (eventually_ge_atTop 1)] with i hi hei hri hqi hq1
  intro _ f Y Λ _ _ _ _ x s d S group m p k fine hcard hx hc hk hs hd hd₁ hsq P
  have h₁ : C₁ ≤ exp (Q i ^ 8) / 2 := by
    have hpow : Q i ≤ Q i ^ 8 := by
      simpa only [pow_one] using pow_le_pow_right₀ hq1 (show 1 ≤ 8 by decide)
    linarith only [hqi,hpow,add_one_le_exp (Q i ^ 8)]
  obtain ⟨⟨R⟩,hdef⟩ := P.realize hri h₁ hd
  have ht := hi (fun n => f (blockIndex (r i) n)) x s d S _ _ _ hcard hx hc hk hs hd hd₁ hsq R
  have he : ε i ≤ (r i : ℝ) * δ := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Nat.abs_cast, mul_comm] at hei
    exact (le_abs_self _).trans hei
  exact lt_of_le_of_lt he (ht.trans_eq hdef)

end PriceEntropy

