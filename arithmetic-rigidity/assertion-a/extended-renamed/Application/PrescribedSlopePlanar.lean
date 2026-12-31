module

public import Application.PrescribedSlopeSpatial
public import Application.PlanarIncidence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The prescribed-slope bound for planar motions

The original coordinate `z` parametrizes the actual directed matches.
Only the transformed coordinate `Z` is used in the terminal labels
and the prescribed-slope disk. The two actions need not coincide.
-/

public section

open Real Filter Finset Function
open Complex (planeCoords)
open scoped Pointwise
namespace PriceEntropy

/-- Planar form of (6.2) for any finite injective list of middle
motions. Its inputs are the spatial incidence theorem, the affine
action in the transformed coordinate, and the terminal data (6.3)
at the retuned exponent. No subgroup, progression or prescribed
slope estimate is required as a hypothesis. -/
theorem eventually_prescribed_slope_planar (C B : ℝ) (hB : 1 ≤ B) (hSS : SpatialBound B) :
    ∀ᶠ L : ℝ in atTop, ∀ {α γ : Type*} [Fintype α] [DecidableEq α]
      [Fintype γ] [DecidableEq γ] (E : Finset α) (z Z : α → ℂ) (a : Fin 2 → ℝ)
      (δ : ℝ) (u t v w : γ → ℂ),
      let n := (Fintype.card α : ℝ)
      let K := exp (L^(3/20:ℝ))
      let i := fun x => Real.gridIndex a δ (planeCoords (Z x))
      let X := E.image i
      let M := fun g => directMatches z (u g) (t g)
      let N := fun A : Finset α => fun g => M g ∩ (A ×ˢ A)
      L = log (2*n) → Injective z →
      (∀ g, ‖u g‖ = 1) → Injective (fun g => (u g,t g)) →
      (∀ g, K ≤ ((M g).card : ℝ)) → (∀ g, ((M g).card : ℝ) ≤ n / K) →
      E.Nonempty → 0 < δ →
      |log X.card - L ^ (2/25 : ℝ)| ≤ C * log L →
      ((X-X).card : ℝ) ≤ L ^ C * X.card →
      (∀ j ∈ X, ((E.filter fun x => i x = j).card : ℝ) * X.card ≤ n * L^C) →
      (∀ g, ∀ p ∈ N E g, Z p.2 = v g * Z p.1 + w g) →
      ∃ A ⊆ E, ((E \ A).card : ℝ) ≤ n * exp (-(log L)^2) ∧
      ∀ H : ℝ, (log L)^3 ≤ H → H ≤ L^(1/100:ℝ) →
      ∀ c : ℂ, c ≠ 0 →
        (∑ g with ‖v g/c-1‖ ≤ exp (-1025*H), ((N A g).card : ℝ)^2) ≤
          n^3 * exp (-100*H) := by
  have hb : 1 ≤ (8*B)^2 := one_le_pow₀ (by linarith only [hB])
  filter_upwards [eventually_prescribed_slope_spatial C _ hb,eventually_ge_atTop (4:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 3/20)).eventually
      (eventually_ge_atTop (8*B))] with L hs h₁ h₂
  intro α γ _ _ _ _ E z Z a δ u t v w n K i X M N hL hz hu hi hl hh hE hδ hx hk hf ha
  have hn : 2 ≤ n := by
    have hpos : 0 < n := by
      have hcard := card_pos.mpr hE
      exact Nat.cast_pos.mpr (hcard.trans_le (card_le_univ _))
    linarith only [h₁,hL,log_le_sub_one_of_pos (mul_pos (by norm_num : (0:ℝ) < 2) hpos)]
  have hK : 8*B ≤ K := h₂.trans (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
  exact hs E Z a δ n M _ v w hL
    (middleGeometry_of_planar hz hn hu hi hK hB hl hh hSS) hE hδ hx hk hf ha

end PriceEntropy
