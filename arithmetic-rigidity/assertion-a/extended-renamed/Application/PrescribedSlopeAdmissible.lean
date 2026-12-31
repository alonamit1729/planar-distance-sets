module

public import Application.TerminalGrid
public import Application.PrescribedSlopePlanar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prescribed slopes without grid hypotheses

The regular comparison family used for the grid construction and the
list of middle motions tested against disks need not coincide.
-/
public section
open Finset Real Filter
namespace PriceEntropy

/-- Conditional prescribed-slope bound for (6.2). The first family
supplies the admissible comparisons, shared multiplier ranges and
omission budget. The second can include other middle motions. A single
retained set works for all disk locations and radii in the conclusion. -/
theorem eventually_prescribed_slope_of_admissible {C F A B : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hA : 0 ≤ A) (hB : 1 ≤ B) (hSS : SpatialBound B) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ τ Γ : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ]
      [DecidableEq γ] [Fintype τ] [Fintype Γ] [DecidableEq Γ] (z Z : Y → ℂ) (u v r w : γ → ℂ) (sys : γ → τ) (ρ : τ → ℂ)
      (Q U : Finset ((Y × Y) × (Y × Y))) (D : Finset (Y × Y))
      (a a' : ((Y × Y) × (Y × Y)) → γ) (u₁ v₁ r₁ w₁ : Γ → ℂ),
      let n := (Fintype.card Y : ℝ)
      let K := exp (L^(3/20:ℝ))
      let M := fun j => directMatches z (u j) (v j)
      let N := fun j => directMatches z (u₁ j) (v₁ j)
      L = log (2*n) → 2 ≤ n → Function.Injective z → Function.Injective Z →
      RichMotionBound z C → ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      (∀ j, ‖u j‖ = 1) → Function.Injective (fun j => (u j,v j)) →
      (∀ j, K ≤ ((M j).card : ℝ)) → (Fintype.card τ : ℝ) ≤ L^F →
      (∀ j, 1 ≤ ‖r j / ρ (sys j)‖ ∧ ‖r j / ρ (sys j)‖ ≤ 2) →
      (∀ j, ∀ p ∈ M j, Z p.2 = r j * Z p.1 + w j) →
      Q ⊆ allComparisons z → (∀ q ∈ Q, sys (a' q) = sys (a q)) →
      (∀ q ∈ Q, q.1 ∈ M (a q) ∧ q.2 ∈ M (a q)) →
      (∀ q ∈ Q, (q.1.1,q.2.2) ∈ M (a' q) ∧ (q.2.1,q.1.2) ∈ M (a' q)) →
      (D.card : ℝ) ≤ (A/L^(3/20:ℝ))*n^2 → (U.card : ℝ) ≤ A*L^(3/20:ℝ)*n^3 →
      (∀ q ∈ allComparisons z, (q.1.1,q.2.1) ∉ D →
        (q.1.2,q.2.2) ∉ D → q ∈ Q ∪ U) →
      (∀ j, ‖u₁ j‖ = 1) → Function.Injective (fun j => (u₁ j,v₁ j)) →
      (∀ j, K ≤ ((N j).card : ℝ)) → (∀ j, ((N j).card : ℝ) ≤ n/K) →
      (∀ j, ∀ p ∈ N j, Z p.2 = r₁ j * Z p.1 + w₁ j) →
      ∃ S : Finset Y, n - S.card ≤
        (12*(A + 1 + √(A + (8*C+1))) + 1) / L^(3/20:ℝ) * n ∧
        ∀ H : ℝ, (log L)^3 ≤ H → H ≤ L^(1/100:ℝ) →
        ∀ c : ℂ, c ≠ 0 →
          (∑ j with ‖r₁ j/c-1‖ ≤ exp (-1025*H), ((N j ∩ (S ×ˢ S)).card : ℝ)^2) ≤
            n^3 * exp (-100*H) := by
  filter_upwards [eventually_terminal_grid hC hF hA, eventually_prescribed_slope_planar
    (1 + 22 * (100*(25*(F+2)*8+2))) B hB hSS, eventually_ge_atTop (2:ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (3/20:ℝ))] with L hgrid hslope hl hh
  intro Y γ τ Γ _ _ _ _ _ _ _ z Z u v r w sys ρ Q U D a a' u₁ v₁ r₁ w₁ n K M N hL hn hz hZ hGK
    hd hu hinj hk hsysCount hr ha hQ hsys hD hD' hsmall hcost hcover hu₁ hinj₁ hk₁ hk₂ ha₁
  obtain ⟨o,δ,hδ,E,hloss,hne,_,hx,hsub,hupper⟩ := hgrid z Z u v r w sys ρ Q U D a a'
    hL hn hz hZ hGK hd hu hinj hk hsysCount hr ha hQ hsys hD hD' hsmall hcost hcover
  obtain ⟨S,hS,hcut,hdisk⟩ := hslope E z Z o δ u₁ v₁ r₁ w₁ hL hz hu₁ hinj₁ hk₁ hk₂ hne hδ
    hx hsub hupper (fun j p h => ha₁ j p (mem_inter.mp h).1)
  refine ⟨S,?_,hdisk⟩
  have hp := zero_lt_two.trans_le hl
  have he : exp (-(log L)^2) ≤ 1 / L^(3/20:ℝ) := by
    rw [one_div,rpow_def_of_pos hp,← exp_neg,exp_le_exp]
    change 3/20 ≤ log L at hh
    nlinarith only [hh]
  have he' := hcut.trans (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _))
  have hs : (E.card : ℝ) - S.card = (E \ S).card := by
    rw [card_sdiff_of_subset hS, Nat.cast_sub (card_le_card hS)]
  rw [← hs] at he'
  rw [add_div, mul_div_assoc]
  linarith only [hloss,he']

end PriceEntropy
