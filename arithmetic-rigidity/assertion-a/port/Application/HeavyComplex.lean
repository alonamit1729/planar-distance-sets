module

public import Application.HeavyComparisons
public import Reusable.Analysis.ComplexDegrees

/-!
# Complex heavy-endpoint comparisons at arbitrary grid scales

The source grid is unrestricted. The target grid uses coordinates
divided by the system scale, putting the norm of the resulting multiplier
between one and two. Both grid degrees are then at most one hundred.
-/

public section

open Finset Real MatchMass
open Complex (planeCoords)
namespace PriceEntropy

variable {Y γ τ : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ] [DecidableEq γ]
  [Fintype τ] {z : Y → ℂ} {u v : γ → ℂ} {C K₀ B t : ℝ}

local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)

/-- For every prescribed translated square grid, count the comparisons
whose two source masses differ by more than a factor of `t⁸` and whose
larger mass is at least `V/100`. Only the two affine actions on actual
matches and the common choice of scale within each comparison are needed
in addition to the rich-motion hypotheses. -/
theorem heavy_complex_comparisons (Q : Finset Pairs)
    (a a' : Pairs → γ) (sys : γ → τ) (Z : Y → ℂ)
    (r w : γ → ℂ) (ρ : τ → ℂ)
    (hr : ∀ j, 1 ≤ ‖r j / ρ (sys j)‖ ∧ ‖r j / ρ (sys j)‖ ≤ 2)
    (hz : Function.Injective z) (hn : 2 ≤ n) (hL : 1 ≤ L) (hc : 3*C ≤ L)
    (hC : 0 ≤ C) (hGK : RichMotionBound z C) (hK : 2 ≤ K₀)
    (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective fun j => (u j,v j))
    (hk : ∀ j, K₀ ≤ ((directMatches z (u j) (v j)).card : ℝ))
    (hB : 1 ≤ B) (hsysCount : (Fintype.card τ : ℝ) ≤ B)
    {V : ℝ} (hv : 0 < V) (ht : (10*L*B*100)^25 ≤ t)
    (hsize : 100 * (2*t^4/(V/100)) ≤ K₀)
    (hsys : ∀ q ∈ Q, sys (a' q) = sys (a q)) :
    let D := fun j => directMatches z (u j) (v j)
    (∀ j, ∀ p ∈ D j, Z p.2 = r j * Z p.1 + w j) →
    (∀ q ∈ Q, q.1 ∈ D (a q) ∧ q.2 ∈ D (a q)) →
    (∀ q ∈ Q, (q.1.1,q.2.2) ∈ D (a' q) ∧ (q.2.1,q.1.2) ∈ D (a' q)) →
    ∀ (o : Fin 2 → ℝ) (δ : ℝ), 0 < δ →
      let f := fun x => gridIndex o δ (planeCoords (Z x))
      let μ i := ((univ.filter fun x => f x = i).card : ℝ) / n
      ((Q.filter fun q => HeavyMismatch (t^8) (V/100) (μ (f q.1.1)) (μ (f q.2.1))).card : ℝ)
        ≤ (8*C+1)*n^3 := by
  intro D ha hD hD' o δ hδ f μ
  let g s y := gridIndex 0 δ (planeCoords (Z y / ρ s))
  have deg (j : γ) := Complex.gridIndex_degrees_of_mul (D j) Z (fun y => Z y / ρ (sys j))
    o 0 (r j / ρ (sys j)) (w j / ρ (sys j)) hδ (hr j).2
    ((hr j).1.trans (le_mul_of_one_le_left (norm_nonneg _) one_le_two))
    (fun p hp => by rw [ha j p hp, add_div, div_mul_eq_mul_div])
  have h100 : (4*(2:ℝ)+2)^2 ≤ 100 := by norm_num
  exact heavy_comparisons Q a a' f g sys hz hn hL hc hC hGK hK hu hinj hk hB hsysCount
    (by norm_num : (1:ℝ) ≤ 100) (by positivity : 0 < V/100) ht hsize hsys hD hD'
    (fun j i => ((deg j).1 i).trans h100) (fun j i => ((deg j).2 i).trans h100)

end PriceEntropy
