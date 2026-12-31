module

public import Application.PopularComparisons
public import Reusable.Analysis.AffineDegrees
public import Reusable.Analysis.AffineGridSums
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Popular sums on affine grids in both orders

Price v1 §§5.3–5.4. The source and target coordinates are already in their
chosen units. Both origins and the target system may vary as specified below.
The transformation on a match can use a nonfaithful coordinate map.
-/
public section
open Finset Real MatchMass
namespace PriceEntropy

variable {Y γ τ ι : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ] [DecidableEq γ]
  [Fintype τ] [Fintype ι] [DecidableEq ι]
  {z : Y → ℂ} {u v : γ → ℂ} {C K₀ b B T δ U : ℝ}

local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)
local notation "E" => EuclideanSpace ℝ ι
local notation "d" => (Fintype.card ι : ℝ)

/-- Estimate (5.6) from the prescribed affine actions, including all
non-generating matches of the second motion. The linear maps must have
opposite signs in each comparison. No degree or sum bound is assumed. -/
theorem popular_grid_comparisons (S : Finset Y) (Q : Finset Pairs)
    (a a' : Pairs → γ) (sys : γ → τ) (Z : Y → E) (Z' : τ → Y → E)
    (o : ι → ℝ) (o' : τ → ι → ℝ) (M : γ → E →L[ℝ] E) (w : γ → E)
    (hδ : 0 < δ) (hU : 0 ≤ U) (hM : ∀ j, ‖M j‖ ≤ U)
    (hi : ∀ j x, ‖x‖ ≤ U * ‖M j x‖)
    (hneg : ∀ q ∈ Q, M (a' q) = -M (a q))
    (hz : Function.Injective z) (hn : 2 ≤ n) (hL : 1 ≤ L) (hc : 3*C ≤ L)
    (hC : 0 ≤ C) (hGK : RichMotionBound z C) (hK : 2 ≤ K₀)
    (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective fun j => (u j,v j))
    (hk : ∀ j, K₀ ≤ ((directMatches z (u j) (v j)).card : ℝ))
    (hB : 1 ≤ B) (hsysCount : (Fintype.card τ : ℝ) ≤ B)
    (hb : (2 * ((U + 1) * d + 2) + 2)^Fintype.card ι ≤ b)
    (hT : (10*L*B*b)^100 ≤ T) (hsys : ∀ q ∈ Q, sys (a' q) = sys (a q)) :
    let D := fun j => directMatches z (u j) (v j) ∩ (S ×ˢ S)
    let f := fun y => gridIndex o δ (Z y)
    let μ := fun i => ((S.filter fun y => f y = i).card : ℝ) / n
    b * (S.image f).card ≤ K₀ →
    (∀ j, ∀ p ∈ D j, Z' (sys j) p.2 = M j (Z p.1) + w j) →
    (∀ q ∈ Q, q.1 ∈ D (a q) ∧ q.2 ∈ D (a q)) →
    (∀ q ∈ Q, (q.1.1,q.2.2) ∈ D (a' q) ∧ (q.2.1,q.1.2) ∈ D (a' q)) →
    ((Q.filter fun q => ¬ Popular (S.image f) μ T (f q.1.1) (f q.2.1)).card : ℝ) ≤
      (8*C+1)*n^3 := by
  intro D f μ hsize ha hD hD'
  let g s y := gridIndex (o' s) δ (Z' s y)
  have hd : (2 * (U*d) + 2)^Fintype.card ι ≤ b := by
    refine le_trans (pow_le_pow_left₀ (by positivity) ?_ _) hb
    linarith only [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
  have hb' : 1 ≤ b := by
    refine le_trans (one_le_pow₀ ?_) hd
    linarith only [mul_nonneg hU (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  have hdeg (j) := gridIndex_degrees_of_affine (D j) Z (Z' (sys j)) o (o' (sys j))
    (M j) (w j) hδ (hM j) (hi j) (ha j)
  refine popular_comparisons S Q a a' f g sys hz hn hL hc hC hGK hK hu hinj hk hB hsysCount
    hb' hsize hT hsys hD hD' (fun j i => ((hdeg j).1 i).trans hd)
    (fun j i => ((hdeg j).2 i).trans hd) ?_
  intro j p _
  let A := Q.filter fun q => a q = j
  have hs (q) (h : q ∈ A) : sys (a' q) = sys j := by
    obtain ⟨hq,rfl⟩ := mem_filter.mp h
    exact hsys q hq
  have hm (q) (h : q ∈ A) : M (a' q) = -M j := by
    obtain ⟨hq,rfl⟩ := mem_filter.mp h
    exact hneg q hq
  have h₀ (q) (h : q ∈ A) : Z' (sys j) q.1.2 = M j (Z q.1.1) + w j := by
    obtain ⟨hq,rfl⟩ := mem_filter.mp h
    exact ha _ _ (hD q hq).1
  have h₁ := card_gridIndex_sum_le_of_opposite A a' D sys (sys j) Z Z' o o' M (M j) w
    (w j) hδ hU (hi j) hs hm ha h₀ (fun q h => (hD' q (mem_filter.mp h).1).2) p.1 p.2
  unfold A at h₁
  rw [filter_filter] at h₁
  exact h₁.trans hb

end PriceEntropy
