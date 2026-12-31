module

public import Application.PopularGrid
public import Reusable.Analysis.ComplexDegrees
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dyadic ranges of complex multipliers and popular sums

In the complex plane, rescaling targets by one complex number per system
makes the degree and ambiguity budgets absolute. The opposite multiplier
identity follows on the transformed points from the two orders themselves.
-/
public section
open Finset Real MatchMass
open Complex (planeCoords ofLp_coord mulMap mulMap_apply norm_mulMap)
namespace PriceEntropy

variable {Y γ τ : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ] [DecidableEq γ]
  [Fintype τ] {z : Y → ℂ} {u v : γ → ℂ} {C K₀ B T δ : ℝ}

local notation "Pairs" => ((Y × Y) × (Y × Y))
local notation "n" => (Fintype.card Y : ℝ)
local notation "L" => log (2 * n)
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "coord" => Complex.orthonormalBasisOneI.repr

/-- Complex-coordinate case of (5.6). The system scale `ρ` is shared by
the two target orders in each comparison. Its phase is unrestricted. -/
theorem popular_complex_comparisons (S : Finset Y) (Q : Finset Pairs)
    (a a' : Pairs → γ) (sys : γ → τ) (Z : Y → ℂ) (o : Fin 2 → ℝ)
    (r w : γ → ℂ) (ρ : τ → ℂ) (hδ : 0 < δ)
    (hZ : Function.Injective Z) (hQ : Q ⊆ allComparisons z)
    (hr : ∀ j, 1 ≤ ‖r j / ρ (sys j)‖ ∧ ‖r j / ρ (sys j)‖ ≤ 2)
    (hz : Function.Injective z) (hn : 2 ≤ n) (hL : 1 ≤ L) (hc : 3*C ≤ L)
    (hC : 0 ≤ C) (hGK : RichMotionBound z C) (hK : 2 ≤ K₀)
    (hu : ∀ j, ‖u j‖ = 1) (hinj : Function.Injective fun j => (u j,v j))
    (hk : ∀ j, K₀ ≤ ((directMatches z (u j) (v j)).card : ℝ))
    (hB : 1 ≤ B) (hsysCount : (Fintype.card τ : ℝ) ≤ B)
    (hT : (10*L*B*324)^100 ≤ T) (hsys : ∀ q ∈ Q, sys (a' q) = sys (a q)) :
    let D := fun j => directMatches z (u j) (v j) ∩ (S ×ˢ S)
    let f := fun y => gridIndex o δ (planeCoords (Z y))
    let μ := fun i => ((S.filter fun y => f y = i).card : ℝ) / n
    324 * (S.image f).card ≤ K₀ →
    (∀ j, ∀ p ∈ D j, Z p.2 = r j * Z p.1 + w j) →
    (∀ q ∈ Q, q.1 ∈ D (a q) ∧ q.2 ∈ D (a q)) →
    (∀ q ∈ Q, (q.1.1,q.2.2) ∈ D (a' q) ∧ (q.2.1,q.1.2) ∈ D (a' q)) →
    ((Q.filter fun q => ¬ Popular (S.image f) μ T (f q.1.1) (f q.2.1)).card : ℝ) ≤
      (8*C+1)*n^3 := by
  intro D f μ hsize ha hD hD'
  let M j := mulMap (r j / ρ (sys j))
  have hM (j) : ‖M j‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x => ?_
    unfold M
    rw [norm_mulMap]
    exact mul_le_mul_of_nonneg_right (hr j).2 (norm_nonneg _)
  have hi (j) (x : E) : ‖x‖ ≤ 2 * ‖M j x‖ := by
    unfold M
    rw [norm_mulMap]
    linarith only [mul_le_mul_of_nonneg_right (hr j).1 (norm_nonneg x),norm_nonneg x]
  have hneg (q) (hq : q ∈ Q) : M (a' q) = -M (a q) := by
    have hx := ha _ _ (hD q hq).1
    have hy := ha _ _ (hD q hq).2
    have hx' := ha _ _ (hD' q hq).1
    have hy' := ha _ _ (hD' q hq).2
    have hd := sub_ne_zero.mpr (hZ.ne ((mem_allComparisons hz).mp (hQ hq)).1)
    have he : r (a' q) = -r (a q) := by
      apply mul_right_cancel₀ hd
      simp only at hx' hy'
      rw [mul_sub, neg_mul, mul_sub]
      linear_combination hy - hx - hx' + hy'
    apply ContinuousLinearMap.ext
    intro x
    unfold M
    rw [neg_apply, mulMap_apply, mulMap_apply, he, hsys q hq,
      neg_div, neg_mul, map_neg]
  have he (j) (p) (hp : p ∈ D j) :
      coord (Z p.2 / ρ (sys j)) = M j (coord (Z p.1)) + coord (w j / ρ (sys j)) := by
    unfold M
    rw [mulMap_apply, (coord).symm_apply_apply, ha j p hp, add_div, div_mul_eq_mul_div, map_add]
  have hbc : (2 * (((2:ℝ) + 1) * Fintype.card (Fin 2) + 2) + 2)^Fintype.card (Fin 2) ≤ 324 :=
    by norm_num
  have h := popular_grid_comparisons S Q a a' sys (fun y => coord (Z y))
    (fun s y => coord (Z y / ρ s)) o (fun _ => 0) M (fun j => coord (w j / ρ (sys j)))
    hδ zero_le_two hM hi hneg hz hn hL hc hC hGK hK hu hinj hk hB hsysCount hbc hT hsys
  simp only [ofLp_coord] at h
  exact h hsize he hD hD'

end PriceEntropy
