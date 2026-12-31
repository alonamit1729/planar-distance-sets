module

public import Application.TerminalGridOfBand
public import Application.FirstCrossingComparison
public import Application.HeavyComplex
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Producing terminal grid data from a list of regular multiplier ranges

The comparison law and the affine action are required on the original
configuration. We find the grid and the mass band inside the proof.
There is no union bound over dyadic levels.
-/

public section
open scoped Pointwise
open Finset Real Filter
open Complex (planeCoords)
namespace PriceEntropy

private theorem crossing_budget {F : ℝ} (hF : 0 ≤ F) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℝ, 0 < n → L = log (2*n) →
      let t := L^(25*(F+2))
      let v := exp (-(L^(2/25:ℝ)))
      1/n < v ∧ v ≤ 1 ∧ (10*L*L^F*100)^25 ≤ t ∧
        100 * (2*t^4/(v/100)) ≤ exp (L^(3/20:ℝ)) := by
  filter_upwards [eventually_ge_atTop (32400:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<23/25)).eventually (eventually_ge_atTop 2),
    eventually_band_size (25*(F+2)*8) (by positivity)] with L hl hh hsize
  intro n hn hL t v
  have hl' : 1 ≤ L := by linarith only [hl]
  have hp := zero_lt_one.trans_le hl'
  have hsm : 2 * L^(2/25:ℝ) ≤ L := by
    refine (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ L^(2/25:ℝ))).trans_eq ?_
    rw [← rpow_add hp]
    norm_num
  have ht : 1 ≤ t := one_le_rpow hl' (by positivity)
  refine ⟨?_,exp_le_one_iff.mpr (by simp [rpow_nonneg hp.le]),?_,?_⟩
  · unfold v
    rw [← log_lt_log_iff (by positivity) (exp_pos _), log_div one_ne_zero hn.ne',
      log_one,log_exp]
    rw [log_mul (by norm_num) hn.ne'] at hL
    linarith only [hsm,hl,hL,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  · have h₀ : 10 * L * L^F * 100 ≤ L^(F+2 : ℝ) := by
      rw [rpow_add hp, rpow_two]
      linarith only [mul_le_mul_of_nonneg_right (show 1000 ≤ L by linarith only [hl])
        (show 0 ≤ L * L^F by positivity)]
    refine (pow_le_pow_left₀ (by positivity) h₀ 25).trans_eq ?_
    rw [← rpow_mul_natCast hp.le]
    unfold t
    norm_num [mul_comm]
  · have he : L^(25*(F+2)*8) = t^8 := by
      simpa using rpow_mul_natCast hp.le (25*(F+2)) 8
    rw [he] at hsize
    refine le_trans ?_ hsize
    unfold v
    rw [exp_neg]
    field_simp
    linarith only [one_le_pow₀ ht (n := 4)]

/-- Terminal label data in (6.3), at the retuned scale, with a single
error budget covering the two losses. The admissible comparisons use
a polynomial number of target scales. The grid, the selected sample
and all three terminal bounds are conclusions. -/
theorem eventually_terminal_grid {C F A : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y γ τ : Type*} [Fintype Y] [DecidableEq Y] [Fintype γ]
      [DecidableEq γ] [Fintype τ] (z Z : Y → ℂ) (u v r w : γ → ℂ) (sys : γ → τ) (ρ : τ → ℂ)
      (Q U : Finset ((Y × Y) × (Y × Y))) (D : Finset (Y × Y))
      (a a' : ((Y × Y) × (Y × Y)) → γ),
      let n := (Fintype.card Y : ℝ)
      let K := exp (L^(3/20:ℝ))
      let V := L^(2/25:ℝ)
      let M := fun j => directMatches z (u j) (v j)
      let c := 1 + 22 * (100*(25*(F+2)*8+2))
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
      ∃ (o : Fin 2 → ℝ) (δ : ℝ), 0 < δ ∧
        let f := fun y => gridIndex o δ (planeCoords (Z y))
        ∃ E : Finset Y, n - E.card ≤ 12 * ((A + 1 + √(A + (8*C+1))) / L^(3/20:ℝ)) * n ∧
        E.Nonempty ∧ (∀ y, f y ∈ E.image f → y ∈ E) ∧
        let X := E.image f
        |log X.card - V| ≤ c * log L ∧
        ((X-X).card : ℝ) ≤ L^c * X.card ∧
        ∀ i ∈ X, ((E.filter fun y => f y = i).card : ℝ) * X.card ≤ n * L^c := by
  have hF' : 0 ≤ 25*(F+2)*8 := by positivity
  filter_upwards [eventually_ge_atTop (32400:ℝ),eventually_ge_atTop (3*C),
    crossing_budget hF, eventually_popular_count_threshold hC hA,
    eventually_terminal_grid_of_band hC hF' hA] with L hl hc hbud hbound hgrid
  intro Y γ τ _ _ _ _ _ z Z u v r w sys ρ Q U D a a' n K V M c hL hn hz hZ hGK hd
    hu hinj hk hsysCount hr ha hQ hsys hD hD' hsmall hcost hcover
  have hl' : 1 ≤ L := by linarith only [hl]
  have hp := zero_lt_one.trans_le hl'
  have hn' := zero_lt_two.trans_le hn
  have hK : 2 ≤ K := by
    have h : 1 ≤ L^(3/20:ℝ) := one_le_rpow hl' (by norm_num)
    exact le_trans (by linarith : 2 ≤ L^(3/20:ℝ) + 1) (add_one_le_exp _)
  let t := L^(25*(F+2))
  obtain ⟨hv,hv',ht,hsize⟩ := hbud n hn' hL
  obtain ⟨he,hε⟩ := hbound hn' hL
  have heavy := heavy_complex_comparisons (t := t) Q a a' sys Z r w ρ hr hz hn (hl'.trans_eq hL)
    (hc.trans_eq hL) hC hGK hK hu hinj hk (one_le_rpow hl' hF) hsysCount
    (exp_pos (-V)) (by rw [← hL]; exact ht) hsize hsys ha hD hD'
  have ht₁ : 1 ≤ t := one_le_rpow hl' (by positivity)
  obtain ⟨o,δ,hδ,S,hS,hfull,hband,_⟩ := exists_planar_mass_band_of_comparisons
    Q U D (ε := (A + 1 + √(A + (8*C+1))) / L^(3/20:ℝ)) hz hZ hn (by rw [← hL]; exact hd) hv hv' (one_le_pow₀ ht₁)
    hQ hcover hsmall hcost (by rw [← hL]; exact he) heavy
  have hhalf : n ≤ 2 * S.card := by
    linarith only [hS, mul_le_mul_of_nonneg_right hε hn'.le,hn]
  have heq : t^8 = L^(25*(F+2)*8) := by simpa using (rpow_mul_natCast hp.le (25*(F+2)) 8).symm
  rw [heq] at hband
  have hs := hsysCount.trans (rpow_le_rpow_of_exponent_le hl'
    (show F ≤ 25*(F+2)*8 by linarith only [hF]))
  obtain ⟨E,hE,hstep,hne,hclosed,hX⟩ := hgrid S z Z o δ u v r w sys ρ Q U D a a'
    hL hn hz hZ hGK hd hhalf hδ hband hu hinj hk hs hr
    (fun j p h => ha j p (mem_inter.mp h).1) hQ hsys hD hD' hsmall hcost
    (fun q h h₁ h₂ => hcover q h (mem_sdiff.mp h₁).2 (mem_sdiff.mp h₂).2)
  refine ⟨o,δ,hδ,E,?_,hne,?_,hX⟩
  · linarith only [hS,hstep]
  · intro y hy
    exact hclosed y (hfull y (image_mono _ hE hy)) hy

end PriceEntropy
