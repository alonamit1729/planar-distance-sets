module

public import Application.ComparisonEnds
public import Application.TwoRichQuadricBound
import Application.CoordinateConcentration
import Mathlib.Tactic.Positivity

/-! # A single affine coordinate, Price §6 -/
public section
open Finset Real Filter
namespace PriceEntropy

/-- The single-coordinate lemma of Price v1 conditional on the two
spatial incidence bounds. In fact, the affine law need only hold for
the actual middle motions. A single invertible change and a single set
work for every test. The slope estimate persists on all smaller sets.
The threshold is uniform in the points and the auxiliary coordinate. -/
theorem eventually_single_coordinate {B D : ℝ} (hB : 1 ≤ B)
    (hSS : SpatialBound B) (hTwo : SpatialTwoRichBound D) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y] (z Z : Y → ℂ),
      let n := (Fintype.card Y : ℝ)
      let K := exp (L^(3/20:ℝ))
      let h := (log L)^3
      let J := middleMotions z K
      let M := fun j : ↥J => directMatches z j.val.1 j.val.2
      ∀ r w : ↥J → ℂ,
      L = log (2*n) → 2 ≤ n → Function.Injective z → Function.Injective Z →
      ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      (∀ j, ∀ p ∈ M j, Z p.2 = r j * Z p.1 + w j) →
      ∃ (b : ℂ) (R : ℝ) (P : Finset Y), 0 < R ∧ n - P.card ≤ n/L^(3/50:ℝ) ∧
        (∀ x ∈ P, ‖(Z x-b)/(R:ℂ)‖ ≤ exp (1035*h)) ∧
        ∀ H : ℝ, h ≤ H → H ≤ L^(1/100:ℝ) →
          (∀ d : ℂ, ((P.filter fun x => ‖(Z x-b)/(R:ℂ)-d‖ ≤ exp (-1035*H)).card:ℝ)
            < n*exp (-H)) ∧
          ∀ P' ⊆ P, ∀ d : ℂ, d ≠ 0 →
            (∑ j with ‖r j/d-1‖ ≤ exp (-1035*H), ((M j ∩ (P' ×ˢ P')).card:ℝ)^2) ≤
              n^3*exp (-100*H) := by
  let C := max (D+1) 1 * (8*B)^2
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans (le_max_right _ _)) (sq_nonneg _)
  filter_upwards [eventually_comparison_ends hC,
    eventually_coordinate_concentration hC hB hSS (by positivity : 0 ≤ 12*C)]
    with L hends hconc
  intro Y _ _ z Z n K h J M r w hL hn hz hZ hd ha
  have hg : RichMotionBound z C := hTwo.richMotionBound hz hB hSS
  obtain ⟨U,hU,hm⟩ := hends z hL hn hz hg
  exact hconc J z Z r w U hL hn hz hZ hg hd (middleMotions_spec hz) ha hU hm

end PriceEntropy
