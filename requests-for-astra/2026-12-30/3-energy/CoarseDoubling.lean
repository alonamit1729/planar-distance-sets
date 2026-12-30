import Application.CountMiddle
import Application.PointPartition
import Application.JetCover
import Application.EqualCapIncidence
import Application.SpatialSummation
import Application.TwoRichQuadricBound
import Application.RichMotionEnergy
import Application.ComparisonEnds
import Application.CoordinateGrid
import Application.PlanarIncidence
import Application.ChartGrid
import Application.PopularExtraction
import Reusable.Combinatorics.ComplexIncidence
import Mathlib.Tactic

/-!
# Small doubling at a coarse scale, for every planar set with few distances

Written by Claude, 30 December 2026. Lean 4.36.0, Mathlib fc4f59e577feb1a4956671bc04ac18aaaf8cd842.

`PriceEntropy.eventually_coordinate_grid` is stated for an arbitrary coordinate `Z` on which the
retained motions act affinely. This file takes `Z` to be the planar coordinate `z` itself and
supplies every hypothesis from declarations of the archive that build without
`Application/RestoreStage.lean`. The result is a statement about every finite planar set with at
most `n / √(log 2n)` distances: all but `A n / L^(3/20)` of its points lie in the cells of a square
grid whose set `X` of occupied cells has about `exp (L^(2/25))` elements and satisfies
`|X - X| ≤ L^c |X|`, with no cell holding more than `L^c n / |X|` points.
-/

open PriceEntropy Finset Real Filter
open scoped Pointwise
open Complex (planeCoords)

theorem replay_coarse_doubling :
    ∃ c A : ℝ, ∀ᶠ L : ℝ in atTop, ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      let n := (Fintype.card Y : ℝ)
      L = log (2*n) → 2 ≤ n → Function.Injective z →
      ((segmentLengths z).card : ℝ) ≤ n / √L →
      ∃ (o : Fin 2 → ℝ) (δ : ℝ), 0 < δ ∧
        let f := fun y => gridIndex o δ (planeCoords (z y))
        ∃ E : Finset Y, n - E.card ≤ A / L^(3/20:ℝ) * n ∧ E.Nonempty ∧
        let X := E.image f
        |log X.card - L^(2/25:ℝ)| ≤ c * log L ∧
        ((X-X).card : ℝ) ≤ L^c * X.card ∧
        ∀ i ∈ X, ((E.filter fun y => f y = i).card : ℝ) * X.card ≤ n * L^c := by
  obtain ⟨K₂, hk, two⟩ := Wall.equal_cap_two_rich
  have hb : (1:ℝ) ≤ 32 := by norm_num
  have g : ComplexGraphIncidence 32 := Complex.graph_incidence_le
  obtain ⟨hd, mid⟩ := point_richCellCover.middle (by decide) hb g (by norm_num)
  have hsb : ∃ B : ℝ, 1 ≤ B ∧ SpatialBound B :=
    ⟨_, by nlinarith only [hd], mid.spatial hd g hb⟩
  obtain ⟨B, hB, hss⟩ := hsb
  have htwo := two.spatial hk
  have hrm : ∃ C : ℝ, 0 ≤ C ∧ ∀ {Y : Type} [Fintype Y] [DecidableEq Y] (z : Y → ℂ),
      Function.Injective z → RichMotionBound z C := by
    refine ⟨_, ?_, fun z hz => htwo.richMotionBound hz hB hss⟩
    positivity
  obtain ⟨C, hC, hrich⟩ := hrm
  have hG : (1:ℝ) ≤ (8*B)^2 := one_le_pow₀ (by linarith only [hB])
  have hA : (0:ℝ) ≤ 12*C := by positivity
  refine ⟨1 + 22 * (100*(25*(83+2)*8+2)),
    12 * (anchorCost ((8*B)^2) (12*C) + 1 + √(anchorCost ((8*B)^2) (12*C) + (8*C+1))), ?_⟩
  filter_upwards [eventually_coordinate_grid hC hG hA, eventually_comparison_ends hC,
    ((tendsto_exp_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ)<3/20))).eventually
      (eventually_ge_atTop (8*B)))] with L hgrid hends hK
  intro Y _ _ z n hL hn hz hdist
  obtain ⟨U, hU, hm⟩ := hends z hL hn hz (hrich z hz)
  let J := middleMotions z (exp (L^(3/20:ℝ)))
  let u := fun j : ↥J => j.val.1
  let v := fun j : ↥J => j.val.2
  have hu : ∀ j, ‖u j‖ = 1 := fun j => (middleMotions_spec hz j).1
  have hi : Function.Injective (fun j => (u j, v j)) := fun _ _ e => Subtype.ext e
  have h₁ : ∀ j : ↥J, exp (L^(3/20:ℝ)) ≤ ((directMatches z (u j) (v j)).card:ℝ) :=
    fun j => (middleMotions_spec hz j).2.1
  have h₂ : ∀ j : ↥J, ((directMatches z (u j) (v j)).card:ℝ) ≤ n / exp (L^(3/20:ℝ)) :=
    fun j => (middleMotions_spec hz j).2.2
  have hg := middleGeometry_of_planar hz hn hu hi hK hB h₁ h₂ hss
  have ha : ∀ j : ↥J, ∀ p ∈ directMatches z (u j) (v j), z p.2 = u j * z p.1 + v j :=
    fun j p hp => (mem_directMatches.mp hp).symm
  obtain ⟨o, δ, hδ, E, hloss, hne, _, hx, hsub, hupper⟩ :=
    hgrid J z z u v U hL hn hz hz (hrich z hz) hdist hu h₁ hg ha hU hm
  exact ⟨o, δ, hδ, E, hloss.trans_eq (by ring), hne, hx, hsub, hupper⟩

#check @replay_coarse_doubling
#print axioms replay_coarse_doubling
#print axioms PriceEntropy.eventually_coordinate_grid
#print axioms PriceEntropy.eventually_chart_grid
#print axioms PriceEntropy.popular_extraction
