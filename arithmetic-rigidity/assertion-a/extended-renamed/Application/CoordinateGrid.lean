module

public import Application.ActiveComparisons
public import Application.TerminalGrid
import Application.ScaleAssignments
import Mathlib.Tactic.NormNum

/-! # Terminal grid from the two-order middle list -/
public section
open scoped Pointwise
open Finset Real Filter AnchorScale
open Complex (planeCoords)
namespace PriceEntropy

/-- Obtain all terminal data from a list containing the two orders except
on `U`. The subsystem used to generate the grid can be strictly smaller
than the input list. No bounds on the moduli of the input actions are required. -/
theorem eventually_coordinate_grid {C G A : ℝ}
    (hC : 0 ≤ C) (hG : 1 ≤ G) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ {Y : Type*} [Fintype Y] [DecidableEq Y]
      (S : Finset (ℂ × ℂ)) (z Z : Y → ℂ) (r w : ↥S → ℂ)
      (U : Finset ((Y × Y) × (Y × Y))),
      let n := (Fintype.card Y : ℝ)
      let K := exp (L^(3/20:ℝ))
      let V := L^(2/25:ℝ)
      let M := fun j : ↥S => directMatches z j.val.1 j.val.2
      let T := univ.filter fun j : ↥S => j.val.1 = 1
      let c : ℝ := 1 + 22 * (100*(25*(83+2)*8+2))
      let B := anchorCost G A
      L = log (2*n) → 2 ≤ n → Function.Injective z → Function.Injective Z →
      RichMotionBound z C → ((segmentLengths z).card : ℝ) ≤ n / (L^(9/20:ℝ)) →
      (∀ j : ↥S, ‖j.val.1‖ = 1) → (∀ j, K ≤ ((M j).card : ℝ)) →
      MiddleGeometry M T n K G →
      (∀ j, ∀ p ∈ M j, Z p.2 = r j * Z p.1 + w j) →
      (U.card : ℝ) ≤ A * L^(3/20:ℝ) * n^3 →
      (∀ q ∈ allComparisons z, q ∉ U → directMotion z q ∈ S ∧
        directMotion z ((q.1.1,q.2.2),(q.2.1,q.1.2)) ∈ S) →
      ∃ (o : Fin 2 → ℝ) (δ : ℝ), 0 < δ ∧
        let f := fun y => gridIndex o δ (planeCoords (Z y))
        ∃ E : Finset Y, n - E.card ≤ 12 * ((B + 1 + √(B + (8*C+1))) / L^(3/20:ℝ)) * n ∧
        E.Nonempty ∧ (∀ y, f y ∈ E.image f → y ∈ E) ∧
        let X := E.image f
        |log X.card - V| ≤ c * log L ∧
        ((X-X).card : ℝ) ≤ L^c * X.card ∧
        ∀ i ∈ X, ((E.filter fun y => f y = i).card : ℝ) * X.card ≤ n * L^c := by
  have hb : 0 ≤ anchorCost G A := hA.trans (le_max_left _ _)
  filter_upwards [eventually_active_comparisons hG hA,
    eventually_terminal_grid hC (by norm_num : (0:ℝ) ≤ 83) hb] with L hact hgrid
  intro Y _ _ S z Z r w U n K V M T c B hL hn hz hZ hGK hd hu hk hg ha hU hm
  let W := allComparisons z \ U
  have hw : ∀ q ∈ W, ∃ j, q.1 ∈ M j ∧ q.2 ∈ M j := by
    intro q hq
    obtain ⟨hc,he⟩ := mem_sdiff.mp hq
    exact ⟨⟨directMotion z q,(hm q hc he).1⟩,
      (directMotion_spec hz ((mem_allComparisons hz).mp hc)).2⟩
  obtain ⟨H,D,Q,hH,hD,hu',hne,hQ,hs,hcov⟩ := hact z Z M T r w W U hL hz hZ hd hg ha
    sdiff_subset hw (fun q hq => by
      by_cases e : q ∈ U
      · exact mem_union_right _ e
      exact mem_union_left _ (mem_sdiff.mpr ⟨hq,e⟩)) hU
  have hc : Q ⊆ allComparisons z := hQ.trans sdiff_subset
  obtain ⟨J,sys,a,a',hr,hsys,h₁,h₂⟩ := exists_scale_assignments S Q z Z r w H hne hz hZ hc ha
    (fun q hq => hm q (hc hq) (mem_sdiff.mp (hQ hq)).2) hs
  have hcount : (Fintype.card ↥(scales H) : ℝ) ≤ L^(83:ℝ) := by
    rw [Fintype.card_coe, show (83:ℝ) = ((83:ℕ):ℝ) by norm_num, rpow_natCast]
    exact hH
  exact hgrid z Z (fun j : ↥J => j.val.val.1) (fun j => j.val.val.2)
    (fun j => r j.val) (fun j => w j.val) sys (fun s => (s.val : ℂ)) Q U D a a' hL hn hz hZ hGK hd
    (fun j => hu j.val) (fun _ _ h => Subtype.ext (Subtype.ext h)) (fun j => hk j.val)
    hcount hr (fun j => ha j.val) hc hsys h₁ h₂ hD hu' hcov

end PriceEntropy
