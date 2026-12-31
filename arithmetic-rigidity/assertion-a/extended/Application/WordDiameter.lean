module

public import Application.DiagonalDiameter
public import Reusable.Analysis.SampledGrid
import Mathlib.Tactic.Positivity

/-! # A determinant-free projection diameter theorem -/

public section
open Finset
namespace PriceEntropy

/-- Finite projection diameter estimate for §7.2. Work in simultaneous
diagonal coordinates, so the projection `a` is unrestricted in norm.
A unit-square bound is imposed only on the words in the original projection.
There is no cardinality factor for the collection of words. -/
theorem diameter_of_word_grids {Y γ ι : Type*}
    [Fintype Y] [DecidableEq Y] [Fintype γ] [DecidableEq γ] [Fintype ι]
    (E : Finset Y) (z : Y → ι → ℂ) (M : γ → Finset (Y × Y)) (u : γ → ι → ℂ)
    (a : ι → ℂ) {N b U ε D : ℝ} (hN : 1 ≤ N)
    (hb : 0 ≤ b) (hU : 0 ≤ U) (he : 0 < ε) (he' : ε ≤ 1) (hD : 0 ≤ D)
    (hu : ∀ j i, ‖u j i‖ ≤ U)
    (hg : (N^(Fintype.card ι))^4*D ≤ (Fintype.card Y:ℝ)^3)
    (ha : ∀ j, ∀ p ∈ M j, ∀ q ∈ M j, z p.2-z q.2 = u j * (z p.1-z q.1))
    (hslope : ∀ i, ∀ c : ℂ, c ≠ 0 →
      (∑ j with ‖u j i/c-1‖ ≤ ε, ((M j ∩ (E ×ˢ E)).card:ℝ)^2) ≤ D)
    (hm : ∀ T ⊆ E ×ˢ E, b*Fintype.card Y/2 ≤ (T.card:ℝ) → (Fintype.card Y:ℝ)^3 <
      (((univ.biUnion fun j => M j ×ˢ M j).filter fun q =>
        (q.1.1,q.2.1) ∈ T ∧ (q.1.2,q.2.2) ∈ T).card:ℝ))
    (hsize : (Fintype.card Y:ℝ)/2 + (Fintype.card ι:ℝ)^2*b ≤ E.card)
    (hw : ∀ w ∈ diagonalWords u (Fintype.card ι),
      ((E.image fun x => Real.gridIndex 0 1 (Complex.planeCoords ((a*w) ⬝ᵥ z x))).card:ℝ) ≤ N) :
    ∃ P ⊆ E, (E.card:ℝ)-P.card ≤ (Fintype.card ι:ℝ)^2*b ∧
      ∀ x ∈ P, ∀ y ∈ P, ‖a ⬝ᵥ z x - a ⬝ᵥ z y‖ ≤
        (2:ℝ)^(Fintype.card ι) *
          (4000 * (2:ℝ)^(Fintype.card ι) * (1+U) / ε)^(Fintype.card ι) := by
  classical
  let R := (diagonalWords u (Fintype.card ι)).image (fun w => a*w)
  obtain ⟨W,_,hW,ht⟩ := exists_test_grid E z R hN (by
    intro f hf
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hf
    exact hw w hw')
  have h := diameter_of_diagonal_net E W z M u hb hU he he' hD hu
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hW 4) hD).trans hg)
    ha hslope hm univ {a} ((2:ℝ)^(Fintype.card ι)) (by positivity)
    (by rw [card_univ,← sq]; exact hsize) (by simp) (by
      rw [card_univ]
      intro x hx
      obtain ⟨y,hy,ht'⟩ := ht x hx
      refine ⟨y,hy,?_⟩
      intro f hf w hw'
      rw [mem_singleton.mp hf,dotProduct_sub]
      exact ht' _ (mem_image_of_mem _ hw'))
  rw [card_univ,← sq] at h
  obtain ⟨P,hP,hl,hdiam⟩ := h
  exact ⟨P,hP,hl,hdiam _ (mem_singleton_self _)⟩

end PriceEntropy
