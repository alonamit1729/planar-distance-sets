module

public import Application.CountMiddle
public import Application.CountPartition
public import Application.WallRich
public import Application.AssertionFromRichPoints
public import Application.BoxDegree
import Mathlib.Tactic.Linarith

/-! # The degree conclusions using polynomial partitioning of lines -/

public section
open Filter Finset Real Module InformationTheory
open scoped ComplexConjugate nonZeroDivisors
namespace PriceEntropy

/-- Polynomial partitioning gives a bounded cover by small cells and
coplanar line classes, with an explicit loss in the richness threshold. -/
theorem LinePartition.richCellCover {C : ℝ} (part : LinePartition C) : RichCellCover C 1 := by
  intro L P s j d _ hpl hj hr hd
  obtain ⟨F,U,hF,hdeg,hu,hu',hcell⟩ := part.cells L P d hd
  obtain ⟨V,E,hv,hv',he,hwall⟩ := Wall.rich_points L P F hF hdeg hpl (by omega) hr
  refine ⟨U,V,E,P,Subset.rfl,by simp,hu,hu',hv,hv',he,?_⟩
  intro p hp
  by_cases hx : p ∈ E
  · exact Or.inl hx
  right
  by_cases hz : MvPolynomial.eval (Wall.coord p) F = 0
  · obtain ⟨A,ha,h⟩ := hwall p hp hz hx
    exact ⟨A,mem_union_right _ ha,h⟩
  · obtain ⟨A,ha,h⟩ := hcell p hp hz
    have := hr p hp
    exact ⟨A,mem_union_left _ ha,by omega⟩

/-- Assertion A for arbitrary planar sets from three standard geometric
inputs. The middle multiplicity bound is proved by partitioning lines. -/
theorem assertion_A_of_line_partition {B C K : ℝ}
    (hb : 1 ≤ B) (g : ComplexGraphIncidence B)
    (hc : 1 ≤ C) (part : LinePartition C)
    (hk : 0 ≤ K) (two : EqualCapTwoRich K) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ((P.offDiag.image (fun s => dist s.1 s.2)).card:ℝ) ≤ n / ((log (2*(n:ℝ)))^(9/20:ℝ)) →
      ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a*z+b ∈ F) ∧
        (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := by
  obtain ⟨hd,mid⟩ := part.richCellCover.middle le_rfl hb g hc
  exact assertion_A_of_rich_points hb g hd mid hk two

/-- The specified-field conclusion under the same external geometry
and the whole-square comparison count. -/
theorem box_degree_of_line_partition {B C D : ℝ}
    (hb : 1 ≤ B) (g : ComplexGraphIncidence B)
    (hc : 1 ≤ C) (part : LinePartition C)
    (hk : 0 ≤ D) (two : EqualCapTwoRich D) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ T : ℝ in atTop,
    ∀ {R Y : Type} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Fintype Y] [DecidableEq Y]
    (K : Subfield ℂ) [Algebra R K] [IsFractionRing R K] [Module.Finite ℚ K]
    (x : Y → ℂ) (a b : ℂ) (z : Y → K)
    (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    let S := T^(100000000:ℕ)
    (∀ v ∈ K, conj v ∈ K) → 2 ≤ n → S ≤ L^(1/1000:ℝ) →
    (finrank ℚ K:ℝ) ≤ (log T)^3 →
    Function.Injective x → a ≠ 0 → (∀ i, (z i:ℂ) = a*x i+b) →
    I ≠ 0 → (∀ σ, 0 < ρ σ) → (∏ σ, ρ σ) ≤ n * exp T * (I.absNorm:ℝ) →
    (∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*z i ∈ I) →
    (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
    n^3*L*S^(-3/5:ℝ) <
      ((sameFiberPairs (orderedSegments Y) (orderedSegments Y) (segmentLength x)).card:ℝ) →
    (finrank ℚ K:ℝ) ≤ H * log T ∧ (finrank ℚ K:ℝ) ≤ (log T)^(3/2:ℝ) := by
  obtain ⟨hd,mid⟩ := part.richCellCover.middle le_rfl hb g hc
  exact box_degree_of_whole_square (by nlinarith only [hb, hd]) (mid.spatial hd g hb)
    (two.spatial hk)

end PriceEntropy
