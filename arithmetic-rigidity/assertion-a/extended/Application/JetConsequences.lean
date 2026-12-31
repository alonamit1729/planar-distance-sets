module

public import Application.PointConsequences
public import Application.JetCover

/-! # Assertion A and the box-degree application with complex incidences as input -/

public section
open Filter Finset Real Module InformationTheory
open scoped ComplexConjugate nonZeroDivisors
namespace PriceEntropy

/-- Assertion A for arbitrary planar sets using only the complex graph incidence
bound as external geometry. The spatial two-rich estimate is proved internally. -/
theorem assertion_A_of_complex_incidence {B : ℝ}
    (hb : 1 ≤ B) (g : ComplexGraphIncidence B) :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ((P.offDiag.image (fun s => dist s.1 s.2)).card:ℝ) ≤ n / ((log (2*(n:ℝ)))^(9/20:ℝ)) →
      ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a*z+b ∈ F) ∧
        (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := by
  obtain ⟨K,hk,two⟩ := Wall.equal_cap_two_rich
  exact assertion_A_of_point_partition hb g hk two

/-- The specified-field conclusion under the same external geometry
and the whole-square comparison count. -/
theorem box_degree_of_complex_incidence {B : ℝ}
    (hb : 1 ≤ B) (g : ComplexGraphIncidence B) :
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
  obtain ⟨K,hk,two⟩ := Wall.equal_cap_two_rich
  exact box_degree_of_point_partition hb g hk two

end PriceEntropy
