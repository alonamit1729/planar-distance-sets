module
public import Application.BoxSieveDegree
public import Application.PrimeProducts
import Mathlib.Tactic.Linarith

/-! # Degree from prime products inside the given box -/
public section
open Filter Finset Real Module
open scoped nonZeroDivisors
namespace PriceEntropy

/-- The §29 estimate from segment and matched box products, a sparse
comparison count, and estimates involving only distinct multipliers. -/
theorem box_degree_of_prime_products :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ T : ℝ in atTop,
    ∀ {R Y ι : Type} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Fintype Y] [DecidableEq Y] [Fintype ι]
    (K : Subfield ℂ) [Algebra R K] [IsFractionRing R K] [Module.Finite ℚ K]
    (x : Y → ℂ) (a b : ℂ) (z : Y → K)
    (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (P : PrimePairs I T ι),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    let S := T^(100000000:ℕ)
    2 ≤ n → S ≤ L^(1/1000:ℝ) → (finrank ℚ K:ℝ) ≤ (log T)^3 →
    Placement I T x z a b → (∀ σ, 0 < ρ σ) → (∏ σ, ρ σ) ≤ n * exp T * (I.absNorm:ℝ) →
    (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
    ((segmentLengths x).card:ℝ) ≤ n / √L → P.Products x z ρ a C → P.Multipliers x ρ a C →
    (finrank ℚ K:ℝ) ≤ H * log T ∧ (finrank ℚ K:ℝ) ≤ (log T)^(3/2:ℝ) := by
  obtain ⟨C₀,h₀,hsieve⟩ := PrimePairs.products_suffice
  refine ⟨C₀,h₀,?_⟩
  intro C hc
  have hc' : 1 ≤ 3*C^2 := by nlinarith only [h₀.trans hc]
  obtain ⟨H,hH,h⟩ := box_degree_of_sieve hc'
  refine ⟨H,hH,?_⟩
  filter_upwards [h,hsieve C hc] with T hb hw
  intro R Y ι _ _ _ _ _ _ _ K _ _ _ x a b z I ρ P n L S hn hs hk hp hρ hv hr hd hprod hm
  exact hb K x a b z I ρ P.stable hn hs hk hp.inj hp.scale hp.coord P.nonzero hρ hv hp.clear
    hr hd (hw P hp hρ hr hn hs hd hprod hm)

/-- Version for each fixed distance coefficient G ≥ 1, including 10. -/
theorem box_degree_of_prime_products_fixed {G : ℝ} (hG : 1 ≤ G) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ T : ℝ in atTop,
    ∀ {R Y ι : Type} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Fintype Y] [DecidableEq Y] [Fintype ι]
    (K : Subfield ℂ) [Algebra R K] [IsFractionRing R K] [Module.Finite ℚ K]
    (x : Y → ℂ) (a b : ℂ) (z : Y → K)
    (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (P : PrimePairs I T ι),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    let S := T^(100000000:ℕ)
    2 ≤ n → S ≤ L^(1/1000:ℝ) → (finrank ℚ K:ℝ) ≤ (log T)^3 →
    Placement I T x z a b → (∀ σ, 0 < ρ σ) → (∏ σ, ρ σ) ≤ n * exp T * (I.absNorm:ℝ) →
    (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
    ((segmentLengths x).card:ℝ) ≤ G * n / √L → P.Products x z ρ a C → P.Multipliers x ρ a C →
    (finrank ℚ K:ℝ) ≤ H * log T ∧ (finrank ℚ K:ℝ) ≤ (log T)^(3/2:ℝ) := by
  obtain ⟨C₀,h₀,hsieve⟩ := PrimePairs.products_suffice_fixed hG
  refine ⟨C₀,h₀,?_⟩
  intro C hc
  have hc' : 1 ≤ 3*C^2 := by nlinarith only [h₀.trans hc]
  obtain ⟨H,hH,h⟩ := box_degree_of_sieve_fixed hG hc'
  refine ⟨H,hH,?_⟩
  filter_upwards [h,hsieve C hc] with T hb hw
  intro R Y ι _ _ _ _ _ _ _ K _ _ _ x a b z I ρ P n L S hn hs hk hp hρ hv hr hd hprod hm
  exact hb K x a b z I ρ P.stable hn hs hk hp.inj hp.scale hp.coord P.nonzero hρ hv hp.clear
    hr hd (hw P hp hρ hr hn hs hd hprod hm)

end PriceEntropy
