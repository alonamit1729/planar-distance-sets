module
public import Application.BoxPrimeProducts
public import Application.PrimeCover
import Application.EulerMultipliers
import Mathlib.Tactic.Linarith

/-! # The degree bound without any exceptional-moment or multiplier hypothesis -/
public section
open Filter Finset Real Module IsDedekindDomain
open scoped nonZeroDivisors
namespace PriceEntropy

/-- Price §29 for the specified field, conditional on the prime list, one
prime sum, segment-product and matched-domain estimates and the sparse
geometric count. In particular the two exceptional moments are conclusions
of the proof, with no upper bound assumed on the number of multipliers. -/
theorem box_degree_of_prime_cover :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ T : ℝ in atTop,
    ∀ {R Y ι κ : Type} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Fintype Y] [DecidableEq Y] [Fintype ι] [Fintype κ]
    (K : Subfield ℂ) [Algebra R K] [IsFractionRing R K] [Module.Finite ℚ K]
    (x : Y → ℂ) (a b : ℂ) (z : Y → K)
    (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (P : PrimePairs I T ι)
    (v : κ → HeightOneSpectrum R),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    let S := T^(100000000:ℕ)
    2 ≤ n → S ≤ L^(1/1000:ℝ) → (finrank ℚ K:ℝ) ≤ (log T)^3 →
    Placement I T x z a b → (∀ σ, 0 < ρ σ) → (∏ σ, ρ σ) ≤ n * exp T * (I.absNorm:ℝ) →
    (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
    ((segmentLengths x).card:ℝ) ≤ n / √L → P.Products x z ρ a C → P.PrimeCover v L →
    (finrank ℚ K:ℝ) ≤ H * log T ∧ (finrank ℚ K:ℝ) ≤ (log T)^(3/2:ℝ) := by
  obtain ⟨C₀,h₀,he⟩ := box_degree_of_prime_products
  refine ⟨C₀,h₀,?_⟩
  intro C hc
  obtain ⟨H,hH,h⟩ := he C hc
  refine ⟨H,hH,?_⟩
  filter_upwards [h,eventually_ge_atTop (10000:ℝ)] with T hb ht
  have ht' : 100 ≤ T := by linarith only [ht]
  intro R Y ι κ _ _ _ _ _ _ _ _ K _ _ _ x a b z I ρ P v n L S hn hs hk hp hρ hv hr hd hprod hm
  exact hb K x a b z I ρ P hn hs hk hp hρ hv hr hd hprod
    (P.multipliers hp hρ hr hv ht' hk hn (P.covers_of_size hp hρ hr hv ht' hk hn hs hm)
      (P.budget_of_cover ht hk hm) (h₀.trans hc))

/-- Version for each fixed distance coefficient G ≥ 1, including 10. -/
theorem box_degree_of_prime_cover_fixed {G : ℝ} (hG : 1 ≤ G) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C ≥ C₀, ∃ H : ℝ, 1 ≤ H ∧ ∀ᶠ T : ℝ in atTop,
    ∀ {R Y ι κ : Type} [CommRing R] [IsDedekindDomain R]
    [Module.Free ℤ R] [Module.Finite ℤ R] [Fintype Y] [DecidableEq Y] [Fintype ι] [Fintype κ]
    (K : Subfield ℂ) [Algebra R K] [IsFractionRing R K] [Module.Finite ℚ K]
    (x : Y → ℂ) (a b : ℂ) (z : Y → K)
    (I : FractionalIdeal R⁰ K) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (P : PrimePairs I T ι)
    (v : κ → HeightOneSpectrum R),
    let n : ℝ := Fintype.card Y
    let L := log (2*n)
    let S := T^(100000000:ℕ)
    2 ≤ n → S ≤ L^(1/1000:ℝ) → (finrank ℚ K:ℝ) ≤ (log T)^3 →
    Placement I T x z a b → (∀ σ, 0 < ρ σ) → (∏ σ, ρ σ) ≤ n * exp T * (I.absNorm:ℝ) →
    (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ) →
    ((segmentLengths x).card:ℝ) ≤ G * n / √L → P.Products x z ρ a C → P.PrimeCover v L →
    (finrank ℚ K:ℝ) ≤ H * log T ∧ (finrank ℚ K:ℝ) ≤ (log T)^(3/2:ℝ) := by
  obtain ⟨C₀,h₀,he⟩ := box_degree_of_prime_products_fixed hG
  refine ⟨C₀,h₀,?_⟩
  intro C hc
  obtain ⟨H,hH,h⟩ := he C hc
  refine ⟨H,hH,?_⟩
  filter_upwards [h,eventually_ge_atTop (10000:ℝ)] with T hb ht
  have ht' : 100 ≤ T := by linarith only [ht]
  intro R Y ι κ _ _ _ _ _ _ _ _ K _ _ _ x a b z I ρ P v n L S hn hs hk hp hρ hv hr hd hprod hm
  exact hb K x a b z I ρ P hn hs hk hp hρ hv hr hd hprod
    (P.multipliers hp hρ hr hv ht' hk hn (P.covers_of_size hp hρ hr hv ht' hk hn hs hm)
      (P.budget_of_cover ht hk hm) (h₀.trans hc))

end PriceEntropy
