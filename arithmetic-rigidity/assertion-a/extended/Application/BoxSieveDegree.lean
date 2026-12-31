module
public import Application.PriceDegree
public import Application.RectangleComparison

/-! # The specified-field bound assuming local sieve estimates -/
public section
open Filter Finset Real Module InformationTheory
open scoped ComplexConjugate nonZeroDivisors
namespace PriceEntropy

/-- Replace the global whole-square comparison premise in the §29
specified-field bound by local data and the distance hypothesis. -/
theorem box_degree_of_sieve {C : ℝ} (hc : 1 ≤ C) :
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
    ((segmentLengths x).card:ℝ) ≤ n / √L → HasWholeSieve x C T →
    (finrank ℚ K:ℝ) ≤ H * log T ∧ (finrank ℚ K:ℝ) ≤ (log T)^(3/2:ℝ) := by
  obtain ⟨H,hH,h⟩ := box_degree
  refine ⟨H,hH,?_⟩
  filter_upwards [h,whole_square_of_sieve hc] with T hb hw
  intro R Y _ _ _ _ _ _ K _ _ _ x a b z I ρ n L S hconj hn hs hk hx ha hz hi hp hv hm hr hd sw
  exact hb K x a b z I ρ hconj hn hs hk hx ha hz hi hp hv hm hr (by simpa only [neg_div,wholePairs] using hw x hn hs hx hd sw)

/-- Version for each fixed distance coefficient G ≥ 1, including 10. -/
theorem box_degree_of_sieve_fixed {G : ℝ} (hG : 1 ≤ G) {C : ℝ} (hc : 1 ≤ C) :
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
    ((segmentLengths x).card:ℝ) ≤ G * n / √L → HasWholeSieve x C T →
    (finrank ℚ K:ℝ) ≤ H * log T ∧ (finrank ℚ K:ℝ) ≤ (log T)^(3/2:ℝ) := by
  obtain ⟨H,hH,h⟩ := box_degree
  refine ⟨H,hH,?_⟩
  filter_upwards [h,whole_square_of_sieve_fixed hG hc] with T hb hw
  intro R Y _ _ _ _ _ _ K _ _ _ x a b z I ρ n L S hconj hn hs hk hx ha hz hi hp hv hm hr hd sw
  exact hb K x a b z I ρ hconj hn hs hk hx ha hz hi hp hv hm hr (by simpa only [neg_div,wholePairs] using hw x hn hs hx hd sw)

end PriceEntropy
