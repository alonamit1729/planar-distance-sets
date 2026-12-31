module

public import Application.DomainCapacity
public import Reusable.NumberTheory.DenominatorPart
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Translated input points in a matched domain

The paired samples may have different starting ideals and different radii.
The equality on translated differences permits the same proof in both orientations.
-/

public section
open Real Finset Module FractionalIdeal
open scoped nonZeroDivisors
namespace PriceEntropy

variable {R K Y : Type*} [CommRing R] [IsDedekindDomain R] [Field K]
    [Algebra R K] [IsFractionRing R K] [Algebra ℚ K]

/-- The domain box of (28.6). Each translated input point becomes a member
of the domain ideal after clearing four individual endpoint denominators.
The embedding bounds use both the input and the output box. -/
theorem matched_domain_box (z z' : Y → K) (j : Y) (u : K)
    (I₁ I₂ : FractionalIdeal R⁰ K) (r₁ r₂ : (K →ₐ[ℚ] ℂ) → ℝ) {T : ℝ}
    (hu : u ≠ 0) (he : ∀ i, u * (z i - z j) = z' i - z' j)
    (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0)
    (hr₁ : ∀ σ, 0 < r₁ σ) (hr₂ : ∀ σ, 0 < r₂ σ)
    (hden₁ : ∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*z i ∈ I₁)
    (hden₂ : ∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*z' i ∈ I₂)
    (hpt₁ : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ r₁ σ)
    (hpt₂ : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z' i)‖ ≤ r₂ σ) :
    let r := fun σ : K →ₐ[ℚ] ℂ => min (r₁ σ) (r₂ σ / ‖σ u‖)
    let I := I₁ * denominatorPart (spanSingleton R⁰ u * I₁ / I₂)
    I ≠ 0 ∧ (∀ σ, 0 < r σ) ∧
      (∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp (4*T) ∧ (m:K)*(z i-z j) ∈ I) ∧
      (∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i-z j)‖ ≤ 2*r σ) := by
  intro r I
  have hσ (σ : K →ₐ[ℚ] ℂ) : 0 < ‖σ u‖ :=
    norm_pos_iff.mpr ((map_ne_zero_iff σ σ.injective).mpr hu)
  refine ⟨mul_ne_zero hI₁ (denominatorPart_ne_zero
    (div_ne_zero (mul_ne_zero (spanSingleton_ne_zero_iff.mpr hu) hI₁) hI₂)),
    fun σ => lt_min (hr₁ σ) (div_pos (hr₂ σ) (hσ σ)), ?_, ?_⟩
  · intro i
    obtain ⟨a, ha, ha', hax⟩ := hden₁ i
    obtain ⟨b, hb, hb', hbx⟩ := hden₁ j
    obtain ⟨c, hc, hc', hcy⟩ := hden₂ i
    obtain ⟨e, he₀, he', hey⟩ := hden₂ j
    refine ⟨a*b*(c*e), Nat.mul_pos (Nat.mul_pos ha hb) (Nat.mul_pos hc he₀), ?_, ?_⟩
    · rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul,
        show 4*T = T+T+(T+T) by ring, exp_add, exp_add]
      gcongr
    · have h := sub_mem_mul_denominatorPart_of_clear
        (r := (a:R)) (r' := (b:R)) (s := (c:R)) (s' := (e:R)) hI₁ hu
        (by rw [map_natCast]; exact hax) (by rw [map_natCast]; exact hbx)
        (by rw [map_natCast]; exact hcy) (by rw [map_natCast]; exact hey) (he i)
      simpa only [map_mul, map_natCast, Nat.cast_mul] using h
  · intro i σ
    unfold r
    rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
    apply le_min
    · rw [map_sub, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hpt₁ i σ) (hpt₁ j σ))
    · rw [← mul_div_assoc, le_div_iff₀ (hσ σ), mul_comm, ← norm_mul, ← map_mul,
        he i, map_sub, two_mul]
      exact (norm_sub_le _ _).trans (add_le_add (hpt₂ i σ) (hpt₂ j σ))

/-- Price (28.7) directly for a pair of matched samples in the two original boxes.
The effective volume is computed from the multiplier, the two starting ideals
and the two arrays of radii. -/
theorem domain_estimates [Module.Free ℤ R] [Module.Finite ℤ R]
    [Module.Finite ℚ K] [Fintype Y]
    (z z' : Y → K) (j : Y) (u : K)
    (I₁ I₂ : FractionalIdeal R⁰ K) (r₁ r₂ : (K →ₐ[ℚ] ℂ) → ℝ) {T : ℝ}
    (hk : 2 ≤ Fintype.card Y) (hz : Function.Injective z)
    (hu : u ≠ 0) (he : ∀ i, u * (z i - z j) = z' i - z' j)
    (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0)
    (hr₁ : ∀ σ, 0 < r₁ σ) (hr₂ : ∀ σ, 0 < r₂ σ)
    (hden₁ : ∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*z i ∈ I₁)
    (hden₂ : ∀ i, ∃ m : ℕ, 0 < m ∧ (m:ℝ) ≤ exp T ∧ (m:K)*z' i ∈ I₂)
    (hpt₁ : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ r₁ σ)
    (hpt₂ : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z' i)‖ ≤ r₂ σ) :
    let r := fun σ : K →ₐ[ℚ] ℂ => min (r₁ σ) (r₂ σ / ‖σ u‖)
    let I := I₁ * denominatorPart (spanSingleton R⁰ u * I₁ / I₂)
    let d := (finrank ℚ K:ℝ)
    let M := (∏ σ, r σ) / (I.absNorm:ℝ)
    exp (-(d*(4*T+1))) ≤ M ∧ (Fintype.card Y:ℝ) ≤ exp (d*(8*T+4))*M := by
  intro r I d M
  obtain ⟨hI, hr, hden, hpt⟩ := matched_domain_box z z' j u I₁ I₂ r₁ r₂
    hu he hI₁ hI₂ hr₁ hr₂ hden₁ hden₂ hpt₁ hpt₂
  exact domain_capacity (fun i => z i - z j) I r hk
    (fun _ _ h => hz (sub_left_inj.mp h)) hI hr hden hpt

end PriceEntropy
