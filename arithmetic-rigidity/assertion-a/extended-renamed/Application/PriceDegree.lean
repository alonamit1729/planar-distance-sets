module

public import Application.JetConsequences
public import Reusable.Combinatorics.ComplexIncidence
import Mathlib.Tactic.NormNum

/-! # The degree assertion in Price v1, with both incidence inputs proved -/

public section
open Filter Finset Real Module InformationTheory
open scoped ComplexConjugate nonZeroDivisors
namespace PriceEntropy


/-- Price, Hexagon 2612.03581v1, Assertion A. Uniformly for all sufficiently
large n, all the points lie in one conjugation-stable number field of the
specified degree after a single direct similarity. -/
theorem assertion_A_nine_twentieths :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ((P.offDiag.image (fun s => dist s.1 s.2)).card:ℝ) ≤ n / ((log (2*(n:ℝ)))^(9/20:ℝ)) →
      ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a*z+b ∈ F) ∧
        (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := by
  exact assertion_A_of_complex_incidence (B := 32) (by norm_num) Complex.graph_incidence_le

/-- The degree conclusion for a specified field under the box and
whole-square count hypotheses. The threshold is uniform in the data. -/
theorem box_degree :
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
  exact box_degree_of_complex_incidence (B := 32) (by norm_num) Complex.graph_incidence_le

theorem assertion_A :
    ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℂ, P.card = n →
      ((P.offDiag.image (fun s => dist s.1 s.2)).card:ℝ) ≤ n / √(log (2*(n:ℝ))) →
      ∃ (a b : ℂ) (F : Subfield ℂ), a ≠ 0 ∧ (∀ z ∈ P, a*z+b ∈ F) ∧
        (∀ t ∈ F, conj t ∈ F) ∧ FiniteDimensional ℚ F ∧
        (finrank ℚ F:ℝ) ≤ 100*(log (log (2*(n:ℝ))))^2 := by
  have tend : Tendsto (fun n : ℕ => log (2*(n:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num))
  filter_upwards [assertion_A_nine_twentieths, tend.eventually_ge_atTop 1] with n h hL
  have hc : (n:ℝ) / √(log (2*(n:ℝ))) ≤ n / (log (2*(n:ℝ)))^(9/20:ℝ) := by
    rw [sqrt_eq_rpow]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (rpow_pos_of_pos (zero_lt_one.trans_le hL) _)
      (rpow_le_rpow_of_exponent_le hL (by norm_num))
  exact fun P hp hd => h P hp (hd.trans hc)

end PriceEntropy
