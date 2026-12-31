module
public import Application.PrimeWeights
public import Application.PrimeDomain
public import Application.DomainLoss
import Mathlib.Tactic.Positivity

/-! # The slope-dependent quantities in Price §28.3–5 -/
@[expose] public noncomputable section
open Real Finset IsDedekindDomain FractionalIdeal
open scoped ComplexConjugate nonZeroDivisors
open Classical
namespace PriceEntropy

variable {R ι Y : Type*} [CommRing R] [IsDedekindDomain R] [Module.Finite ℤ R]
  {K : Subfield ℂ} [Algebra R K] [IsFractionRing R K]
  {I : FractionalIdeal R⁰ K} {T : ℝ}

namespace PrimePairs
variable (P : PrimePairs I T ι)

open Module
variable [Module.Free ℤ R] [Fintype ι] [Module.Finite ℚ K] [Fintype Y]
variable {x : Y → ℂ} {z : Y → K} {A B : ℂ} {ρ : (K →ₐ[ℚ] ℂ) → ℝ}

/-- Domain volume in (28.6). The slope parameter is in the original plane.
All quantities inside the product are in the field placement. -/
def volume (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (A : ℂ) (b : Bool) (u : ℂ) : ℝ :=
  let v := fieldSlope K A b (u,0)
  let J := P.inputIdeal b * denominatorPart (P.ratio A b (u,0))
  (∏ σ : K →ₐ[ℚ] ℂ, min (ρ (P.inputEmbedding b σ)) (ρ σ / ‖σ v‖)) / (J.absNorm:ℝ)

/-- Sum of reciprocal residue characteristics over marked pairs. -/
def markMass (A : ℂ) (b : Bool) (u : ℂ) : ℝ :=
  ∑ i with P.shift A b (u,0) i ≠ 0, (1:ℝ) / P.p i

/-- The summand in the exceptional estimate, before the choice of weight
and after summing out translations. The positive part matters only off the
set of realized slopes. -/
def charge (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (A : ℂ) (b : Bool) (u : ℂ) : ℝ :=
  let t := P.markMass A b u
  exp ((finrank ℚ K:ℝ) * (8*T+4)) * max (P.volume ρ A b u) 0 *
    exp (10*t) * (exp (-(T^10)/2) + t)

omit [Module.Finite ℚ K] [Module.Free ℤ R] in
/-- Reciprocal weights are nonnegative, even off the set of realized labels. -/
theorem markMass_nonneg (A : ℂ) (b : Bool) (u : ℂ) : 0 ≤ P.markMass A b u :=
  sum_nonneg fun _ _ => by positivity

/-- Absolute charge used to sum over arbitrary translations. -/
theorem charge_nonneg (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (A : ℂ) (b : Bool) (u : ℂ) :
    0 ≤ P.charge ρ A b u := by
  have ht := P.markMass_nonneg A b u
  dsimp only [charge]
  positivity

omit [Fintype ι] in
/-- Translation does not affect the volume. Every realized label has positive
volume and satisfies the upper capacity bound with the displayed constant. -/
theorem volume_bound (h : Placement I T x z A B)
    (hρ : ∀ σ, 0 < ρ σ) (hpt : ∀ i, ∀ σ : K →ₐ[ℚ] ℂ, ‖σ (z i)‖ ≤ ρ σ)
    (b : Bool) {a : ℂ × ℂ} (ha : a ∈ orientLabels x b) :
    0 < P.volume ρ A b a.1 ∧
    (orientCount x b a:ℝ) ≤ exp ((finrank ℚ K:ℝ) * (8*T+4)) * P.volume ρ A b a.1 :=
  let he := P.domain_estimates h ρ hρ hpt b ha
  ⟨lt_of_lt_of_le (exp_pos _) he.1, he.2⟩

/-- Domain loss in (28.8). -/
def loss (x : Y → ℂ) (ρ : (K →ₐ[ℚ] ℂ) → ℝ) (A : ℂ) (b : Bool) (a : ℂ × ℂ) :=
  domainError T (domainSlack (P.volume ρ A b a.1) (orientCount x b a)) (P.markMass A b a.1)

end PrimePairs
end PriceEntropy
