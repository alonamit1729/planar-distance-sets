/-
# Part IV, Lemma `nc:lem:integral`(b): the chain of statements

See the header of `EQIFinal.lean`. Here: `Qset`, `D1`, `QProd`, the statements `EulerFactor`
(proved in `EQIEuler.lean`), `D1Form` (P), `QProdForm` (from `PrimeSum`, `EQISum.lean`), and the
exponent bookkeeping `genSeries_of`, `integralB_of_chain`.
-/
import ArithmeticRigidity.PartIV.EQIRankin

open MeasureTheory Filter Topology NumberField
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQI

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- `𝒬_γ`: the split primes `𝔭` of `F` with `γ ∈ {γ_𝔭, γ_𝔭⁻¹}` (proof of Lemma
`nc:lem:integral`(b)). -/
def Qset (γ : Ggrp K) : Set (PrimeF K) :=
  {𝔭 | ∃ 𝔓 : PrimeK K, LiesOver K 𝔓 𝔭 ∧ ¬ IsConjStablePrime K 𝔓 ∧
    (gammaP K 𝔓 = γ ∨ gammaP K 𝔓 = γ⁻¹)}

theorem pSetI_eq (γ : Ggrp K) (𝔪 : Ideal (𝓞 K.F)) :
    pSetI K γ 𝔪 = {𝔭 | 𝔪 ≤ 𝔭.asIdeal} ∩ Qset K γ := rfl

/-- `N𝔭^{-s}`. -/
def uP (𝔭 : PrimeF K) (s : ℂ) : ℂ := ((Ideal.absNorm 𝔭.asIdeal : ℕ) : ℂ) ^ (-s)

/-- The coefficients of `𝒟₁(s) = ∑_{𝔪 ∈ S} N𝔪^{-s}`. -/
def coeffS (n : ℕ) : ℝ := (SEq K n).card

theorem coeff_one (γ : Ggrp K) : coeff K γ 1 = coeffS K := by
  funext n; simp [coeff, coeffS]

/-- `𝒟₁(s) = ∑_{𝔪 ∈ S} N𝔪^{-s}` (proof of Lemma `nc:lem:dirichlet`(a)). -/
def D1 (s : ℂ) : ℂ := LSeries (fun n => (coeffS K n : ℂ)) s

/-- The product `∏_{𝔭 ∈ 𝒬_γ} (1 - (1-z) N𝔭^{-s})`. -/
def QProd (γ : Ggrp K) (z : ℝ) (s : ℂ) : ℂ :=
  ∏' 𝔭 : Qset K γ, (1 - ((1 - z : ℝ) : ℂ) * uP K 𝔭.1 s)

/-- **(P) The Euler product** (first sentence of the proof of Lemma `nc:lem:integral`(b)): for
`Re s > 1`, `∑_{𝔪 ∈ S} z^{𝗉_γ(𝔪)} N𝔪^{-s} = 𝒟₁(s) ∏_{𝔭 ∈ 𝒬_γ} (1 - (1-z) N𝔭^{-s})`, the product
being (unconditionally) convergent. -/
def EulerFactor (γ : Ggrp K) (z : ℝ) : Prop :=
  ∀ s : ℂ, 1 < s.re →
    Multipliable (fun 𝔭 : Qset K γ => 1 - ((1 - z : ℝ) : ℂ) * uP K 𝔭.1 s) ∧
    LSeries (fun n => (coeff K γ z n : ℂ)) s = D1 K s * QProd K γ z s

/-- **(P) `𝒟₁(s) = (s-1)^{-1/2} g₁(s)`** with `g₁` holomorphic near `Re s ≥ 1`, `g₁(1) ≠ 0` (proof
of Lemma `nc:lem:dirichlet`(a): `𝒟₁² = ζ_F L(·, χ) ℋ₁ = ζ_K ℋ₁'`, and "by (H) the function
`(s-1) 𝒟₁(s)²` is holomorphic without zeros" near `Re s ≥ 1`). Uses `HeckeZeta K.K` (or
`HeckeZeta K.F` and `HeckeL K.F` for `χ`). -/
def D1Form : Prop :=
  ∃ g : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) ∧ g 1 ≠ 0 ∧
    ∀ s : ℂ, 1 < s.re → D1 K s = (s - 1) ^ (-(1 / 2 : ℂ)) * g s

/-- **(P) `∏_{𝔭 ∈ 𝒬_γ} (1 - (1-z) N𝔭^{-s}) = (s-1)^{(1-z) κ_γ} g₂(s)`** with `g₂` holomorphic
near `Re s ≥ 1`, `g₂(1) ≠ 0` (proof of Lemma `nc:lem:integral`(b), from "The logarithm of the
product" to "holomorphic near `Re s ≥ 1`"). -/
def QProdForm (γ : Ggrp K) (z : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) ∧ g 1 ≠ 0 ∧
    ∀ s : ℂ, 1 < s.re →
      QProd K γ z s = (s - 1) ^ (((1 - z) * kappaG K γ : ℝ) : ℂ) * g s

/-- **Exponent bookkeeping**: the generating series is `(s-1)^{-ϖ} g(s)`,
`ϖ = 1/2 - (1-z) κ_γ`. -/
theorem genSeries_of (γ : Ggrp K) (z : ℝ) (h1 : EulerFactor K γ z) (h2 : D1Form K)
    (h3 : QProdForm K γ z) : GenSeries K γ z (varpi K γ z) := by
  obtain ⟨g₁, hg₁, hg₁1, hD⟩ := h2
  obtain ⟨g₂, hg₂, hg₂1, hQ⟩ := h3
  refine ⟨fun s => g₁ s * g₂ s, fun s hs => (hg₁ s hs).mul (hg₂ s hs), mul_ne_zero hg₁1 hg₂1,
    fun s hs => ?_⟩
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have : s.re = 1 := by rw [sub_eq_zero.1 h]; simp
    linarith
  rw [(h1 s hs).2, hD s hs, hQ s hs]
  have : (-((varpi K γ z : ℝ) : ℂ)) = -(1 / 2 : ℂ) + (((1 - z) * kappaG K γ : ℝ) : ℂ) := by
    unfold varpi; push_cast; ring
  rw [this, Complex.cpow_add _ _ hs1]
  ring

/-- **Lemma `nc:lem:integral`(b)** from Delange's theorem (D), the Euler product, and the two
factorisations at `z = 1/2`. -/
theorem integralB_of_chain (hD : Delange) (h1 : ∀ γ : Ggrp K, γ ≠ 1 → EulerFactor K γ (1 / 2))
    (h2 : D1Form K) (h3 : ∀ γ : Ggrp K, γ ≠ 1 → QProdForm K γ (1 / 2)) : IntegralB K :=
  integralB_of_genSeries K hD (fun γ hγ => genSeries_of K γ _ (h1 γ hγ) h2 (h3 γ hγ))

end
end EQI
end PartIV
end ArithmeticRigidity
