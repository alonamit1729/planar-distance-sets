/-
Our statements (P2), (P3) and `PriceB`, word for word.

The definitions below are copied line for line, with their docstrings, from three files of our
Lean project `arithmetic-rigidity/lean` (Lean 4.37.1):

* `distSet`, `D`, `FewDistances` from `ArithmeticRigidity/Defs.lean` (under `open Complex`);
* `Lof`, `Wof`, `ConjStable`, `numberFieldOfFinite`, `IsRadii`, `IsBoxData`,
  `AdmitsBoxWithField`, `AdmitsBox`, `AdmitsBoxDegLE`, `LiesInFieldOfDegLE`, `PriceP2`,
  `PriceP3` from `ArithmeticRigidity/Price.lean` (under `open NumberField`);
* `PriceB` from `ArithmeticRigidity/PriceB.lean`.

This file imports Mathlib and nothing of Price's library, so no definition, notation or instance
of that library can change what the statement says. `explicit/` compares the definitions, printed
with every implicit argument, in the two versions of Lean.
-/
import Mathlib

section DefsLean

open Complex

namespace ArithmeticRigidity

/-- The set of distances `|p - q|`, `p ≠ q`, determined by a finite set of the plane `ℂ`. -/
noncomputable def distSet (P : Finset ℂ) : Finset ℝ :=
  P.offDiag.image fun pq => dist pq.1 pq.2

/-- `D P` is the number of distinct distances of `P` (paper, Section 1.1). -/
noncomputable def D (P : Finset ℂ) : ℕ := (distSet P).card

/-- The hypothesis `n ≥ n₀` and `D(P) ≤ c n / √(log 2n)` of the rigidity theorems. -/
def FewDistances (c : ℝ) (P : Finset ℂ) : Prop :=
  (D P : ℝ) ≤ c * P.card / Real.sqrt (Real.log (2 * P.card))

end ArithmeticRigidity

end DefsLean

section PriceLean

open NumberField

namespace ArithmeticRigidity

/-- `L = log (2 n)` for a set of `n` points (paper, Section 1.1). -/
noncomputable def Lof (P : Finset ℂ) : ℝ := Real.log (2 * P.card)

/-- `W = log L = log log (2 n)` for a set of `n` points. -/
noncomputable def Wof (P : Finset ℂ) : ℝ := Real.log (Lof P)

/-- A subfield of `ℂ` is stable under complex conjugation. -/
def ConjStable (K : IntermediateField ℚ ℂ) : Prop :=
  ∀ z ∈ K, (starRingEnd ℂ) z ∈ K

/-- A subfield of `ℂ` of finite degree over `ℚ` is a number field in Mathlib's sense. This
is the `NumberField` instance used in every definition below; it is not a global instance
and is supplied explicitly (`NumberField` is a `Prop`, so the choice of proof is immaterial). -/
theorem numberFieldOfFinite (K : IntermediateField ℚ ℂ)
    (h : FiniteDimensional ℚ K) : NumberField K :=
  { to_charZero := inferInstance, to_finiteDimensional := h }

/-- Radii `R_σ`, one for each embedding `σ : K → ℂ`, that are positive and equal at complex
conjugate embeddings `σ` and `conj ∘ σ` (`NumberField.ComplexEmbedding.conjugate σ`). -/
def IsRadii (K : IntermediateField ℚ ℂ) (R : (K →+* ℂ) → ℝ) : Prop :=
  (∀ σ, 0 < R σ) ∧ ∀ σ, R (ComplexEmbedding.conjugate σ) = R σ

/-! ### Boxes (Definition `qr:def:box`) and model sets (Definition `qr:def:modelset`) -/

/-- The conditions of Definition `qr:def:box` on given data: `S` a finite set, `T` the
parameter, `z ↦ a z + b` the similarity `φ`, `K₀` the field, `𝔞` the fractional ideal and
`R` the radii. They say

* `log |disc K₀| ≤ T`;
* `∏_σ R_σ ≤ |S| e^T N𝔞`, the product over all embeddings `σ : K₀ → ℂ` (both members of
  each conjugate pair), `N𝔞 = FractionalIdeal.absNorm 𝔞 ∈ ℚ` cast to `ℝ`;
* every `z' = a z + b`, `z ∈ S`, lies in `K₀`, has `|σ z'| ≤ R_σ` for all `σ`, and has an
  integer `1 ≤ m ≤ e^T` with `m z' ∈ 𝔞`.

That `a ≠ 0`, `K₀` is conjugation-stable, `𝔞 ≠ 0` and `R` is positive and equal at
conjugate embeddings is required in `AdmitsBox`. -/
def IsBoxData (S : Finset ℂ) (T : ℝ) (a b : ℂ) (K₀ : IntermediateField ℚ ℂ)
    [NumberField K₀] (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀)
    (R : (K₀ →+* ℂ) → ℝ) : Prop :=
  Real.log |(NumberField.discr K₀ : ℝ)| ≤ T ∧
  ∏ σ : K₀ →+* ℂ, R σ ≤ S.card * Real.exp T * ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) ∧
  ∀ z ∈ S, ∃ h : a * z + b ∈ K₀,
    (∀ σ : K₀ →+* ℂ, ‖σ ⟨a * z + b, h⟩‖ ≤ R σ) ∧
    ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) ≤ Real.exp T ∧ (m : K₀) * ⟨a * z + b, h⟩ ∈ 𝔞

/-- `S` admits a box of parameter `T` with field `K₀` (Definition `qr:def:box`): there are a
direct similarity `z ↦ a z + b` (`a ≠ 0`), a nonzero fractional ideal `𝔞` of `K₀` and
positive radii, equal at conjugate embeddings, satisfying `IsBoxData`. The field `K₀` is a
subfield of `ℂ` of finite degree, stable under complex conjugation. -/
def AdmitsBoxWithField (S : Finset ℂ) (T : ℝ) (K₀ : IntermediateField ℚ ℂ) : Prop :=
  ∃ hfin : FiniteDimensional ℚ K₀,
    haveI : NumberField K₀ := numberFieldOfFinite K₀ hfin
    ConjStable K₀ ∧
    ∃ a b : ℂ, a ≠ 0 ∧
    ∃ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K₀)) K₀, 𝔞 ≠ 0 ∧
    ∃ R : (K₀ →+* ℂ) → ℝ, IsRadii K₀ R ∧ IsBoxData S T a b K₀ 𝔞 R

/-- `S` admits a box of parameter `T` and degree `d` (Definition `qr:def:box`): the field
`K₀` of the box has `[K₀ : ℚ] = d`. -/
def AdmitsBox (S : Finset ℂ) (T : ℝ) (d : ℕ) : Prop :=
  ∃ K₀ : IntermediateField ℚ ℂ, Module.finrank ℚ K₀ = d ∧ AdmitsBoxWithField S T K₀

/-- `S` admits a box of parameter `T` and degree at most the real number `B`: a box of
parameter `T` and some degree `d` with `(d : ℝ) ≤ B`. This is how "a box of parameter
`L^δ` and degree at most `100 W²`" and "of degree at most `(log √T)³`" are read. -/
def AdmitsBoxDegLE (S : Finset ℂ) (T : ℝ) (B : ℝ) : Prop :=
  ∃ d : ℕ, (d : ℝ) ≤ B ∧ AdmitsBox S T d

/-- `P` lies, after a similarity, in a number field that is stable under complex conjugation
and of degree at most `B` (a real number; `B = 100 W²` in (P2)): there are a direct
similarity `z ↦ a z + b`, `a ≠ 0`, and a subfield `K ⊂ ℂ`, finite over `ℚ`,
conjugation-stable, with `([K : ℚ] : ℝ) ≤ B` and `a z + b ∈ K` for all `z ∈ P`. (An
orientation-reversing similarity would give the same notion, because `K` is
conjugation-stable.) -/
def LiesInFieldOfDegLE (P : Finset ℂ) (B : ℝ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ConjStable K ∧
    (Module.finrank ℚ K : ℝ) ≤ B ∧ ∀ z ∈ P, a * z + b ∈ K

/-- (P2), *The first box*, for the constant `δ₀` of the hypothesis. For every `c₁ < 1` and
every `c₀ < 0.9` there are `δ ∈ (0, δ₀/3)` and `n₁` such that every set `P ⊂ ℂ` with
`n ≥ n₁` points and `D(P) ≤ c₁ n / √L` that lies, after a similarity, in a number field
that is stable under complex conjugation and of degree at most `100 W²`, has a subset with
at least `c₀ n` points that admits a box of parameter `L^δ` and degree at most `100 W²`.
Here `L` and `W` are those of `P` (not of the subset).

Modelling choices: `c₁`, `c₀` range over all reals below `1`, `0.9` (the paper's wording;
for `c₁ ≤ 0` or `c₀ ≤ 0` the assertion is weaker than for positive values); `L^δ` is
`Real.rpow`; the two degree bounds are `LiesInFieldOfDegLE` and `AdmitsBoxDegLE` with the
real bound `100 * W ^ 2`. The field of the box is not required to be the field in which
`P` lies. -/
def PriceP2 (δ₀ : ℝ) : Prop :=
  ∀ c₁ : ℝ, c₁ < 1 → ∀ c₀ : ℝ, c₀ < 0.9 → ∃ δ : ℝ, 0 < δ ∧ δ < δ₀ / 3 ∧ ∃ n₁ : ℕ,
    ∀ P : Finset ℂ, n₁ ≤ P.card → FewDistances c₁ P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ S ⊆ P, c₀ * P.card ≤ S.card ∧ AdmitsBoxDegLE S (Lof P ^ δ) (100 * Wof P ^ 2)

/-- (P3), *Improving a box*, for the constant `δ₀` of the hypothesis. For every `θ < 1`
there are `C₀` and `T_θ` such that every finite set `P ⊂ ℂ` with `n` points and
`D(P) ≤ θ n / √L` that admits a box of parameter `T` and degree `d ≤ (log T)³`, where
`T_θ ≤ T ≤ L^{δ₀}`, has a subset with at least `n (1 - C₀ / (log T)⁴)` points that admits a
box of parameter `√T` and degree at most `(log √T)³`.

Modelling choices: `T`, `C₀`, `T_θ` are reals; `d` is a natural number with
`(d : ℝ) ≤ (log T)^3`; `L^{δ₀}` is `Real.rpow`; there is no lower bound on `n` (as in the
paper: `T_θ ≤ T ≤ L^{δ₀}` bounds `n` from below once `T_θ > 1`); the subset's box has
parameter `Real.sqrt T` and degree at most `(Real.log (Real.sqrt T))^3`, and its
parameters `L`, `n` in the conclusion are those of `P`. -/
def PriceP3 (δ₀ : ℝ) : Prop :=
  ∀ θ : ℝ, θ < 1 → ∃ C₀ Tθ : ℝ, ∀ (P : Finset ℂ) (T : ℝ) (d : ℕ),
    FewDistances θ P → AdmitsBox P T d → (d : ℝ) ≤ Real.log T ^ 3 →
    Tθ ≤ T → T ≤ Lof P ^ δ₀ →
    ∃ S ⊆ P, (P.card : ℝ) * (1 - C₀ / Real.log T ^ 4) ≤ S.card ∧
      AdmitsBoxDegLE S (Real.sqrt T) (Real.log (Real.sqrt T) ^ 3)

/-- Statement `B(c)`: Price's Assertion B, uniform in the set, for every fixed constant in the
bound on distances, with every proportion below `c`. -/
def PriceB (c : ℝ) : Prop :=
  ∀ C : ℝ, ∀ δ : ℝ, 0 < δ → ∀ c₀ : ℝ, c₀ < c → ∃ n₁ : ℕ,
    ∀ P : Finset ℂ, n₁ ≤ P.card → FewDistances C P →
      LiesInFieldOfDegLE P (100 * Wof P ^ 2) →
      ∃ S ⊆ P, c₀ * P.card ≤ S.card ∧ AdmitsBoxDegLE S (Lof P ^ δ) (100 * Wof P ^ 2)

end ArithmeticRigidity

end PriceLean
