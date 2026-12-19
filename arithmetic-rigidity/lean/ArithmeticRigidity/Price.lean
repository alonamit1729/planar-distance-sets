/-
Theorem C of the paper: rigidity on Price's assertions. STATEMENTS ONLY.

Paper: `arithmetic-rigidity/hexagon/part1.tex` in this repository. This file states

* the boxes of Definition `qr:def:box` (Price, Definition 1.1) and the model sets of
  Definition `qr:def:modelset`;
* Hypothesis `qr:hyp:P` (the assertions (P1), (P2), (P3) read from Price's manuscript,
  Hexagon 2612.03581v1) as `PriceHypothesis`;
* the statement `MS*` of Definition `qr:def:MSstar` and the dense-subset theorem for all
  fields (Theorem `qr:thm:MSall`);
* Theorem C (`qr:thm:introC` = `qr:thm:headline`, first sentence).

Every `sorry` carries one of the tags

* `PRICE`           : an assertion of Price's manuscript (with the constants of Hypothesis
                      `qr:hyp:P`; see Remark `qr:rem:readings` of the paper for what this
                      rests on); to be filled by the formalization of Price.
* `PAPER`           : proved in the paper (Parts I to IV), not formalized here.
* `PAPER-DEDUCTION` : the deduction of Theorem C from the inputs, proved in Part I, not
                      yet formalized.

Conventions used throughout (they are those of the paper):

* The plane is `ℂ`, a finite set of the plane is a `Finset ℂ`, and `n = P.card`.
* `L = log (2 n)` and `W = log L` (`Lof`, `Wof` below) are real numbers. All bounds in
  which they occur (`100 W²`, `L^δ`, `(log T)³`, `e^T`) are inequalities between real
  numbers; natural numbers (cardinalities, degrees, the integers `m_z`) are cast to `ℝ`.
  `L ^ δ` is `Real.rpow`.
* The hypothesis `D(P) ≤ c n / √L` is `FewDistances c P` of `Defs.lean` (verbatim that
  inequality, with `L = log (2 n)`).
* A similarity is a *direct* similarity `z ↦ a z + b`, `a ≠ 0`. Wherever the paper says
  "after a similarity" the target is stable under complex conjugation, so allowing
  orientation-reversing similarities would change nothing.
* A number field is `K : IntermediateField ℚ ℂ` with `FiniteDimensional ℚ K`; "stable under
  complex conjugation" is `ConjStable K`.
-/
import ArithmeticRigidity.Inputs

open NumberField

namespace ArithmeticRigidity

/-! ### Conventions -/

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

/-- The model set `M(𝔞, R) = {z ∈ 𝔞 : |σ z| ≤ R_σ for all embeddings σ} ⊂ K ⊂ ℂ`
(Definition `qr:def:modelset`), as a subset of `ℂ`. -/
def modelSet (K : IntermediateField ℚ ℂ) [NumberField K]
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (R : (K →+* ℂ) → ℝ) : Set ℂ :=
  {z | ∃ h : z ∈ K, (⟨z, h⟩ : K) ∈ 𝔞 ∧ ∀ σ : K →+* ℂ, ‖σ ⟨z, h⟩‖ ≤ R σ}

/-! ### Hypothesis `qr:hyp:P`: the assertions taken from Price's manuscript -/

/-- `P` lies, after a similarity, in a number field that is stable under complex conjugation
and of degree at most `B` (a real number; `B = 100 W²` in (P2)): there are a direct
similarity `z ↦ a z + b`, `a ≠ 0`, and a subfield `K ⊂ ℂ`, finite over `ℚ`,
conjugation-stable, with `([K : ℚ] : ℝ) ≤ B` and `a z + b ∈ K` for all `z ∈ P`. (An
orientation-reversing similarity would give the same notion, because `K` is
conjugation-stable.) -/
def LiesInFieldOfDegLE (P : Finset ℂ) (B : ℝ) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ConjStable K ∧
    (Module.finrank ℚ K : ℝ) ≤ B ∧ ∀ z ∈ P, a * z + b ∈ K

/-- (P1), *Degree*. There is `n_A` such that for every `n ≥ n_A` and every `n`-point set
`P ⊂ ℂ` with `D(P) ≤ n / √L`, normalized so that `0, 1 ∈ P`, the field `ℚ(P)` is a number
field, stable under complex conjugation, of degree at most `100 W²`.

Modelling choices.
* "Normalized so that `0, 1 ∈ P`" is the hypothesis `0 ∈ P ∧ 1 ∈ P` on `P`; the statement
  quantifies over the sets that contain `0` and `1`. (Every set with at least two points is
  similar to such a set, and `D`, `n`, `L`, `W` are invariant under similarities.)
* `ℚ(P)` is `IntermediateField.adjoin ℚ (P : Set ℂ)`, the subfield of `ℂ` generated by the
  points of `P` as complex numbers.
* "Is a number field of degree at most `100 W²`" is: finite-dimensional over `ℚ`, with
  `(finrank : ℝ) ≤ 100 * W ^ 2`. -/
def PriceP1 : Prop :=
  ∃ nA : ℕ, ∀ P : Finset ℂ, nA ≤ P.card → FewDistances 1 P → (0 : ℂ) ∈ P → (1 : ℂ) ∈ P →
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (P : Set ℂ)) ∧
    ConjStable (IntermediateField.adjoin ℚ (P : Set ℂ)) ∧
    (Module.finrank ℚ (IntermediateField.adjoin ℚ (P : Set ℂ)) : ℝ) ≤ 100 * Wof P ^ 2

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

/-- Hypothesis `qr:hyp:P` of the paper: there is a constant `δ₀ > 0` for which (P1), (P2)
and (P3) hold. ((P1) does not involve `δ₀`.) -/
def PriceHypothesis : Prop :=
  ∃ δ₀ : ℝ, 0 < δ₀ ∧ PriceP1 ∧ PriceP2 δ₀ ∧ PriceP3 δ₀

/-- PRICE: Assertion A of Price's manuscript, as stated there (Remark `qr:rem:readings`:
"(P1) is Assertion A of [Price] as stated there"). Not proved here. -/
theorem price_P1 : PriceP1 := by
  sorry -- PRICE: Assertion A (as stated in the manuscript)

/-- PRICE: Assertions B and C of Price's manuscript with the constants read from their
proofs (Remark `qr:rem:readings` (a)-(d)): (P2) is Assertion B at every fixed `c₁ < 1` with
retention `c₀ < 0.9` (Sections 18, 21, 22 and 25 of the manuscript, version 1), and (P3) is
Assertion C at every fixed `θ < 1` (Sections 28 to 32), with one constant `δ₀ > 0` for both
(the manuscript has `δ₀ = 10⁻¹³` in Assertion C and every `δ > 0` in Assertion B). These
are NOT the literal statements of Assertions B and C. Not proved here. -/
theorem price_P2_P3 : ∃ δ₀ : ℝ, 0 < δ₀ ∧ PriceP2 δ₀ ∧ PriceP3 δ₀ := by
  sorry -- PRICE: Assertion B (Sections 18, 21, 22, 25) and Assertion C (Sections 28-32)

/-- Hypothesis `qr:hyp:P`. Depends on `price_P1` and `price_P2_P3` (PRICE). -/
theorem price_hypothesis : PriceHypothesis := by
  obtain ⟨δ₀, hδ₀, h2, h3⟩ := price_P2_P3
  exact ⟨δ₀, hδ₀, price_P1, h2, h3⟩

/-! ### The statement `MS*` (Definition `qr:def:MSstar`) and Theorem `qr:thm:MSall` -/

/-- `MS*(K, κ)` of Definition `qr:def:MSstar`, for a number field `K ⊂ ℂ` that is stable
under complex conjugation and not contained in `ℝ` (a `CField`): for every (nonzero)
fractional ideal `𝔞` of `K` and every `δ' > 0` there is `n₁` such that for all radii
`(R_σ)_σ`, positive and equal at conjugate embeddings, and all finite sets
`S ⊆ M(𝔞, R)` with `|S| ≥ max (n₁, δ' ∏_σ R_σ / N𝔞)` one has `D(S) ≥ κ |S| / √(log |S|)`.

Modelling choices: the paper's definition is made for `κ > 0`; here `κ` is any real number.
"Fractional ideal" is read as nonzero fractional ideal (Mathlib's `FractionalIdeal`
includes `0`). `|S| ≥ max (n₁, x)` is written as the two hypotheses `n₁ ≤ |S|`, `x ≤ |S|`. -/
def MSstar (K : CField) (κ : ℝ) : Prop :=
  haveI : NumberField K.K := numberFieldOfFinite K.K K.finite
  ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → ∀ δ' : ℝ, 0 < δ' →
    ∃ n₁ : ℕ, ∀ (R : (K.K →+* ℂ) → ℝ) (S : Finset ℂ), IsRadii K.K R →
      (S : Set ℂ) ⊆ modelSet K.K 𝔞 R → n₁ ≤ S.card →
      δ' * (∏ σ : K.K →+* ℂ, R σ) / ((FractionalIdeal.absNorm 𝔞 : ℚ) : ℝ) ≤ S.card →
      κ * S.card / Real.sqrt (Real.log S.card) ≤ D S

/-- The first assertion of Theorem `qr:thm:MSall` (dense subsets of model sets, all fields,
all ideals, all radii) for a function `κ` of the field: `MS*(K, κ')` holds for every
`κ' < κ_K`. -/
def DenseSubsetBoundGeneral (κ : CField → ℝ) : Prop :=
  ∀ K : CField, ∀ κ' : ℝ, κ' < κ K → MSstar K κ'

/-- PAPER: Theorem `qr:thm:MSall` (Parts II to IV) and Theorem `qr:thm:gap` of Part I, for
the constants `κ_K` of the paper. Not formalized. -/
theorem paper_dense_subsets_general :
    ∃ κ : CField → ℝ, DenseSubsetBoundGeneral κ ∧ Gap κ := by
  sorry -- PAPER: Theorem qr:thm:MSall and Theorem qr:thm:gap

/-! ### Theorem C -/

/-- The conclusion of Theorem C for a constant `c₀`: for every `c < c₀` there is `n₀(c)`
such that every planar set `P` with `n ≥ n₀` points and `D(P) ≤ c n / √(log 2n)` is similar
to a subset of the triangular lattice. (Identical to `RigidityBelow` of `Main.lean`.) -/
def RigidityBelow' (c₀ : ℝ) : Prop :=
  ∀ c : ℝ, c < c₀ → ∃ n₀ : ℕ, ∀ P : Finset ℂ, n₀ ≤ P.card → FewDistances c P →
    SimilarToSubsetOfTriLattice P

/-- Theorem C (deduction): Hypothesis `qr:hyp:P`, the dense-subset theorem for all fields
and the gap imply that every large planar set with `D(P) ≤ c n / √(log 2n)`,
`c < 0.9 c_□`, is similar to a subset of the triangular lattice. -/
theorem theoremC_of_inputs (hP : PriceHypothesis) (κ : CField → ℝ)
    (hA : DenseSubsetBoundGeneral κ) (hB : Gap κ) : RigidityBelow' (0.9 * cSq) := by
  sorry -- PAPER-DEDUCTION: Section qr:sub:pricemain (Theorems qr:thm:B2, qr:thm:main, qr:thm:headline); not yet formalized

/-- Theorem C (`qr:thm:introC`, `qr:thm:headline`, first sentence). Depends on
`price_P1`, `price_P2_P3` (PRICE), `paper_dense_subsets_general` (PAPER) and
`theoremC_of_inputs` (PAPER-DEDUCTION). -/
theorem theoremC : RigidityBelow' (0.9 * cSq) := by
  obtain ⟨κ, hA, hB⟩ := paper_dense_subsets_general
  exact theoremC_of_inputs price_hypothesis κ hA hB

end ArithmeticRigidity
