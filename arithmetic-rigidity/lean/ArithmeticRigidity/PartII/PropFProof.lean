import ArithmeticRigidity.PartII.FibresProofs
import ArithmeticRigidity.PartII.FibreSumsProofs
import ArithmeticRigidity.PartII.ReductionProofs
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.Zsqrtd.GaussianInt

/-!
# Part II, Section 6: Proposition F (`ds:prop:F`) from Hecke's theorem

`Fibres.lean` states Proposition F (`Fibres.PropositionF`, equidistribution of the fibres of the
norm map at a fixed level). This file follows the paper's proof (Steps 1 to 7 after the statement
of `ds:prop:F` in `hexagon/part2.tex`) and proves

```lean
theorem propositionF_of (hHecke : HeckeEquidistribution) (hPIT : GaussPrimeIdealTheorem)
    (hHR : HalberstamRichertLemma) (hSteps1256 : FibreFourier) : PropositionF
```

No `sorry`, no `axiom`. Nothing is asserted about the hypotheses: each is a `def … : Prop`.

## Hypotheses

Classical theorems (not in Mathlib, not proved here):
* `HeckeEquidistribution`: Hecke's theorem for Grössencharacters of `ℚ(i)` modulo `M`, in the form
  the paper quotes, `∑_{N𝔓 ≤ x} ψ(𝔓) = o(x / log x)` for `ψ` nontrivial (natural density form, not
  Mertens form). Stated for prime elements instead of prime ideals.
* `GaussPrimeIdealTheorem`: the prime ideal theorem for `ℚ(i)` (Landau 1903), the trivial character.
  The paper uses it in Step 3 as "the split primes have density `1/2`".
* `HalberstamRichertLemma` (`Reduction.lean`): Lemma `ds:lem:HR` of the paper; it is proved in
  `ReductionProofs.lean` from the Halberstam–Richert inequality, Mertens and Landau, whence
  `propositionF_of_classical`.

Part of the paper's proof that is **not formalized**:
* `FibreFourier`: Steps 1, 2, 5, 6, the deterministic part. For `M`, `k₀`, `δ` there are finitely
  many nontrivial Grössencharacters `ψ` modulo `M` and `k₁` such that every norm `n` divisible
  exactly once by at least `k₁` primes of each `𝒫_ψ` satisfies: the sums
  `∑_{d ∈ Φ_n} g(d mod M) (d/|d|)^k`, `0 < |k| ≤ k₀`, are at most `δ r(n)`, and the average of
  `g(d mod M)` over `Φ_n` is within `δ` of `∫ g d(∏_p σ_{p,n})`. It contains the parametrisation of
  `Φ_n` (unique factorisation in `ℤ[i]`), the Fourier expansion on `S¹ × U_M⁺`, Lemma
  `ds:lem:units`, and the identification of the Haar measures of the cosets `ζ z₀' U_M⁺` with the
  images of the `p`-adic measures `σ_{p,n}`.
  It is split further (`fibreFourier_of`, `propositionF_of_halves`) into `FibreFiniteLevel` (Steps
  1, 2, 5: a statement about Gaussian integers modulo `M`, where the frequency zero is expressed as
  almost-invariance of the distribution of `d mod M` under `U_M⁺`) and `FibreHaarIdentity` (Step 6:
  for every `n ∈ 𝒩` the image of `∏_{p ∣ M} σ_{p,n}` in `𝒪/M` is the average over `d ∈ Φ_n` of the
  Haar measures of the cosets `d U_M⁺`). Neither is proved. `FibreFiniteLevel` was checked
  numerically for `M = 7, 8, 13, 15` and products of 3, 5, 7 split primes (not part of this file).

## What is proved here

| step of the paper | theorem |
|---|---|
| Step 3, first half: Hecke and the prime ideal theorem give `#(𝒫_ψ ∩ (x, 2x]) ≥ x / (16 log x)` | `pxiCounting_of_hecke` |
| Step 3, second half: partial summation, `∑_{p ∈ 𝒫_ψ} 1/p = ∞` (`ds:eq:Pxi`, qualitative) | `pxiDivergence_of_counting` |
| Step 4: the exceptional set is negligible, from Lemma `ds:lem:HR` | `negligible_of_divergence`, `trig_of_fourier` |
| Step 7: from trigonometric monomials to `H` | `propositionF_of_trig` |

## ISSUES

1. **The exceptional set in Step 4 of the paper.** The paper defines `ℰ` as the set of all `n` for
   which some `ξ ∈ Ξ` has fewer than `k₁` primes of `𝒫_ξ` dividing `n` exactly once, and the
   proposition claims `#{n ≤ X : n ∈ ℰ} = o(𝒩(X))`. As defined, `ℰ` also contains the integers
   with this property that are not norms, and their number up to `X` is in general not `o(𝒩(X))`
   (it has order `X (log X)^{-θ}` up to powers of `log log X`, where `θ ≤ 1/2` is the density of
   `𝒫_ξ` among the primes, against `𝒩(X) ≍ X (log X)^{-1/2}`). The paper's estimate in Step 4 is
   for `𝒩 ∩ ℰ`. So the exceptional set must be defined as `ℰ ∩ 𝒩` (as here). The statement of the
   proposition and its use in Section 7 are not affected.
2. **Step 3 uses a second classical theorem.** "The split primes have density `1/2`" is the prime
   number theorem for the primes `≡ 1 (mod 4)` (equivalently the prime ideal theorem for `ℚ(i)`).
   It is not a case of Hecke's theorem as the paper quotes it (nontrivial `ψ` only), so it is a
   separate hypothesis here (`GaussPrimeIdealTheorem`).
3. **Step 3 is done in dyadic intervals.** The paper counts `𝒫_ξ` up to `x` and sums by parts to
   get `≥ (1/7) log log x - C`. Here the count is on `(x, 2x]` (with the constant `1/16` instead of
   `1/6`), which gives the divergence of `∑ 1/p` by the harmonic series; only the divergence is
   needed in Step 4, so the exponent `1/14` of the paper's bound for `ℰ` is not reproduced.
4. **`𝒫_ψ` for a general Grössencharacter.** The paper's `𝒫_ξ` is `{p : Re ψ_ξ(ϖ_p) ≤ 1/2}` for the
   characters `ψ_ξ`, which satisfy `ψ_ξ(ϖ̄) = conj ψ_ξ(ϖ)`. Here `Ppsi` is defined for every
   Grössencharacter by `Re ψ(ϖ) + Re ψ(ϖ̄) ≤ 1` for some (equivalently every) `ϖ` of norm `p`; for
   `ψ_ξ` it is the paper's set. Steps 3 and 4 are proved for every nontrivial Grössencharacter.
5. **Step 7 without Fejér means.** The uniform approximation of `φ ↦ H(√t e^{iφ}, c)`, `0 ≤ t ≤ 4`,
   by trigonometric polynomials of bounded degree with bounded coefficients is obtained from the
   compactness of this family in `C(S¹)` and the density of trigonometric polynomials
   (`exists_trig_approx`), not from Fejér's theorem. The coefficients are then bounded by a
   constant `A` instead of `‖H‖_∞`, which changes nothing.
6. **The interface between Steps 1 to 6 and Step 7** is the pair `FibreAngleCancellation`,
   `FibreResidueEquidist` (statements about `∑_{d ∈ Φ_n} g(d mod M)(d/|d|)^k`, with the frequency
   zero compared with `∫ g d(∏_p σ_{p,n})` as defined in `Fibres.lean`).
7. `Fibres.PropositionF` is a faithful statement of `ds:prop:F`. (`normSet` does not contain `0`,
   so the case `n = 0` does not arise.)
8. The references in the docstrings of the classical hypotheses were written from memory and were
   not compared with the books.
-/

open MeasureTheory Filter Topology
open scoped ENNReal

namespace ArithmeticRigidity.PartII.PropFProof

open Fibres FibreSums

noncomputable section

open _root_.Classical

/-! ## The classical hypothesis -/

/-- The data `(χ, ℓ)` of a Grössencharacter modulo `M` of `ℚ(i)`: `χ : ℤ[i] → ℂ` is a character
of `(ℤ[i]/M)^×` extended by zero (completely multiplicative, periodic modulo `M`, of absolute
value one on the elements prime to `M`, zero elsewhere), `ℓ ∈ ℤ`, and `χ(u) u^ℓ = 1` for the units
`u` of `ℤ[i]`. -/
structure IsGrossen (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ) : Prop where
  mul : ∀ a b, χ (a * b) = χ a * χ b
  periodic : ∀ a b, χ (a + (M : GaussianInt) * b) = χ a
  norm_one : ∀ a, IsCoprime a (M : GaussianInt) → ‖χ a‖ = 1
  zero : ∀ a, ¬ IsCoprime a (M : GaussianInt) → χ a = 0
  units : ∀ u : GaussianInt, IsUnit u → χ u * (GaussianInt.toComplex u) ^ ℓ = 1

/-- `ψ((α)) = χ(α mod M) (α/|α|)^ℓ`, as a function of the generator `α`. -/
def psi (χ : GaussianInt → ℂ) (ℓ : ℤ) (a : GaussianInt) : ℂ :=
  χ a * (GaussianInt.toComplex a / (‖GaussianInt.toComplex a‖ : ℂ)) ^ ℓ

/-- `ψ` is not the trivial character. -/
def GrossenNontrivial (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ) : Prop :=
  ∃ a : GaussianInt, IsCoprime a (M : GaussianInt) ∧ psi χ ℓ a ≠ 1

/-- The prime elements of `ℤ[i]` of norm at most `x` (four generators for each prime ideal). -/
def PiSet (x : ℝ) : Set GaussianInt := {π | Prime π ∧ ((Zsqrtd.norm π : ℤ) : ℝ) ≤ x}

/-- **Hecke's equidistribution theorem for Grössencharacters of `ℚ(i)`** (E. Hecke, *Eine neue
Art von Zetafunktionen und ihre Beziehungen zur Verteilung der Primzahlen I, II*, Math. Z. 1
(1918) 357–376 and 6 (1920) 11–51; S. Lang, *Algebraic Number Theory*, Ch. XV (equidistribution of
prime ideals, from the non-vanishing of `L(s, ψ)` on `Re s = 1`); see also Iwaniec–Kowalski,
*Analytic Number Theory*, §3.8 (Hecke characters) and Ch. 5 (the prime number theorem for
`L`-functions)). In the form quoted in the paper before the proof of `ds:prop:F`:

a *Grössencharacter modulo `M`* of `ℚ(i)` is a homomorphism `ψ` from the fractional ideals prime to
`M` to the unit circle with `ψ((α)) = χ(α mod M) (α/|α|)^ℓ` for `α ∈ ℤ[i]` prime to `M`, where `χ`
is a character of `(ℤ[i]/M)^×` and `ℓ ∈ ℤ` are such that the right side is trivial on `ℤ[i]^×`.
If `ψ` is not the trivial character, then `∑_{N𝔓 ≤ x} ψ(𝔓) = o(x / log x)`, the sum over the prime
ideals prime to `M`.

Stated for elements instead of ideals (the class number is one):
* `χ : ℤ[i] → ℂ` is a character of `(ℤ[i]/M)^×` extended by zero: completely multiplicative,
  periodic modulo `M`, of absolute value one on the elements prime to `M` and zero elsewhere;
  and `χ(u) u^ℓ = 1` for the four units `u` (`IsGrossen`);
* `ψ` nontrivial: `χ(α)(α/|α|)^ℓ ≠ 1` for some `α` prime to `M` (`GrossenNontrivial`);
* the sum runs over the prime *elements* `π` of `ℤ[i]` with `N π ≤ x`; each prime ideal has four
  generators and `χ(π)(π/|π|)^ℓ` is the same for all of them, so the sum is `4 ∑_{N𝔓 ≤ x} ψ(𝔓)`
  (the primes not prime to `M` contribute `0` because `χ` vanishes there).

The character need not be primitive: the sum for `ψ` and for the primitive character inducing it
differ in finitely many terms. Hypothesis, not proved here. -/
def HeckeEquidistribution : Prop :=
  ∀ (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ), 1 ≤ M → IsGrossen M χ ℓ → GrossenNontrivial M χ ℓ →
    Tendsto (fun x : ℝ => (∑ᶠ π ∈ PiSet x, psi χ ℓ π) * (Real.log x / x)) atTop (𝓝 0)

/-- **The prime ideal theorem for `ℚ(i)`** (E. Landau, *Neuer Beweis des Primzahlsatzes und Beweis
des Primidealsatzes*, Math. Ann. 56 (1903) 645–670; Lang, *Algebraic Number Theory*, Ch. XV §5):
the number of prime ideals of norm at most `x` is `∼ x / log x`. Stated for elements: the number
of prime elements of `ℤ[i]` of norm at most `x` is `∼ 4 x / log x`. This is the case of the trivial
character, which `HeckeEquidistribution` excludes; it is equivalent to the prime number theorem
for the primes `≡ 1 (mod 4)` (de la Vallée Poussin), "the split primes have density `1/2`" in
Step 3 of the paper's proof. Hypothesis, not proved here. -/
def GaussPrimeIdealTheorem : Prop :=
  Tendsto (fun x : ℝ => ((PiSet x).ncard : ℝ) * (Real.log x / x)) atTop (𝓝 4)

/-! ## The intermediate statements (Steps 1 to 6 of the paper's proof) -/

/-- `#{n ≤ X : n ∈ E} = o(𝒩(X))`, in the form of `PropositionF`. -/
def Negligible (E : Set ℕ) : Prop :=
  Tendsto (fun X : ℝ => (({n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}.ncard : ℝ)) / normCount gaussLattice X)
    atTop (𝓝 0)

/-- A complex function on `Ô` of level `M` (a function on `𝒪/M`). -/
def LevelC (M : ℕ) (g : Ohat → ℂ) : Prop := ∀ y z : Ohat, g (y + M • z) = g y

/-- **Steps 1 to 6 of the proof of `ds:prop:F`, nonzero frequencies.** For `M ≥ 1`, `k₀` and
`δ > 0` there is a negligible set `E` such that for `n ∈ 𝒩 ∖ E`, every `0 < |k| ≤ k₀` and every
`g : 𝒪/M → ℂ` with `|g| ≤ 1`,
`|∑_{d ∈ Φ_n} g(d mod M) (d/|d|)^k| ≤ δ r(n)`.
(Step 5 for `h(e^{iφ}, c) = e^{ikφ} g(c)`, averaged over `ζ ∈ 𝒵`; by Step 6 the Haar integral is
`∫ h d(unif_{S¹} × ∏ σ_{p,n}) = 0`.) -/
def FibreAngleCancellation : Prop :=
  ∀ (M k₀ : ℕ) (δ : ℝ), 1 ≤ M → 0 < δ →
    ∃ E : Set ℕ, (∀ n ∈ E, 0 < n) ∧ Negligible E ∧
      ∀ n ∈ normSet gaussLattice, n ∉ E → ∀ k : ℤ, k ≠ 0 → |k| ≤ k₀ →
        ∀ g : Ohat → ℂ, LevelC M g → (∀ y, ‖g y‖ ≤ 1) →
          ‖∑ᶠ d ∈ Phi gaussLattice n, g (diag d) * (d / (‖d‖ : ℂ)) ^ k‖ ≤ δ * r gaussLattice n

/-- **Steps 1 to 6 of the proof of `ds:prop:F`, frequency zero.** For `M ≥ 1` and `δ > 0` there is
a negligible set `E` such that for `n ∈ 𝒩 ∖ E` and every `g : 𝒪/M → ℝ` with `|g| ≤ 1`,
`|r(n)⁻¹ ∑_{d ∈ Φ_n} g(d mod M) - ∫ g d(∏_p σ_{p,n})| ≤ δ`.
(Step 5 for `h(e^{iφ}, c) = g(c)`, averaged over `ζ ∈ 𝒵`, and Step 6.) -/
def FibreResidueEquidist : Prop :=
  ∀ (M : ℕ) (δ : ℝ), 1 ≤ M → 0 < δ →
    ∃ E : Set ℕ, (∀ n ∈ E, 0 < n) ∧ Negligible E ∧
      ∀ n ∈ normSet gaussLattice, n ∉ E →
        ∀ g : Ohat → ℝ, Continuous g → (∀ y z : Ohat, g (y + M • z) = g y) → (∀ y, |g y| ≤ 1) →
          |(∑ᶠ d ∈ Phi gaussLattice n, g (diag d)) / r gaussLattice n
            - ∫ y, g y ∂(sigmaFin (diagZ n))| ≤ δ

/-- `𝒫_ψ`: the split primes `p ∤ M` with `Re ψ(ϖ) + Re ψ(ϖ̄) ≤ 1`, where `p = ϖ ϖ̄`. (For the
characters `ψ_ξ` of Step 3, `ψ_ξ(ϖ̄)` is the conjugate of `ψ_ξ(ϖ)` and this is the paper's condition
`Re ψ_ξ(ϖ_p) ≤ 1/2`. The condition does not depend on the choice of `ϖ`.) -/
def Ppsi (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ) : Set ℕ :=
  {p | p.Prime ∧ p % 4 = 1 ∧ ¬ p ∣ M ∧ ∃ π : GaussianInt, Zsqrtd.norm π = (p : ℤ) ∧
    (psi χ ℓ π).re + (psi χ ℓ (star π)).re ≤ 1}

/-- **Step 3 of the proof of `ds:prop:F`** (`ds:eq:Pxi`, in the qualitative form that Step 4
needs): for a nontrivial Grössencharacter `ψ` modulo `M`, `∑_{p ∈ 𝒫_ψ, p ≤ x} 1/p → ∞`.
(From `HeckeEquidistribution`, grouping the prime elements above a split prime `p` into the
associates of `ϖ` and of `ϖ̄`, the prime number theorem for the primes `≡ 1 (mod 4)` and partial
summation; the paper has `≥ (1/7) log log x - C`.) -/
def PxiDivergence : Prop :=
  ∀ (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ), 1 ≤ M → IsGrossen M χ ℓ → GrossenNontrivial M χ ℓ →
    Tendsto (fun x : ℝ => ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p ∈ Ppsi M χ ℓ),
      (1 : ℝ) / p) atTop atTop

/-- **Step 3 of the proof of `ds:prop:F`, counting form**: for a nontrivial Grössencharacter `ψ`
modulo `M` there is `c > 0` with `#(𝒫_ψ ∩ (x, 2x]) ≥ c x / log x` for all large `x`.
(The paper: by `HeckeEquidistribution`, grouping the prime ideals of degree one in conjugate pairs,
`∑_{p ≤ x split, p ∤ M} (Re ψ(ϖ_p) + Re ψ(ϖ̄_p)) = o(x / log x)`; since the summand is `> 1` off
`𝒫_ψ` and `≥ -2` on it, and the split primes have density `1/2` (`GaussPrimeIdealTheorem`), `𝒫_ψ` contains
at least `(1/6 - o(1)) x / log x` primes up to `x`. The same argument on `(x, 2x]`, where there are
`(1/2 + o(1)) x / log x` split primes, gives the dyadic form with any `c < 1/6`.) -/
def PxiCounting : Prop :=
  ∀ (M : ℕ) (χ : GaussianInt → ℂ) (ℓ : ℤ), 1 ≤ M → IsGrossen M χ ℓ → GrossenNontrivial M χ ℓ →
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * x / Real.log x
      ≤ (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p => p ∈ Ppsi M χ ℓ)).card : ℝ)

/-- **Steps 1, 2, 5, 6 of the proof of `ds:prop:F`** (the deterministic part): for `M ≥ 1`, `k₀`
and `δ > 0` there are finitely many nontrivial Grössencharacters modulo `M` (the `ψ_ξ`, `ξ ∈ Ξ`)
and `k₁` such that every `n ∈ 𝒩` which, for each of them, is divisible exactly once by at least
`k₁` primes of `𝒫_ψ`, satisfies the conclusions of `FibreAngleCancellation` and
`FibreResidueEquidist`. -/
def FibreFourier : Prop :=
  ∀ (M k₀ : ℕ) (δ : ℝ), 1 ≤ M → 0 < δ →
    ∃ (Ξ : List ((GaussianInt → ℂ) × ℤ)) (k₁ : ℕ),
      (∀ ξ ∈ Ξ, IsGrossen M ξ.1 ξ.2 ∧ GrossenNontrivial M ξ.1 ξ.2) ∧
      ∀ n ∈ normSet gaussLattice, (∀ ξ ∈ Ξ, k₁ ≤ omegaStarP (Ppsi M ξ.1 ξ.2) n) →
        (∀ k : ℤ, k ≠ 0 → |k| ≤ k₀ → ∀ g : Ohat → ℂ, LevelC M g → (∀ y, ‖g y‖ ≤ 1) →
          ‖∑ᶠ d ∈ Phi gaussLattice n, g (diag d) * (d / (‖d‖ : ℂ)) ^ k‖ ≤ δ * r gaussLattice n) ∧
        (∀ g : Ohat → ℝ, Continuous g → (∀ y z : Ohat, g (y + M • z) = g y) → (∀ y, |g y| ≤ 1) →
          |(∑ᶠ d ∈ Phi gaussLattice n, g (diag d)) / r gaussLattice n
            - ∫ y, g y ∂(sigmaFin (diagZ n))| ≤ δ)

theorem negligible_union {E₁ E₂ : Set ℕ} (h₁ : Negligible E₁) (h₂ : Negligible E₂) :
    Negligible (E₁ ∪ E₂) := by
  unfold Negligible at *
  have hsum := h₁.add h₂
  simp only [add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun X => ?_)
    (fun X => ?_)
  · positivity
  · show _ ≤ _ + _
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    have hfin : ∀ E : Set ℕ, {n : ℕ | n ∈ E ∧ (n : ℝ) ≤ X}.Finite := fun E =>
      (Set.finite_Iic ⌊X⌋₊).subset (fun n hn => Nat.le_floor hn.2)
    have hsub : {n : ℕ | n ∈ E₁ ∪ E₂ ∧ (n : ℝ) ≤ X} ⊆
        {n : ℕ | n ∈ E₁ ∧ (n : ℝ) ≤ X} ∪ {n : ℕ | n ∈ E₂ ∧ (n : ℝ) ≤ X} := by
      rintro n ⟨h | h, hX⟩
      · exact Or.inl ⟨h, hX⟩
      · exact Or.inr ⟨h, hX⟩
    have := (Set.ncard_le_ncard hsub ((hfin _).union (hfin _))).trans (Set.ncard_union_le _ _)
    exact_mod_cast this

/-! ## Step 3, first half: from Hecke's theorem to the count of `𝒫_ψ` -/

/-- The four units of `ℤ[i]`. -/
def U4 : Finset GaussianInt := {⟨1, 0⟩, ⟨-1, 0⟩, ⟨0, 1⟩, ⟨0, -1⟩}

theorem U4_card_le : U4.card ≤ 4 := Finset.card_le_four

theorem mem_U4_of_norm_one {c : GaussianInt} (h : Zsqrtd.norm c = 1) : c ∈ U4 := by
  obtain ⟨a, b⟩ := c
  rw [Zsqrtd.norm_def] at h
  simp only at h
  have ha1 : -1 ≤ a := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have ha2 : a ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have hb1 : -1 ≤ b := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  have hb2 : b ≤ 1 := by nlinarith [mul_self_nonneg a, mul_self_nonneg b]
  interval_cases a <;> interval_cases b <;> first | (exfalso; norm_num at h; done) | simp [U4]

theorem fibre_ncard_le (p : ℤ) : {π : GaussianInt | Prime π ∧ Zsqrtd.norm π = p}.ncard ≤ 8 := by
  by_cases hne : ∃ π0 : GaussianInt, Prime π0 ∧ Zsqrtd.norm π0 = p
  · obtain ⟨π0, hπ0, hN0⟩ := hne
    have hp0 : p ≠ 0 := by
      rw [← hN0]; exact fun h => hπ0.ne_zero (GaussianInt.norm_eq_zero.mp h)
    have hsub : {π : GaussianInt | Prime π ∧ Zsqrtd.norm π = p} ⊆
        ↑(U4.image (fun u => π0 * u) ∪ U4.image (fun u => star π0 * u)) := by
      rintro π ⟨hπ, hN⟩
      have h1 : π ∣ π0 * star π0 := by
        rw [← Zsqrtd.norm_eq_mul_conj, hN0, ← hN, Zsqrtd.norm_eq_mul_conj]; exact dvd_mul_right _ _
      have key : ∀ ρ : GaussianInt, Zsqrtd.norm ρ = p → π ∣ ρ → ∃ u ∈ U4, π = ρ * u := by
        rintro ρ hρ ⟨c, rfl⟩
        rw [Zsqrtd.norm_mul, hN] at hρ
        have hc : Zsqrtd.norm c = 1 := mul_left_cancel₀ hp0 (hρ.trans (mul_one p).symm)
        refine ⟨star c, mem_U4_of_norm_one (by rw [Zsqrtd.norm_conj, hc]), ?_⟩
        have : c * star c = 1 := by rw [← Zsqrtd.norm_eq_mul_conj, hc]; simp
        rw [mul_assoc, this, mul_one]
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
      rcases hπ.dvd_or_dvd h1 with h | h
      · obtain ⟨u, hu, hπu⟩ := key π0 hN0 h
        exact Or.inl ⟨u, hu, hπu.symm⟩
      · obtain ⟨u, hu, hπu⟩ := key (star π0) (by rw [Zsqrtd.norm_conj, hN0]) h
        exact Or.inr ⟨u, hu, hπu.symm⟩
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 := Finset.card_union_le (U4.image (fun u => π0 * u)) (U4.image (fun u => star π0 * u))
    have h3 := (Finset.card_image_le (s := U4) (f := fun u => π0 * u)).trans U4_card_le
    have h4 := (Finset.card_image_le (s := U4) (f := fun u => star π0 * u)).trans U4_card_le
    omega
  · have : {π : GaussianInt | Prime π ∧ Zsqrtd.norm π = p} = ∅ := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun h => hne ⟨π, h⟩
    rw [this]; simp

theorem prime_dvd_natPrime {π : GaussianInt} (hπ : Prime π) :
    ∀ n : ℕ, π ∣ (n : GaussianInt) → n = 0 ∨ ∃ p : ℕ, p.Prime ∧ π ∣ (p : GaussianInt) := by
  intro n
  induction n using Nat.recOnMul with
  | zero => intro _; exact Or.inl rfl
  | one => intro h; exact absurd (isUnit_of_dvd_one (by simpa using h)) hπ.not_isUnit
  | prime p hp => intro h; exact Or.inr ⟨p, hp, h⟩
  | mul a b iha ihb =>
    intro h
    rw [Nat.cast_mul] at h
    rcases hπ.dvd_or_dvd h with h | h
    · rcases iha h with rfl | h'
      · left; simp
      · exact Or.inr h'
    · rcases ihb h with rfl | h'
      · left; simp
      · exact Or.inr h'

theorem composite_norm {π : GaussianInt} (hπ : Prime π) (hnp : ¬ (Zsqrtd.norm π).natAbs.Prime) :
    ∃ p : ℕ, p.Prime ∧ Zsqrtd.norm π = (p : ℤ) ^ 2 ∧ ∃ u ∈ U4, π = (p : GaussianInt) * u := by
  have hn : π ∣ ((Zsqrtd.norm π).natAbs : GaussianInt) := by
    have : (((Zsqrtd.norm π).natAbs : ℤ) : GaussianInt) = π * star π := by
      rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg π), Zsqrtd.norm_eq_mul_conj]
    rw [← Int.cast_natCast, this]
    exact dvd_mul_right _ _
  rcases prime_dvd_natPrime hπ _ hn with h0 | ⟨p, hp, ⟨β, hβ⟩⟩
  · exfalso
    exact hπ.ne_zero (GaussianInt.norm_eq_zero.mp (Int.natAbs_eq_zero.mp h0))
  · have hN : (p : ℤ) * p = Zsqrtd.norm π * Zsqrtd.norm β := by
      rw [← Zsqrtd.norm_mul, ← hβ, Zsqrtd.norm_natCast]
    have hdvd : (Zsqrtd.norm π).natAbs ∣ p ^ 2 := by
      have h1 : (Zsqrtd.norm π) ∣ ((p : ℤ) ^ 2) := ⟨_, by rw [sq]; exact hN⟩
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      simpa [Int.natAbs_pow] using h2
    obtain ⟨j, hj, hjeq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
    interval_cases j
    · exact absurd (Zsqrtd.norm_eq_one_iff.mp (by simpa using hjeq)) hπ.not_isUnit
    · exact absurd (by rw [hjeq, pow_one]; exact hp) hnp
    · have hNπ : Zsqrtd.norm π = (p : ℤ) ^ 2 := by
        rw [← Int.natAbs_of_nonneg (GaussianInt.norm_nonneg π), hjeq]; push_cast; rfl
      have hNβ : Zsqrtd.norm β = 1 := by
        have hp0 : ((p : ℤ) ^ 2) ≠ 0 := by
          have := hp.pos
          positivity
        rw [hNπ] at hN
        apply mul_left_cancel₀ hp0
        rw [← hN]; ring
      refine ⟨p, hp, hNπ, star β, mem_U4_of_norm_one (by rw [Zsqrtd.norm_conj, hNβ]), ?_⟩
      have : β * star β = 1 := by rw [← Zsqrtd.norm_eq_mul_conj, hNβ]; simp
      rw [hβ, mul_assoc, this, mul_one]

theorem PiSet_finite (x : ℝ) : (PiSet x).Finite := by
  have hsub : PiSet x ⊆ (fun ab : ℤ × ℤ => (⟨ab.1, ab.2⟩ : GaussianInt)) ''
      (Set.Icc (-(⌊x⌋₊ : ℤ)) ⌊x⌋₊ ×ˢ Set.Icc (-(⌊x⌋₊ : ℤ)) ⌊x⌋₊) := by
    rintro ⟨a, b⟩ ⟨-, h⟩
    have hn : Zsqrtd.norm (⟨a, b⟩ : GaussianInt) = a ^ 2 + b ^ 2 := by
      rw [Zsqrtd.norm_def]; ring
    rw [hn] at h
    have h0 : (0 : ℤ) ≤ a ^ 2 + b ^ 2 := by positivity
    have hx0 : 0 ≤ x := le_trans (by exact_mod_cast h0) h
    have h' : a ^ 2 + b ^ 2 ≤ (⌊x⌋₊ : ℤ) := by
      rw [Int.natCast_floor_eq_floor hx0]; exact Int.le_floor.mpr h
    have ha1 := Int.le_self_sq a
    have ha2 := Int.le_self_sq (-a)
    have hb1 := Int.le_self_sq b
    have hb2 := Int.le_self_sq (-b)
    rw [neg_sq] at ha2 hb2
    have ha0 : 0 ≤ a ^ 2 := sq_nonneg a
    have hb0 : 0 ≤ b ^ 2 := sq_nonneg b
    exact ⟨(a, b), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, rfl⟩
  exact (((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _).subset hsub

theorem prime_star {π : GaussianInt} (h : Prime π) : Prime (star π) :=
  (MulEquiv.prime_iff (starRingAut (R := GaussianInt))).mpr h

theorem norm_psi_le {M : ℕ} {χ : GaussianInt → ℂ} {ℓ : ℤ} (hG : IsGrossen M χ ℓ)
    {π : GaussianInt} (hπ : π ≠ 0) : ‖psi χ ℓ π‖ ≤ 1 := by
  unfold psi
  rw [norm_mul, norm_zpow]
  have h1 : ‖χ π‖ ≤ 1 := by
    by_cases h : IsCoprime π (M : GaussianInt)
    · rw [hG.norm_one π h]
    · rw [hG.zero π h, norm_zero]; exact zero_le_one
  have hz : (GaussianInt.toComplex π) ≠ 0 := by rwa [Ne, GaussianInt.toComplex_eq_zero]
  have h2 : ‖GaussianInt.toComplex π / (‖GaussianInt.toComplex π‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.mpr hz)]
  rw [h2, one_zpow, mul_one]; exact h1

theorem sq_mod_four (a : ℤ) : a ^ 2 % 4 = 0 ∨ a ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' a
  · left; ring_nf; omega
  · right; ring_nf; omega

/-- **Step 3 of the proof of `ds:prop:F`, first half**: the count of `𝒫_ψ` in dyadic intervals,
from Hecke's theorem and the prime ideal theorem. -/
theorem pxiCounting_of_hecke (hH : HeckeEquidistribution) (hPIT : GaussPrimeIdealTheorem) :
    PxiCounting := by
  intro M χ ℓ hM hG hN
  refine ⟨1 / 16, by norm_num, ?_⟩
  have hS := hH M χ ℓ hM hG hN
  have hT := hPIT
  unfold GaussPrimeIdealTheorem at hT
  have h2x : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have e2a := (Metric.tendsto_nhds.mp hS) (1 / 20) (by norm_num)
  have e2b := (Metric.tendsto_nhds.mp (hS.comp h2x)) (1 / 20) (by norm_num)
  have e3a := (Metric.tendsto_nhds.mp hT) (1 / 10) (by norm_num)
  have e3b := (Metric.tendsto_nhds.mp (hT.comp h2x)) (1 / 10) (by norm_num)
  have e4 : ∀ᶠ x : ℝ in atTop, 20 * Real.log 2 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  have e5 : ∀ᶠ x : ℝ in atTop, 24 * Real.log x ≤ Real.sqrt x := by
    have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h' := (Metric.tendsto_nhds.mp (h.comp Real.tendsto_sqrt_atTop)) (1 / 48) (by norm_num)
    filter_upwards [h', eventually_ge_atTop (1 : ℝ)] with x hx hx1
    simp only [Function.comp_apply, pow_one, one_mul, add_zero, Real.dist_eq, sub_zero] at hx
    have hsqpos : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
    rw [Real.log_sqrt (by linarith), abs_lt] at hx
    have := hx.2
    rw [div_lt_iff₀ hsqpos] at this
    linarith
  filter_upwards [e2a, e2b, e3a, e3b, e4, e5, eventually_ge_atTop ((M : ℝ) + 3)] with
    x h2a h2b h3a h3b h4 h5 hxM
  simp only [Function.comp_apply] at h2b h3b
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hx3 : 3 ≤ x := by linarith
  have hxpos : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L := Real.log x with hLdef
  have hL : 0 < L := by linarith
  have hL2 : Real.log (2 * x) = Real.log 2 + L := Real.log_mul (by norm_num) hxpos.ne'
  rw [hL2] at h2b h3b
  set F1 := (PiSet_finite x).toFinset with hF1
  set F2 := (PiSet_finite (2 * x)).toFinset with hF2
  have hF12 : F1 ⊆ F2 := by
    intro π hπ
    rw [hF1, Set.Finite.mem_toFinset] at hπ
    rw [hF2, Set.Finite.mem_toFinset]
    exact ⟨hπ.1, hπ.2.trans (by linarith)⟩
  rw [Set.ncard_eq_toFinset_card _ (PiSet_finite x), Real.dist_eq] at h3a
  rw [Set.ncard_eq_toFinset_card _ (PiSet_finite (2 * x)), Real.dist_eq] at h3b
  rw [finsum_mem_eq_finite_toFinset_sum _ (PiSet_finite x), dist_zero_right, norm_mul] at h2a
  rw [finsum_mem_eq_finite_toFinset_sum _ (PiSet_finite (2 * x)), dist_zero_right, norm_mul]
    at h2b
  change |(F1.card : ℝ) * (L / x) - 4| < 1 / 10 at h3a
  change |(F2.card : ℝ) * ((Real.log 2 + L) / (2 * x)) - 4| < 1 / 10 at h3b
  change ‖∑ π ∈ F1, psi χ ℓ π‖ * ‖((L : ℝ) : ℂ) / ((x : ℝ) : ℂ)‖ < 1 / 20 at h2a
  change ‖∑ π ∈ F2, psi χ ℓ π‖ * ‖((Real.log 2 + L : ℝ) : ℂ) / ((2 * x : ℝ) : ℂ)‖ < 1 / 20 at h2b
  rw [← Complex.ofReal_div, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at h2a h2b
  -- the counts
  have hn1 : (F1.card : ℝ) * L < 4.1 * x := by
    have := (abs_lt.mp h3a).2
    have h' : (F1.card : ℝ) * (L / x) < 4.1 := by linarith
    rw [← mul_div_assoc, div_lt_iff₀ hxpos] at h'
    exact h'
  have hn2 : 7.4 * x < (F2.card : ℝ) * L := by
    have := (abs_lt.mp h3b).1
    have h' : 3.9 < (F2.card : ℝ) * ((Real.log 2 + L) / (2 * x)) := by linarith
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at h'
    have h'' : (F2.card : ℝ) * (Real.log 2 + L) ≤ (F2.card : ℝ) * (1.05 * L) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    nlinarith
  have hs1 : ‖∑ π ∈ F1, psi χ ℓ π‖ * L < x / 20 := by
    rw [← mul_div_assoc, div_lt_iff₀ hxpos] at h2a
    linarith
  have hs2 : ‖∑ π ∈ F2, psi χ ℓ π‖ * L < x / 10 := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)] at h2b
    have h'' : ‖∑ π ∈ F2, psi χ ℓ π‖ * L ≤ ‖∑ π ∈ F2, psi χ ℓ π‖ * (Real.log 2 + L) :=
      mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    linarith
  -- the dyadic block
  set D := F2 \ F1 with hD
  have hDmem : ∀ π, π ∈ D ↔ Prime π ∧ x < ((Zsqrtd.norm π : ℤ) : ℝ)
      ∧ ((Zsqrtd.norm π : ℤ) : ℝ) ≤ 2 * x := by
    intro π
    rw [hD, Finset.mem_sdiff, hF1, hF2, Set.Finite.mem_toFinset, Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, not_le.mp fun h => h3 ⟨h1, h⟩, h2⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h3⟩, fun h => absurd h.2 (not_le.mpr h2)⟩
  have hDcard : (D.card : ℝ) = (F2.card : ℝ) - F1.card := by
    rw [hD, Finset.card_sdiff_of_subset hF12, Nat.cast_sub (Finset.card_le_card hF12)]
  have hDsum : ∑ π ∈ D, psi χ ℓ π = ∑ π ∈ F2, psi χ ℓ π - ∑ π ∈ F1, psi χ ℓ π := by
    rw [hD, ← Finset.sum_sdiff hF12]; ring
  have hDnorm : ‖∑ π ∈ D, psi χ ℓ π‖ * L < 0.15 * x := by
    have := norm_sub_le (∑ π ∈ F2, psi χ ℓ π) (∑ π ∈ F1, psi χ ℓ π)
    rw [hDsum]
    nlinarith
  have hDstar : ∀ π ∈ D, star π ∈ D := by
    intro π hπ
    rw [hDmem] at hπ ⊢
    rw [Zsqrtd.norm_conj]
    exact ⟨prime_star hπ.1, hπ.2⟩
  let sfun : GaussianInt → ℝ := fun π => (psi χ ℓ π).re + (psi χ ℓ (star π)).re
  have hstarsum : ∑ π ∈ D, (psi χ ℓ (star π)).re = ∑ π ∈ D, (psi χ ℓ π).re := by
    refine Finset.sum_nbij' (fun π => star π) (fun π => star π) hDstar hDstar ?_ ?_ ?_
    · intro π _; exact star_star π
    · intro π _; exact star_star π
    · intro π _; rfl
  have hssum : ∑ π ∈ D, sfun π ≤ 2 * ‖∑ π ∈ D, psi χ ℓ π‖ := by
    simp only [sfun]
    rw [Finset.sum_add_distrib, hstarsum, ← Complex.re_sum]
    have := Complex.re_le_norm (∑ π ∈ D, psi χ ℓ π)
    linarith
  have hslow : ∀ π ∈ D, -2 ≤ sfun π := by
    intro π hπ
    have hp := ((hDmem π).mp hπ).1
    have h1 := norm_psi_le hG (ℓ := ℓ) hp.ne_zero
    have h2 := norm_psi_le hG (ℓ := ℓ) (prime_star hp).ne_zero
    have h3 := Complex.abs_re_le_norm (psi χ ℓ π)
    have h4 := Complex.abs_re_le_norm (psi χ ℓ (star π))
    have h5 := (abs_le.mp (h3.trans h1)).1
    have h6 := (abs_le.mp (h4.trans h2)).1
    simp only [sfun]
    linarith
  set B := D.filter (fun π => sfun π ≤ 1) with hB
  have hBlow : (D.card : ℝ) - 3 * B.card ≤ ∑ π ∈ D, sfun π := by
    rw [← Finset.sum_filter_add_sum_filter_not D (fun π => sfun π ≤ 1) sfun]
    have h1 : (B.card : ℝ) * (-2) ≤ ∑ π ∈ B, sfun π := by
      have := Finset.card_nsmul_le_sum B sfun (-2) (fun π hπ => hslow π (Finset.mem_filter.mp hπ).1)
      rwa [nsmul_eq_mul] at this
    have h2 : ((D.filter (fun π => ¬ sfun π ≤ 1)).card : ℝ) * 1
        ≤ ∑ π ∈ D.filter (fun π => ¬ sfun π ≤ 1), sfun π := by
      have := Finset.card_nsmul_le_sum (D.filter (fun π => ¬ sfun π ≤ 1)) sfun 1
        (fun π hπ => (not_le.mp (Finset.mem_filter.mp hπ).2).le)
      rwa [nsmul_eq_mul] at this
    have h3 : (B.card : ℝ) + ((D.filter (fun π => ¬ sfun π ≤ 1)).card : ℝ) = D.card := by
      exact_mod_cast Finset.card_filter_add_card_filter_not (s := D) (fun π => sfun π ≤ 1)
    linarith
  have hBbig : x < (B.card : ℝ) * L := by
    have h1 : ((D.card : ℝ) - 3 * B.card) * L ≤ 2 * ‖∑ π ∈ D, psi χ ℓ π‖ * L :=
      mul_le_mul_of_nonneg_right (hBlow.trans hssum) hL.le
    rw [hDcard] at h1
    nlinarith
  -- composite norms
  set B1 := B.filter (fun π => (Zsqrtd.norm π).natAbs.Prime) with hB1
  set B2 := B.filter (fun π => ¬ (Zsqrtd.norm π).natAbs.Prime) with hB2
  have hB12 : (B.card : ℝ) = (B1.card : ℝ) + B2.card := by
    exact_mod_cast (Finset.card_filter_add_card_filter_not (s := B)
      (fun π => (Zsqrtd.norm π).natAbs.Prime)).symm
  have hBD : ∀ π ∈ B, π ∈ D := fun π hπ => (Finset.mem_filter.mp hπ).1
  have hB2card : B2.card ≤ (Nat.sqrt ⌊2 * x⌋₊ + 1) * 4 := by
    have hsub : B2 ⊆ (Finset.range (Nat.sqrt ⌊2 * x⌋₊ + 1) ×ˢ U4).image
        (fun pu : ℕ × GaussianInt => (pu.1 : GaussianInt) * pu.2) := by
      intro π hπ
      rw [hB2, Finset.mem_filter] at hπ
      have hπD := (hDmem π).mp (hBD π hπ.1)
      obtain ⟨p, hp, hNp, u, hu, hπu⟩ := composite_norm hπD.1 hπ.2
      rw [Finset.mem_image]
      refine ⟨(p, u), Finset.mem_product.mpr ⟨?_, hu⟩, hπu.symm⟩
      rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_sqrt]
      apply Nat.le_floor
      have := hπD.2.2
      rw [hNp] at this
      push_cast at this ⊢
      nlinarith
    calc B2.card ≤ ((Finset.range (Nat.sqrt ⌊2 * x⌋₊ + 1) ×ˢ U4).image
          (fun pu : ℕ × GaussianInt => (pu.1 : GaussianInt) * pu.2)).card := Finset.card_le_card hsub
      _ ≤ (Finset.range (Nat.sqrt ⌊2 * x⌋₊ + 1) ×ˢ U4).card := Finset.card_image_le
      _ = (Nat.sqrt ⌊2 * x⌋₊ + 1) * U4.card := by rw [Finset.card_product, Finset.card_range]
      _ ≤ (Nat.sqrt ⌊2 * x⌋₊ + 1) * 4 := Nat.mul_le_mul_left _ U4_card_le
  have hsqx : 1 ≤ Real.sqrt x := by
    rw [Real.one_le_sqrt]; linarith
  have hB2L : (B2.card : ℝ) * L ≤ x / 2 := by
    have h1 : (Nat.sqrt ⌊2 * x⌋₊ : ℝ) ≤ 2 * Real.sqrt x := by
      refine (Real.nat_sqrt_le_real_sqrt).trans ?_
      refine (Real.sqrt_le_sqrt (Nat.floor_le (by positivity) : ((⌊2 * x⌋₊ : ℕ) : ℝ) ≤ 2 * x)).trans ?_
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt hxpos.le]
      linarith
    have h2 : (B2.card : ℝ) ≤ 12 * Real.sqrt x := by
      have : (B2.card : ℝ) ≤ ((Nat.sqrt ⌊2 * x⌋₊ : ℝ) + 1) * 4 := by exact_mod_cast hB2card
      linarith
    have h3 : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hxpos.le
    have h4 : (B2.card : ℝ) * L ≤ 12 * Real.sqrt x * L :=
      mul_le_mul_of_nonneg_right h2 hL.le
    nlinarith
  -- prime norms
  set Pf := (Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p => p ∈ Ppsi M χ ℓ) with hPf
  have hB1card : B1.card ≤ 8 * Pf.card := by
    refine Finset.card_le_mul_card_image_of_maps_to (f := fun π => (Zsqrtd.norm π).natAbs)
      ?_ 8 ?_
    · intro π hπ
      rw [hB1, Finset.mem_filter] at hπ
      have hπB := Finset.mem_filter.mp hπ.1
      have hπD := (hDmem π).mp hπB.1
      have hcast : (((Zsqrtd.norm π).natAbs : ℕ) : ℝ) = ((Zsqrtd.norm π : ℤ) : ℝ) := by
        rw [← Int.cast_natCast, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg π)]
      have hlt : ⌊x⌋₊ < (Zsqrtd.norm π).natAbs := by
        rw [Nat.floor_lt hxpos.le, hcast]; exact hπD.2.1
      have hle : (Zsqrtd.norm π).natAbs ≤ ⌊2 * x⌋₊ := Nat.le_floor (by rw [hcast]; exact hπD.2.2)
      rw [hPf, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hlt, hle⟩, hπ.2, ?_, ?_, π, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg π) |>.symm, hπB.2⟩
      · -- `p ≡ 1 (mod 4)`
        have hp := hπ.2
        have hbig : (3 : ℝ) < (Zsqrtd.norm π).natAbs := by rw [hcast]; linarith [hπD.2.1]
        have hbig' : 3 < (Zsqrtd.norm π).natAbs := by exact_mod_cast hbig
        have hodd : (Zsqrtd.norm π).natAbs % 2 = 1 := by
          rcases hp.eq_two_or_odd with h | h
          · omega
          · exact h
        have hsq : ((Zsqrtd.norm π).natAbs : ℤ) = π.re ^ 2 + π.im ^ 2 := by
          rw [Int.natAbs_of_nonneg (GaussianInt.norm_nonneg π), Zsqrtd.norm_def]; ring
        have ha := sq_mod_four π.re
        have hb := sq_mod_four π.im
        omega
      · intro hdvd
        have h1 := Nat.le_of_dvd (by omega) hdvd
        have h2 : (M : ℝ) < (Zsqrtd.norm π).natAbs := by rw [hcast]; linarith [hπD.2.1]
        have h3 : M < (Zsqrtd.norm π).natAbs := by exact_mod_cast h2
        omega
    · intro p _
      have hsub : (↑(B1.filter fun π => (Zsqrtd.norm π).natAbs = p) : Set GaussianInt)
          ⊆ {π : GaussianInt | Prime π ∧ Zsqrtd.norm π = (p : ℤ)} := by
        intro π hπ
        rw [Finset.mem_coe, Finset.mem_filter, hB1, Finset.mem_filter] at hπ
        have hπD := (hDmem π).mp (hBD π hπ.1.1)
        refine ⟨hπD.1, ?_⟩
        rw [← hπ.2, Int.natAbs_of_nonneg (GaussianInt.norm_nonneg π)]
      have hfin : {π : GaussianInt | Prime π ∧ Zsqrtd.norm π = (p : ℤ)}.Finite := by
        refine (PiSet_finite p).subset ?_
        rintro π ⟨h1, h2⟩
        exact ⟨h1, by rw [h2]; simp⟩
      have := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_coe_finset] at this
      exact this.trans (fibre_ncard_le p)
  have hB1L : (B1.card : ℝ) * L ≤ 8 * Pf.card * L := by
    have : (B1.card : ℝ) ≤ 8 * Pf.card := by exact_mod_cast hB1card
    exact mul_le_mul_of_nonneg_right this hL.le
  rw [div_le_iff₀ hL]
  rw [hB12] at hBbig
  nlinarith

/-! ## Step 3, second half: partial summation -/

/-- `∑_{p ∈ P, p ≤ N} 1/p`. -/
def fP (P : Set ℕ) (N : ℕ) : ℝ := ∑ p ∈ (Finset.range (N + 1)).filter (fun p => p ∈ P), (1 : ℝ) / p

theorem fP_mono (P : Set ℕ) {N N' : ℕ} (h : N ≤ N') : fP P N ≤ fP P N' := by
  unfold fP
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  · intro p _ _; positivity

theorem fP_block (P : Set ℕ) {N N' : ℕ} (h : N ≤ N') (_hN' : 0 < N') :
    fP P N + (((Finset.Ioc N N').filter (fun p => p ∈ P)).card : ℝ) / N' ≤ fP P N' := by
  unfold fP
  have hdisj : Disjoint ((Finset.range (N + 1)).filter (fun p => p ∈ P))
      ((Finset.Ioc N N').filter (fun p => p ∈ P)) := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp hp'
    omega
  have hsub : (Finset.range (N + 1)).filter (fun p => p ∈ P) ∪ (Finset.Ioc N N').filter (fun p => p ∈ P)
      ⊆ (Finset.range (N' + 1)).filter (fun p => p ∈ P) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp ⊢
    rcases hp with hp | hp
    · exact ⟨by omega, hp.2⟩
    · exact ⟨by omega, hp.2⟩
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => (1 : ℝ) / p) hsub
    (fun p _ _ => by positivity)
  rw [Finset.sum_union hdisj] at h1
  have h2 : (((Finset.Ioc N N').filter (fun p => p ∈ P)).card : ℝ) / N'
      ≤ ∑ p ∈ (Finset.Ioc N N').filter (fun p => p ∈ P), (1 : ℝ) / p := by
    have := Finset.card_nsmul_le_sum ((Finset.Ioc N N').filter (fun p => p ∈ P))
      (fun p : ℕ => (1 : ℝ) / p) ((1 : ℝ) / N') (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
        have hp0 : (0 : ℝ) < p := by exact_mod_cast (by omega : 0 < p)
        have : (p : ℝ) ≤ N' := by exact_mod_cast hp.1.2
        exact one_div_le_one_div_of_le hp0 this)
    rw [nsmul_eq_mul] at this
    calc _ = (((Finset.Ioc N N').filter (fun p => p ∈ P)).card : ℝ) * (1 / N') := by ring
      _ ≤ _ := this
  linarith

/-- Partial summation in dyadic blocks. -/
theorem divergence_of_dyadic (P : Set ℕ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ x : ℝ in atTop, c * x / Real.log x
      ≤ (((Finset.Ioc ⌊x⌋₊ ⌊2 * x⌋₊).filter (fun p => p ∈ P)).card : ℝ)) :
    Tendsto (fun x : ℝ => ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p ∈ P), (1 : ℝ) / p)
      atTop atTop := by
  obtain ⟨x₀, hx₀⟩ := eventually_atTop.mp h
  set K : ℕ := ⌈x₀⌉₊ + 1 with hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c' : ℝ := c / (2 * Real.log 2) with hc'
  have hc'pos : 0 < c' := by positivity
  have hblock : ∀ k : ℕ, K ≤ k → fP P (2 ^ k) + c' / (k + 1) ≤ fP P (2 ^ (k + 1)) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hx : x₀ ≤ ((2 ^ k : ℕ) : ℝ) := by
      have h1 : x₀ ≤ ⌈x₀⌉₊ := Nat.le_ceil x₀
      have h2 : ((⌈x₀⌉₊ : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : ⌈x₀⌉₊ ≤ k)
      have h3 : (k : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
      linarith
    have hh := hx₀ _ hx
    have e2 : (2 : ℝ) * ((2 ^ k : ℕ) : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [e2, Nat.floor_natCast, Nat.floor_natCast] at hh
    have hlog : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by
      push_cast; rw [Real.log_pow]
    rw [hlog] at hh
    have hb := fP_block P (N := 2 ^ k) (N' := 2 ^ (k + 1)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      (by positivity)
    have hpow : (0 : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) := by positivity
    have h4 : c' / (k + 1) ≤ (((Finset.Ioc (2 ^ k) (2 ^ (k + 1))).filter (fun p => p ∈ P)).card : ℝ)
        / ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [le_div_iff₀ hpow]
      have h5 : c' / (k + 1) * ((2 ^ (k + 1) : ℕ) : ℝ) ≤ c * ((2 ^ k : ℕ) : ℝ) / (k * Real.log 2) := by
        rw [hc']
        push_cast
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have h2k : (0 : ℝ) < 2 ^ k := by positivity
        have : c / (2 * Real.log 2) * 2 ^ (k + 1) * (k * Real.log 2) = c * 2 ^ k * k := by
          rw [pow_succ]; field_simp
        rw [this]
        have : c * 2 ^ k * (k : ℝ) ≤ c * 2 ^ k * ((k : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      linarith
    linarith
  have hind : ∀ m : ℕ, c' * (∑ i ∈ Finset.range (K + m), 1 / ((i : ℝ) + 1)
      - ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1)) ≤ fP P (2 ^ (K + m)) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, sub_self, mul_zero]
      unfold fP; positivity
    | succ m ih =>
      have := hblock (K + m) (by omega)
      rw [← add_assoc, Finset.sum_range_succ]
      have e : c' * (∑ i ∈ Finset.range (K + m), 1 / ((i : ℝ) + 1) + 1 / (((K + m : ℕ) : ℝ) + 1)
          - ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1))
          = c' * (∑ i ∈ Finset.range (K + m), 1 / ((i : ℝ) + 1)
          - ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1)) + c' / (((K + m : ℕ) : ℝ) + 1) := by ring
      rw [e]
      linarith
  rw [tendsto_atTop]
  intro b
  have hH := Real.tendsto_sum_range_one_div_nat_succ_atTop
  rw [tendsto_atTop] at hH
  obtain ⟨n, hn⟩ := (hH (b / c' + ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1))).exists_forall_of_atTop
  have hn' := hn (K + n) (by omega)
  have hb : b ≤ fP P (2 ^ (K + n)) := by
    refine le_trans ?_ (hind n)
    have : b / c' ≤ ∑ i ∈ Finset.range (K + n), 1 / ((i : ℝ) + 1)
        - ∑ i ∈ Finset.range K, 1 / ((i : ℝ) + 1) := by linarith
    calc b = c' * (b / c') := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left this hc'pos.le
  filter_upwards [eventually_ge_atTop (((2 ^ (K + n) : ℕ) : ℝ))] with x hx
  have : 2 ^ (K + n) ≤ ⌊x⌋₊ := Nat.le_floor hx
  exact hb.trans (fP_mono P this)

/-- The second half of Step 3: `ds:eq:Pxi` (qualitatively) from the counting form. -/
theorem pxiDivergence_of_counting (h : PxiCounting) : PxiDivergence := by
  intro M χ ℓ hM hG hN
  obtain ⟨c, hc, hcount⟩ := h M χ ℓ hM hG hN
  exact divergence_of_dyadic _ hc hcount

/-! ## Step 4: the exceptional set -/

theorem negligible_empty : Negligible ∅ := by
  unfold Negligible
  simp

theorem negligible_list {α : Type*} (S : α → Set ℕ) :
    ∀ Ξ : List α, (∀ ξ ∈ Ξ, Negligible (S ξ)) → Negligible {n | ∃ ξ ∈ Ξ, n ∈ S ξ}
  | [], _ => by simpa using negligible_empty
  | ξ :: Ξ, h => by
    have h1 := h ξ List.mem_cons_self
    have h2 := negligible_list S Ξ (fun ξ' hξ' => h ξ' (List.mem_cons_of_mem _ hξ'))
    have : {n | ∃ ξ' ∈ ξ :: Ξ, n ∈ S ξ'} = S ξ ∪ {n | ∃ ξ' ∈ Ξ, n ∈ S ξ'} := by
      ext n; simp
    rw [this]
    exact negligible_union h1 h2

/-- **Step 4 of the proof of `ds:prop:F`**: if `𝒫` is a set of split primes with
`∑_{p ∈ 𝒫} 1/p = ∞`, the `n ∈ 𝒩` divisible exactly once by fewer than `k₁` primes of `𝒫` form a
negligible set (from Lemma `ds:lem:HR`). -/
theorem negligible_of_divergence (hHR : HalberstamRichertLemma) (P : Set ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1)
    (hdiv : Tendsto (fun x : ℝ => ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p ∈ P),
      (1 : ℝ) / p) atTop atTop) (k₁ : ℕ) :
    Negligible {n | n ∈ normSet gaussLattice ∧ omegaStarP P n < k₁} := by
  classical
  obtain ⟨C₁, hC₁⟩ := hHR
  unfold Negligible
  have hlim : Tendsto (fun x : ℝ => (2 : ℝ) ^ k₁ * C₁ *
      Real.exp (-(1 / 4) * ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p ∈ P), (1 : ℝ) / p))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -(1 / 4 : ℝ) *
        ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun p => p ∈ P), (1 : ℝ) / p) atTop atBot :=
      hdiv.const_mul_atTop_of_neg (by norm_num)
    have h2 := (Real.tendsto_exp_atBot.comp h1).const_mul ((2 : ℝ) ^ k₁ * C₁)
    simpa using h2
  have hNpos : ∀ᶠ X : ℝ in atTop, (0 : ℝ) < normCount gaussLattice X :=
    Fibres.tendsto_normCount_atTop.eventually_gt_atTop 0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun X => by positivity) ?_
  filter_upwards [hNpos, eventually_ge_atTop (2 : ℝ)] with X hN hX2
  have hX0 : (0 : ℝ) ≤ X := by linarith
  set Pf := (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p ∈ P) with hPf
  -- the count is at most `2^k₁ ∑ 2^{-ω*}`
  have hsub : {n : ℕ | (n ∈ normSet gaussLattice ∧ omegaStarP P n < k₁) ∧ (n : ℝ) ≤ X}
      = ↑((normsUpTo gaussLattice X).filter fun n => omegaStarP P n < k₁) := by
    ext n
    simp only [Set.mem_ofPred_eq, normsUpTo, Finset.coe_filter, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨Nat.lt_succ_of_le (Nat.le_floor h3), h1⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h2, h3⟩, (Nat.floor_le hX0 |> fun h => le_trans (by exact_mod_cast Nat.lt_succ_iff.mp h1) h)⟩
  rw [hsub, Set.ncard_coe_finset]
  have hcount : (((normsUpTo gaussLattice X).filter fun n => omegaStarP P n < k₁).card : ℝ)
      ≤ (2 : ℝ) ^ k₁ * ∑ n ∈ normsUpTo gaussLattice X, (2 : ℝ)⁻¹ ^ omegaStarP P n := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun n _ => ?_
    split_ifs with h
    · have h2 : (2 : ℝ)⁻¹ ^ k₁ ≤ (2 : ℝ)⁻¹ ^ omegaStarP P n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) h.le
      have h3 : (2 : ℝ) ^ k₁ * (2 : ℝ)⁻¹ ^ k₁ = 1 := by
        rw [← mul_pow]; norm_num
      have h4 : (2 : ℝ) ^ k₁ * (2 : ℝ)⁻¹ ^ k₁ ≤ (2 : ℝ) ^ k₁ * (2 : ℝ)⁻¹ ^ omegaStarP P n :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
      push_cast
      linarith
    · positivity
  have hHRX := (hC₁ P 1 X hP (by norm_num) (by norm_num) hX2).2
  -- the product is at most `exp(-(1/4) ∑ 1/p)`
  have hprod : ∏ p ∈ Pf, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))
      ≤ Real.exp (-(1 / 4) * ∑ p ∈ Pf, (1 : ℝ) / p) := by
    rw [Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_le_prod₀ (fun p hp => ?_) (fun p hp => ?_)
    all_goals
      have hpP := (hP p (Finset.mem_filter.mp hp).2).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have hppos : (0 : ℝ) < p := by linarith
      have hinv : 1 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]; linarith
      have hinvpos : 0 < 1 / (p : ℝ) := by positivity
      have e1 : 1 / (2 * (p : ℝ)) = (1 / 2) * (1 / p) := by field_simp
      have e2 : 1 / (2 * (p : ℝ) ^ 2) = (1 / 2) * (1 / p) * (1 / p) := by field_simp
      rw [e1, e2]
    · nlinarith
    · have := Real.add_one_le_exp (-(1 / 4) * (1 / (p : ℝ)))
      nlinarith
  have hC₁N : 0 ≤ C₁ * normCount gaussLattice X := by
    by_contra hneg
    rw [not_le] at hneg
    have hprodpos : 0 ≤ ∏ p ∈ Pf, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)) := by
      refine Finset.prod_nonneg fun p hp => ?_
      have hpP := (hP p (Finset.mem_filter.mp hp).2).1
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpP.two_le
      have hppos : (0 : ℝ) < p := by linarith
      have hinv : 1 / (p : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hppos (by norm_num)]; linarith
      have hinvpos : 0 < 1 / (p : ℝ) := by positivity
      have e1 : 1 / (2 * (p : ℝ)) = (1 / 2) * (1 / p) := by field_simp
      have e2 : 1 / (2 * (p : ℝ) ^ 2) = (1 / 2) * (1 / p) * (1 / p) := by field_simp
      rw [e1, e2]
      nlinarith
    have hsum0 : 0 ≤ ∑ n ∈ normsUpTo gaussLattice X, (2 : ℝ)⁻¹ ^ omegaStarP P n :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsumpos : 0 < ∑ n ∈ normsUpTo gaussLattice X, (2 : ℝ)⁻¹ ^ omegaStarP P n := by
      have hne : (normsUpTo gaussLattice X).Nonempty := by
        rw [← Finset.card_pos, card_normsUpTo _ hX0]; exact_mod_cast hN
      exact Finset.sum_pos (fun _ _ => by positivity) hne
    have := mul_nonpos_of_nonpos_of_nonneg hneg.le hprodpos
    linarith
  rw [div_le_iff₀ hN]
  calc (((normsUpTo gaussLattice X).filter fun n => omegaStarP P n < k₁).card : ℝ)
      ≤ (2 : ℝ) ^ k₁ * ∑ n ∈ normsUpTo gaussLattice X, (2 : ℝ)⁻¹ ^ omegaStarP P n := hcount
    _ ≤ (2 : ℝ) ^ k₁ * (C₁ * normCount gaussLattice X *
          ∏ p ∈ Pf, (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2))) :=
        mul_le_mul_of_nonneg_left hHRX (by positivity)
    _ ≤ (2 : ℝ) ^ k₁ * (C₁ * normCount gaussLattice X *
          Real.exp (-(1 / 4) * ∑ p ∈ Pf, (1 : ℝ) / p)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod hC₁N) (by positivity)
    _ = (2 : ℝ) ^ k₁ * C₁ * Real.exp (-(1 / 4) * ∑ p ∈ Pf, (1 : ℝ) / p)
          * normCount gaussLattice X := by ring

/-- Steps 3 and 4 give the two statements on trigonometric monomials from the deterministic
part. -/
theorem trig_of_fourier (hHR : HalberstamRichertLemma) (h3 : PxiDivergence) (hF : FibreFourier) :
    FibreAngleCancellation ∧ FibreResidueEquidist := by
  have key : ∀ (M k₀ : ℕ) (δ : ℝ), 1 ≤ M → 0 < δ →
      ∃ E : Set ℕ, (∀ n ∈ E, 0 < n) ∧ Negligible E ∧
        ∀ n ∈ normSet gaussLattice, n ∉ E →
          (∀ k : ℤ, k ≠ 0 → |k| ≤ k₀ → ∀ g : Ohat → ℂ, LevelC M g → (∀ y, ‖g y‖ ≤ 1) →
            ‖∑ᶠ d ∈ Phi gaussLattice n, g (diag d) * (d / (‖d‖ : ℂ)) ^ k‖
              ≤ δ * r gaussLattice n) ∧
          (∀ g : Ohat → ℝ, Continuous g → (∀ y z : Ohat, g (y + M • z) = g y) →
            (∀ y, |g y| ≤ 1) →
            |(∑ᶠ d ∈ Phi gaussLattice n, g (diag d)) / r gaussLattice n
              - ∫ y, g y ∂(sigmaFin (diagZ n))| ≤ δ) := by
    intro M k₀ δ hM hδ
    obtain ⟨Ξ, k₁, hΞ, hconc⟩ := hF M k₀ δ hM hδ
    refine ⟨{n | ∃ ξ ∈ Ξ, n ∈ {n | n ∈ normSet gaussLattice ∧
        omegaStarP (Ppsi M ξ.1 ξ.2) n < k₁}}, ?_, ?_, ?_⟩
    · rintro n ⟨ξ, -, ⟨z, -, hz, hN⟩, -⟩
      have : (0 : ℝ) < n := by rw [← hN]; exact Complex.normSq_pos.mpr hz
      exact_mod_cast this
    · refine negligible_list _ Ξ fun ξ hξ => ?_
      exact negligible_of_divergence hHR _ (fun p (hp : p ∈ Ppsi M ξ.1 ξ.2) => ⟨hp.1, hp.2.1⟩)
        (h3 M ξ.1 ξ.2 hM (hΞ ξ hξ).1 (hΞ ξ hξ).2) k₁
    · intro n hn hnE
      refine hconc n hn fun ξ hξ => ?_
      by_contra hlt
      exact hnE ⟨ξ, hξ, hn, not_le.mp hlt⟩
  constructor
  · intro M k₀ δ hM hδ
    obtain ⟨E, h1, h2, h3'⟩ := key M k₀ δ hM hδ
    exact ⟨E, h1, h2, fun n hn hnE => (h3' n hn hnE).1⟩
  · intro M δ hM hδ
    obtain ⟨E, h1, h2, h3'⟩ := key M 0 δ hM hδ
    exact ⟨E, h1, h2, fun n hn hnE => (h3' n hn hnE).2⟩

/-! ## Step 7: trigonometric approximation -/

theorem exists_angle (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ θ : AddCircle (1 : ℝ), ((AddCircle.toCircle θ : Circle) : ℂ) = u := by
  refine ⟨((Complex.arg u / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  have := Complex.norm_mul_exp_arg_mul_I u
  rw [hu] at this
  simp only [Complex.ofReal_one, one_mul] at this
  convert this using 2
  have := Real.pi_pos
  push_cast
  field_simp

theorem toCircle_coe (s : ℝ) : ((AddCircle.toCircle (s : AddCircle (1 : ℝ)) : Circle) : ℂ) = e s := by
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  unfold e
  congr 1
  push_cast
  ring

/-- `(t, y, θ) ↦ H(√t θ, y)` on `(ℝ × Ô) × S¹`. -/
def circ (H : G → ℝ) (hH : Continuous H) : C((ℝ × Ohat) × AddCircle (1 : ℝ), ℂ) :=
  ⟨fun x => (H ((Real.sqrt x.1.1 : ℂ) * ((AddCircle.toCircle x.2 : Circle) : ℂ), x.1.2) : ℂ), by
    refine Complex.continuous_ofReal.comp (hH.comp (Continuous.prodMk ?_ ?_))
    · exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (continuous_fst.comp continuous_fst))).mul
        (continuous_subtypeVal.comp (AddCircle.continuous_toCircle.comp continuous_snd))
    · exact continuous_snd.comp continuous_fst⟩

/-- `(t, y) ↦ (θ ↦ H(√t θ, y))`, a continuous map into `C(S¹, ℂ)`. -/
def Fc (H : G → ℝ) (hH : Continuous H) : C(ℝ × Ohat, C(AddCircle (1 : ℝ), ℂ)) := (circ H hH).curry

theorem Fc_apply (H : G → ℝ) (hH : Continuous H) (x : ℝ × Ohat) (θ : AddCircle (1 : ℝ)) :
    Fc H hH x θ = (H ((Real.sqrt x.1 : ℂ) * ((AddCircle.toCircle θ : Circle) : ℂ), x.2) : ℂ) := rfl

/-- Uniform approximation of the functions `θ ↦ H(√t θ, y)`, `0 ≤ t ≤ 4`, by trigonometric
polynomials with frequencies in a fixed finite set and bounded coefficients, chosen as a function
of the function approximated. (The paper uses Fejér means; here: compactness of the family and the
density of trigonometric polynomials.) -/
theorem exists_trig_approx (H : G → ℝ) (hH : Continuous H) {η : ℝ} (hη : 0 < η) :
    ∃ (Ks : Finset ℤ) (A : ℝ) (L : ℝ × Ohat → ℤ → ℂ), 0 ∈ Ks ∧ 0 < A ∧
      (∀ x k, ‖L x k‖ ≤ A) ∧
      (∀ x x', Fc H hH x = Fc H hH x' → L x = L x') ∧
      ∀ x : ℝ × Ohat, x.1 ∈ Set.Icc (0 : ℝ) 4 → ∀ θ : AddCircle (1 : ℝ),
        ‖Fc H hH x θ - ∑ k ∈ Ks, L x k * AddCircle.fourier k θ‖ ≤ η := by
  have hS : IsCompact (Fc H hH '' (Set.Icc (0 : ℝ) 4 ×ˢ (Set.univ : Set Ohat))) :=
    (isCompact_Icc.prod isCompact_univ).image (Fc H hH).continuous
  obtain ⟨T, hTfin, hT⟩ := Metric.totallyBounded_iff.mp hS.totallyBounded (η / 2) (by positivity)
  have hd : Dense ((Submodule.span ℂ (Set.range (AddCircle.fourier (T := (1 : ℝ))))) :
      Set C(AddCircle (1 : ℝ), ℂ)) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr AddCircle.span_fourier_closure_eq_top
  have hex : ∀ c : C(AddCircle (1 : ℝ), ℂ), ∃ l : ℤ →₀ ℂ,
      dist c (l.sum fun k a => a • (AddCircle.fourier k : C(AddCircle (1 : ℝ), ℂ))) < η / 2 := fun c => by
    obtain ⟨p, hp, hd⟩ := hd.exists_dist_lt c (half_pos hη)
    obtain ⟨l, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hp
    exact ⟨l, hd⟩
  choose l hl using hex
  let Ks : Finset ℤ := insert 0 (hTfin.toFinset.biUnion fun c => (l c).support)
  let A : ℝ := 1 + ∑ c ∈ hTfin.toFinset, ∑ k ∈ (l c).support, ‖l c k‖
  let Lf : C(AddCircle (1 : ℝ), ℂ) → ℤ → ℂ := fun f k =>
    if h : ∃ c ∈ T, dist f c < η / 2 then l h.choose k else 0
  have hA1 : ∀ c ∈ T, ∀ k, ‖l c k‖ ≤ A := by
    intro c hc k
    by_cases hk : k ∈ (l c).support
    · have h1 : ‖l c k‖ ≤ ∑ k ∈ (l c).support, ‖l c k‖ :=
        Finset.single_le_sum (f := fun k => ‖l c k‖) (fun _ _ => norm_nonneg _) hk
      have h2 : ∑ k ∈ (l c).support, ‖l c k‖
          ≤ ∑ c ∈ hTfin.toFinset, ∑ k ∈ (l c).support, ‖l c k‖ :=
        Finset.single_le_sum (f := fun c => ∑ k ∈ (l c).support, ‖l c k‖)
          (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (hTfin.mem_toFinset.mpr hc)
      show _ ≤ 1 + _
      linarith
    · rw [Finsupp.notMem_support_iff.mp hk, norm_zero]
      show (0 : ℝ) ≤ 1 + _
      have : (0 : ℝ) ≤ ∑ c ∈ hTfin.toFinset, ∑ k ∈ (l c).support, ‖l c k‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      linarith
  have hApos : 0 < A := by
    show (0 : ℝ) < 1 + _
    have : (0 : ℝ) ≤ ∑ c ∈ hTfin.toFinset, ∑ k ∈ (l c).support, ‖l c k‖ :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
    linarith
  refine ⟨Ks, A, fun x => Lf (Fc H hH x), Finset.mem_insert_self _ _, hApos, ?_, ?_, ?_⟩
  · intro x k
    show ‖Lf (Fc H hH x) k‖ ≤ A
    simp only [Lf]
    split_ifs with h
    · exact hA1 _ h.choose_spec.1 k
    · rw [norm_zero]; exact hApos.le
  · intro x x' hxx
    show Lf (Fc H hH x) = Lf (Fc H hH x')
    rw [hxx]
  · intro x hx θ
    have hmem : Fc H hH x ∈ Fc H hH '' (Set.Icc (0 : ℝ) 4 ×ˢ (Set.univ : Set Ohat)) :=
      ⟨x, ⟨hx, Set.mem_univ _⟩, rfl⟩
    have h : ∃ c ∈ T, dist (Fc H hH x) c < η / 2 := by
      have := hT hmem
      simp only [Set.mem_iUnion, Metric.mem_ball] at this
      obtain ⟨c, hc, hdist⟩ := this
      exact ⟨c, hc, hdist⟩
    have hLf : ∀ k, Lf (Fc H hH x) k = l h.choose k := fun k => by
      simp only [Lf]; rw [dite_eq_left h]
    obtain ⟨hcT, hcd⟩ := h.choose_spec
    set c := h.choose with hcdef
    have hval : (l c).sum (fun k a => a • (AddCircle.fourier k : C(AddCircle (1 : ℝ), ℂ))) θ
        = ∑ k ∈ Ks, l c k * AddCircle.fourier k θ := by
      rw [Finsupp.sum, _root_.sum_apply]
      simp only [_root_.smul_apply, smul_eq_mul]
      apply Finset.sum_subset
      · intro k hk
        exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨c, hTfin.mem_toFinset.mpr hcT, hk⟩)
      · intro k _ hk
        rw [Finsupp.notMem_support_iff.mp hk, zero_mul]
    have hdist : dist (Fc H hH x) ((l c).sum fun k a => a • (AddCircle.fourier k : C(AddCircle (1 : ℝ), ℂ)))
        < η := by
      have := dist_triangle (Fc H hH x) c ((l c).sum fun k a => a • (AddCircle.fourier k : C(AddCircle (1 : ℝ), ℂ)))
      have := hl c
      linarith
    have hpt := ContinuousMap.dist_apply_le_dist (f := Fc H hH x)
      (g := (l c).sum fun k a => a • (AddCircle.fourier k : C(AddCircle (1 : ℝ), ℂ))) θ
    rw [hval, dist_eq_norm] at hpt
    simp only [hLf]
    linarith

theorem integral_fourier_coe (k : ℤ) :
    ∫ s in (0 : ℝ)..1, (AddCircle.fourier k (s : AddCircle (1 : ℝ)) : ℂ) = if k = 0 then 1 else 0 := by
  simp_rw [AddCircle.fourier_coe_apply]
  split_ifs with h
  · subst h; simp
  · have hc : (2 * Real.pi * Complex.I * k : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero, h]
    have h2 : ∀ x : ℝ, Complex.exp (2 * Real.pi * Complex.I * k * x / ((1 : ℝ) : ℂ))
        = Complex.exp (2 * Real.pi * Complex.I * k * x) := by intro x; simp
    simp_rw [h2]
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp (2 * Real.pi * Complex.I * k * ((1 : ℝ) : ℂ)) = 1 := by
      rw [show (2 * Real.pi * Complex.I * k * ((1 : ℝ) : ℂ) : ℂ) = k * (2 * Real.pi * Complex.I) by
        push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1]; simp

/-- **Step 7 of the proof of `ds:prop:F`**: Proposition F from the two statements on
trigonometric monomials. -/
theorem propositionF_of_trig (h1 : FibreAngleCancellation) (h2 : FibreResidueEquidist) :
    PropositionF := by
  classical
  intro M H ε hM hc hcs hlev hε
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ x, |H x| ≤ C := by
    obtain ⟨C, hC⟩ := hc.bounded_above_of_compact_support hcs
    exact ⟨C, fun x => by simpa using hC x⟩
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0, 0))
  set B : ℝ := C + 1 with hB
  have hBpos : 0 < B := by positivity
  obtain ⟨Ks, A, L, h0K, hA, hLb, hLcongr, hLapp⟩ :=
    exists_trig_approx H hc (η := ε / 4) (by positivity)
  have hcard : 0 < (Ks.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, h0K⟩
  set k₀ : ℕ := Ks.sup Int.natAbs with hk₀
  set δ₁ : ℝ := ε / (4 * A * Ks.card) with hδ₁
  set δ₂ : ℝ := ε / (4 * B) with hδ₂
  obtain ⟨E₁, hE₁pos, hE₁neg, hE₁⟩ := h1 M k₀ δ₁ hM (by positivity)
  obtain ⟨E₂, hE₂pos, hE₂neg, hE₂⟩ := h2 M δ₂ hM (by positivity)
  refine ⟨E₁ ∪ E₂, ?_, negligible_union hE₁neg hE₂neg, ?_⟩
  · rintro n (h | h)
    exacts [hE₁pos n h, hE₂pos n h]
  intro R n hR hn hnE hn4
  have hnE₁ : n ∉ E₁ := fun h => hnE (Or.inl h)
  have hnE₂ : n ∉ E₂ := fun h => hnE (Or.inr h)
  have hnpos : (0 : ℝ) < n := by
    obtain ⟨z, -, hz, hN⟩ := hn
    rw [← hN]; exact Complex.normSq_pos.mpr hz
  set t : ℝ := (n : ℝ) / R ^ 2 with ht
  have htI : t ∈ Set.Icc (0 : ℝ) 4 :=
    ⟨by positivity, by rw [ht, div_le_iff₀ (by positivity)]; exact hn4⟩
  have hsqrt : Real.sqrt t = Real.sqrt n / R := by
    rw [ht, Real.sqrt_div' _ (by positivity), Real.sqrt_sq hR.le]
  set Φ := (Phi_fin n).toFinset with hΦ
  have hr : r gaussLattice n = Φ.card := r_eq_card n
  have hrpos : (0 : ℝ) < Φ.card := by rw [← hr]; exact_mod_cast r_pos' hn
  have hsn : 0 < Real.sqrt n := Real.sqrt_pos.mpr hnpos
  have hnorm : ∀ d ∈ Φ, ‖d‖ = Real.sqrt n := by
    intro d hd
    have hd' := ((Phi_fin n).mem_toFinset.mp hd).2
    rw [N_eq] at hd'
    rw [← hd', Real.sqrt_sq (norm_nonneg _)]
  let u : ℂ → ℂ := fun d => d / (‖d‖ : ℂ)
  have hu : ∀ d ∈ Φ, ‖u d‖ = 1 := by
    intro d hd
    have := hnorm d hd
    simp only [u, norm_div, Complex.norm_real, norm_norm]
    rw [this]; exact div_self hsn.ne'
  have hemb : ∀ d ∈ Φ, emb R d = ((Real.sqrt t : ℂ) * u d, diag d) := by
    intro d hd
    unfold emb
    congr 1
    simp only [u]
    rw [hsqrt, hnorm d hd]
    push_cast
    have h1 : (Real.sqrt n : ℂ) ≠ 0 := by exact_mod_cast hsn.ne'
    have h2 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
    field_simp
  let θ : ℂ → AddCircle (1 : ℝ) := fun d =>
    if h : ‖u d‖ = 1 then (exists_angle (u d) h).choose else 0
  have hθ : ∀ d ∈ Φ, ((AddCircle.toCircle (θ d) : Circle) : ℂ) = u d := by
    intro d hd
    simp only [θ]
    rw [dite_eq_left (hu d hd)]
    exact (exists_angle (u d) (hu d hd)).choose_spec
  have hfour : ∀ d ∈ Φ, ∀ k : ℤ, (AddCircle.fourier k (θ d) : ℂ) = u d ^ k := by
    intro d hd k
    rw [AddCircle.fourier_apply, AddCircle.toCircle_zsmul, Circle.coe_zpow, hθ d hd]
  have hLevel : ∀ (y z : Ohat), L (t, y + M • z) = L (t, y) := by
    intro y z
    apply hLcongr
    ext θ'
    rw [Fc_apply, Fc_apply]
    simp only
    rw [hlev]
  -- (a) the approximation at the points of the fibre
  have ha : ∀ d ∈ Φ, ‖(H (emb R d) : ℂ) - ∑ k ∈ Ks, L (t, diag d) k * u d ^ k‖ ≤ ε / 4 := by
    intro d hd
    have := hLapp (t, diag d) htI (θ d)
    rw [Fc_apply] at this
    simp only [hθ d hd, hfour d hd] at this
    rw [hemb d hd]; exact this
  -- (b) the nonzero frequencies
  have hb : ∀ k ∈ Ks, k ≠ 0 → ‖∑ d ∈ Φ, L (t, diag d) k * u d ^ k‖ ≤ A * (δ₁ * Φ.card) := by
    intro k hk hk0
    have hkk : |k| ≤ (k₀ : ℤ) := by
      rw [Int.abs_eq_natAbs]; exact_mod_cast Finset.le_sup (f := Int.natAbs) hk
    have := hE₁ n hn hnE₁ k hk0 hkk (fun y => L (t, y) k / A)
      (fun y z => by simp only [hLevel y z])
      (fun y => by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hA.le]
        exact div_le_one_of_le₀ (hLb _ _) hA.le)
    rw [finsum_mem_eq_finite_toFinset_sum _ (Phi_fin n), hr] at this
    have heq : ∑ d ∈ Φ, L (t, diag d) k * u d ^ k
        = (A : ℂ) * ∑ d ∈ Φ, L (t, diag d) k / A * u d ^ k := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
      have : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
      field_simp
    rw [heq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hA.le]
    exact mul_le_mul_of_nonneg_left this hA.le
  -- (c) the frequency zero
  let Hbar : Ohat → ℝ := fun y => ∫ s in (0 : ℝ)..1, H ((Real.sqrt t : ℂ) * e s, y)
  have hc0 : ∀ y, ‖L (t, y) 0 - (Hbar y : ℂ)‖ ≤ ε / 4 := by
    intro y
    have hF : ∀ s : ℝ, Fc H hc (t, y) (s : AddCircle (1 : ℝ))
        = (H ((Real.sqrt t : ℂ) * e s, y) : ℂ) := by
      intro s; rw [Fc_apply, toCircle_coe]
    have hI1 : ∫ s in (0 : ℝ)..1, Fc H hc (t, y) (s : AddCircle (1 : ℝ)) = (Hbar y : ℂ) := by
      simp_rw [hF]; exact intervalIntegral.integral_ofReal
    have hcontk : ∀ k : ℤ, Continuous fun s : ℝ =>
        (AddCircle.fourier k (s : AddCircle (1 : ℝ)) : ℂ) := fun k =>
      (map_continuous (AddCircle.fourier k)).comp (AddCircle.continuous_mk' _)
    have hI2 : ∫ s in (0 : ℝ)..1, ∑ k ∈ Ks, L (t, y) k * AddCircle.fourier k (s : AddCircle (1 : ℝ))
        = L (t, y) 0 := by
      rw [intervalIntegral.integral_finsetSum]
      · simp_rw [intervalIntegral.integral_const_mul, integral_fourier_coe]
        simp [h0K]
      · intro k _
        exact (continuous_const.mul (hcontk k)).intervalIntegrable _ _
    have hcont1 : Continuous fun s : ℝ => Fc H hc (t, y) (s : AddCircle (1 : ℝ)) :=
      (map_continuous (Fc H hc (t, y))).comp (AddCircle.continuous_mk' _)
    have hcont2 : Continuous fun s : ℝ =>
        ∑ k ∈ Ks, L (t, y) k * AddCircle.fourier k (s : AddCircle (1 : ℝ)) :=
      continuous_finsetSum _ fun k _ => continuous_const.mul (hcontk k)
    have hsub : ∫ s in (0 : ℝ)..1, (Fc H hc (t, y) (s : AddCircle (1 : ℝ))
        - ∑ k ∈ Ks, L (t, y) k * AddCircle.fourier k (s : AddCircle (1 : ℝ)))
        = (Hbar y : ℂ) - L (t, y) 0 := by
      rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
        (hcont2.intervalIntegrable _ _), hI1, hI2]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := ε / 4)
      (f := fun s : ℝ => Fc H hc (t, y) (s : AddCircle (1 : ℝ))
        - ∑ k ∈ Ks, L (t, y) k * AddCircle.fourier k (s : AddCircle (1 : ℝ)))
      (fun s _ => hLapp (t, y) htI _)
    rw [hsub] at hbd
    rw [norm_sub_rev]; simpa using hbd
  -- (d) the residues
  have hHbar_cont : Continuous Hbar := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    exact hc.comp (((continuous_circle t).comp continuous_snd).prodMk continuous_fst)
  have hHbar_level : ∀ y z : Ohat, Hbar (y + M • z) = Hbar y := by
    intro y z; simp only [Hbar, hlev _ y z]
  have hHbar_bd : ∀ y, |Hbar y| ≤ B := by
    intro y
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := C)
      (f := fun s : ℝ => H ((Real.sqrt t : ℂ) * e s, y)) (fun s _ => by simpa using hC _)
    simp only [sub_zero, abs_one, mul_one, Real.norm_eq_abs] at this
    show |Hbar y| ≤ C + 1
    linarith
  have hd := hE₂ n hn hnE₂ (fun y => Hbar y / B) (hHbar_cont.div_const _)
    (fun y z => by simp only [hHbar_level y z])
    (fun y => by rw [abs_div, abs_of_pos hBpos]; exact div_le_one_of_le₀ (hHbar_bd y) hBpos.le)
  rw [finsum_mem_eq_finite_toFinset_sum _ (Phi_fin n), hr, integral_div, ← Finset.sum_div] at hd
  have hd' : |(∑ d ∈ Φ, Hbar (diag d)) - Φ.card * ∫ y, Hbar y ∂(sigmaFin (diagZ n))|
      ≤ ε / 4 * Φ.card := by
    have hid : (∑ d ∈ Φ, Hbar (diag d)) / B / Φ.card - (∫ y, Hbar y ∂(sigmaFin (diagZ n))) / B
        = ((∑ d ∈ Φ, Hbar (diag d)) - Φ.card * ∫ y, Hbar y ∂(sigmaFin (diagZ n)))
          / (B * Φ.card) := by
      field_simp
    rw [hid, abs_div, abs_of_pos (by positivity : 0 < B * Φ.card), div_le_iff₀ (by positivity)]
      at hd
    calc _ ≤ δ₂ * (B * Φ.card) := hd
      _ = ε / 4 * Φ.card := by rw [hδ₂]; field_simp
  -- (e) Fubini
  have hPsi : ∫ y, Hbar y ∂(sigmaFin (diagZ n)) = Psi H (type R n) := by
    show _ = ∫ s in (0 : ℝ)..1, ∫ y, H ((Real.sqrt t : ℂ) * e s, y) ∂(sigmaFin (diagZ n))
    simp only [Hbar]
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [integral_integral_swap]
    refine Integrable.mono' (integrable_const C) ?_ (ae_of_all _ fun z => by simpa [Function.uncurry] using hC _)
    exact (hc.comp (((continuous_circle t).comp continuous_snd).prodMk
      continuous_fst)).aestronglyMeasurable
  -- assembly
  have hS1 : ‖∑ d ∈ Φ, ((H (emb R d) : ℂ) - ∑ k ∈ Ks, L (t, diag d) k * u d ^ k)‖
      ≤ ε / 4 * Φ.card := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Φ _ (ε / 4) ha
    rw [nsmul_eq_mul] at this
    linarith
  have hsplit : ∑ d ∈ Φ, ∑ k ∈ Ks, L (t, diag d) k * u d ^ k
      = ∑ d ∈ Φ, L (t, diag d) 0 + ∑ k ∈ Ks.erase 0, ∑ d ∈ Φ, L (t, diag d) k * u d ^ k := by
    rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ h0K]
    simp
  have hS2 : ‖∑ k ∈ Ks.erase 0, ∑ d ∈ Φ, L (t, diag d) k * u d ^ k‖ ≤ ε / 4 * Φ.card := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul (Ks.erase 0) _ (A * (δ₁ * Φ.card))
      (fun k hk => hb k (Finset.mem_of_mem_erase hk) (Finset.ne_of_mem_erase hk))
    refine this.trans ?_
    rw [nsmul_eq_mul]
    have hle : ((Ks.erase 0).card : ℝ) ≤ Ks.card := by exact_mod_cast Finset.card_erase_le
    have hnn : 0 ≤ A * (δ₁ * Φ.card) := by positivity
    calc ((Ks.erase 0).card : ℝ) * (A * (δ₁ * Φ.card)) ≤ Ks.card * (A * (δ₁ * Φ.card)) :=
          mul_le_mul_of_nonneg_right hle hnn
      _ = ε / 4 * Φ.card := by rw [hδ₁]; field_simp
  have hS3 : ‖∑ d ∈ Φ, (L (t, diag d) 0 - (Hbar (diag d) : ℂ))‖ ≤ ε / 4 * Φ.card := by
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul Φ _ (ε / 4) (fun d _ => hc0 (diag d))
    rw [nsmul_eq_mul] at this
    linarith
  have hS4 : ‖((∑ d ∈ Φ, Hbar (diag d) : ℝ) : ℂ) - ((Φ.card * Psi H (type R n) : ℝ) : ℂ)‖
      ≤ ε / 4 * Φ.card := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← hPsi]; exact hd'
  have hfinal : ‖((∑ d ∈ Φ, H (emb R d) : ℝ) : ℂ) - ((Φ.card * Psi H (type R n) : ℝ) : ℂ)‖
      ≤ ε * Φ.card := by
    have hid : ((∑ d ∈ Φ, H (emb R d) : ℝ) : ℂ) - ((Φ.card * Psi H (type R n) : ℝ) : ℂ)
        = ∑ d ∈ Φ, ((H (emb R d) : ℂ) - ∑ k ∈ Ks, L (t, diag d) k * u d ^ k)
          + ∑ k ∈ Ks.erase 0, ∑ d ∈ Φ, L (t, diag d) k * u d ^ k
          + ∑ d ∈ Φ, (L (t, diag d) 0 - (Hbar (diag d) : ℂ))
          + (((∑ d ∈ Φ, Hbar (diag d) : ℝ) : ℂ) - ((Φ.card * Psi H (type R n) : ℝ) : ℂ)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsplit]
      push_cast
      ring
    rw [hid]
    have t1 := norm_add_le (∑ d ∈ Φ, ((H (emb R d) : ℂ) - ∑ k ∈ Ks, L (t, diag d) k * u d ^ k)
          + ∑ k ∈ Ks.erase 0, ∑ d ∈ Φ, L (t, diag d) k * u d ^ k
          + ∑ d ∈ Φ, (L (t, diag d) 0 - (Hbar (diag d) : ℂ)))
          (((∑ d ∈ Φ, Hbar (diag d) : ℝ) : ℂ) - ((Φ.card * Psi H (type R n) : ℝ) : ℂ))
    have t2 := norm_add_le (∑ d ∈ Φ, ((H (emb R d) : ℂ) - ∑ k ∈ Ks, L (t, diag d) k * u d ^ k)
          + ∑ k ∈ Ks.erase 0, ∑ d ∈ Φ, L (t, diag d) k * u d ^ k)
          (∑ d ∈ Φ, (L (t, diag d) 0 - (Hbar (diag d) : ℂ)))
    have t3 := norm_add_le (∑ d ∈ Φ, ((H (emb R d) : ℂ) - ∑ k ∈ Ks, L (t, diag d) k * u d ^ k))
          (∑ k ∈ Ks.erase 0, ∑ d ∈ Φ, L (t, diag d) k * u d ^ k)
    linarith
  rw [finsum_mem_eq_finite_toFinset_sum _ (Phi_fin n), hr]
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hfinal
  have hid : (∑ d ∈ Φ, H (emb R d)) / Φ.card - Psi H (type R n)
      = ((∑ d ∈ Φ, H (emb R d)) - Φ.card * Psi H (type R n)) / Φ.card := by
    field_simp
  rw [hid, abs_div, abs_of_pos hrpos, div_le_iff₀ hrpos]
  exact hfinal

/-! ## Steps 1, 2, 5 and Step 6 as separate statements -/

/-- The class of `v ∈ ℤ[i]` modulo `M` lies in `U_M⁺ = U_M · 𝒪^×`, where
`U_M = {w̄/w : w ∈ (𝒪/M)^×}` (Section 4 of the paper, before Definition `ds:def:typical`):
`v w ≡ ε w̄ (mod M)` for some `w` prime to `M` and some unit `ε`. -/
def InUplus (M : ℕ) (v : GaussianInt) : Prop :=
  ∃ w ε : GaussianInt, IsCoprime w (M : GaussianInt) ∧ IsUnit ε ∧
    (M : GaussianInt) ∣ v * w - ε * star w

/-- Representatives `a + bi`, `0 ≤ a, b < M`, of the classes of `U_M⁺`. -/
def Vrep (M : ℕ) : Finset GaussianInt :=
  ((Finset.range M ×ˢ Finset.range M).image
    (fun ab : ℕ × ℕ => (⟨(ab.1 : ℤ), (ab.2 : ℤ)⟩ : GaussianInt))).filter (fun v => InUplus M v)

theorem Vrep_nonempty {M : ℕ} (hM : 1 ≤ M) : (Vrep M).Nonempty := by
  refine ⟨⟨((1 % M : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩, ?_⟩
  unfold Vrep
  rw [Finset.mem_filter, Finset.mem_image]
  refine ⟨⟨(1 % M, 0), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt _ hM),
    Finset.mem_range.mpr hM⟩, rfl⟩, 1, 1, isCoprime_one_left, isUnit_one, ?_⟩
  rcases Nat.lt_or_ge 1 M with h | h
  · rw [Nat.mod_eq_of_lt h]
    have : (⟨((1 : ℕ) : ℤ), ((0 : ℕ) : ℤ)⟩ : GaussianInt) = 1 := by
      ext <;> simp
    rw [this]; simp
  · have hM1 : M = 1 := le_antisymm h hM
    subst hM1
    simp

/-!
### A route to `FibreFiniteLevel` (not formalized)

All in `ℤ[i]`, without the group `Γ` and without the elements `ζ`:
1. *Peeling.* If `q ≡ 1 (mod 4)` is a prime with `q ∥ n` and `q = ϖ ϖ̄`, then
   `{z : N z = n} = ϖ {z : N z = n/q} ⊔ ϖ̄ {z : N z = n/q}` (`dvd_or_star_dvd` in `LocalGlobal.lean`). Peeling
   all the split primes `q_1, …, q_J ∤ M` that divide `n` exactly once gives `r(n) = 2^J r(n₀)` and
   `∑_{N z = n} F(z) = ∑_{N z' = n₀} ∑_{s ∈ {0,1}^J} F(z' w_s)`, `w_s = ∏_j (ϖ_j or ϖ̄_j)`.
2. *Characters.* For `F(z) = g(z mod M)(z/|z|)^k` expand `γ ↦ g(z' γ)` on `(𝒪/M)^×` in characters
   `χ` (coefficients of absolute value `≤ 1`); with `ψ(α) = χ(α)(α/|α|)^k` the inner sum is
   `(z'/|z'|)^k ∑_χ ĝ(χ) ∏_j (ψ(ϖ_j) + ψ(ϖ̄_j))`. Averaging `z'` over the units kills the `χ` with
   `ψ` not trivial on `𝒪^×`. For the others `(χ, k)` is itself the data of a Grössencharacter, and
   so is `ψ♯(α) = ψ(α) conj ψ(ᾱ) = χ(α) conj χ(ᾱ) (α/|α|)^{2k}` (this is the paper's `ψ_ξ`);
   `|ψ(ϖ) + ψ(ϖ̄)|² = 2 + 2 Re ψ♯(ϖ) ≤ 3` exactly when `q ∈ 𝒫_{ψ♯}`. Take for `Ξ` the nontrivial `ψ♯`
   with `|k| ≤ k₀`, and `k₁` with `|(𝒪/M)^×| (√3/2)^{k₁} ≤ δ/2`.
3. *The characters with `ψ♯` trivial.* If `k ≠ 0` there are none: for `α = 1 + iT`, `T = M(|k| + 1)`,
   `Im α^k ≡ kT (mod T³)` is not zero, so `ψ♯(α) = (α/ᾱ)^k ≠ 1`. If `k = 0`, then `χ(w) = χ(w̄)` for
   all `w` prime to `M` and `χ` is trivial on the units, so `χ(v) = 1` for `v ∈ U_M⁺`
   (`v w ≡ ε w̄`), and these terms cancel in `g(d) - g(v d)`.
-/

/-- **Steps 1, 2, 5 of the proof of `ds:prop:F`** (finite level, no `p`-adic measures): as
`FibreFourier`, but at the frequency zero the conclusion is that the distribution of `d mod M`,
`d ∈ Φ_n`, is almost invariant under multiplication by `U_M⁺`:
`|∑_{d ∈ Φ_n} g(d mod M) - ∑_{d ∈ Φ_n} g(v d mod M)| ≤ δ r(n)` for `v ∈ U_M⁺`, `|g| ≤ 1`.
(In Step 5, `∫ h_{ζ z₀'} dλ` is within `δ/2` of the Haar integral `∫_Γ h_{ζ z₀'} dγ`, which does not
change when `h` is translated by an element of `U_M⁺`.) -/
def FibreFiniteLevel : Prop :=
  ∀ (M k₀ : ℕ) (δ : ℝ), 1 ≤ M → 0 < δ →
    ∃ (Ξ : List ((GaussianInt → ℂ) × ℤ)) (k₁ : ℕ),
      (∀ ξ ∈ Ξ, IsGrossen M ξ.1 ξ.2 ∧ GrossenNontrivial M ξ.1 ξ.2) ∧
      ∀ n ∈ normSet gaussLattice, (∀ ξ ∈ Ξ, k₁ ≤ omegaStarP (Ppsi M ξ.1 ξ.2) n) →
        (∀ k : ℤ, k ≠ 0 → |k| ≤ k₀ → ∀ g : Ohat → ℂ, LevelC M g → (∀ y, ‖g y‖ ≤ 1) →
          ‖∑ᶠ d ∈ Phi gaussLattice n, g (diag d) * (d / (‖d‖ : ℂ)) ^ k‖ ≤ δ * r gaussLattice n) ∧
        (∀ v : GaussianInt, InUplus M v →
          ∀ g : Ohat → ℝ, (∀ y z : Ohat, g (y + M • z) = g y) → (∀ y, |g y| ≤ 1) →
          |∑ᶠ d ∈ Phi gaussLattice n, g (diag d)
            - ∑ᶠ d ∈ Phi gaussLattice n, g (diag (GaussianInt.toComplex v * d))|
            ≤ δ * r gaussLattice n)

/-- **Step 6 of the proof of `ds:prop:F`** (identification of the limit), as an exact identity for
every `n ∈ 𝒩`: the image of `∏_{p ∣ M} σ_{p,n}` in `𝒪/M` is the average over `d ∈ Φ_n` of the Haar
measures of the cosets `d U_M⁺`. (In the paper: `d = ζ z'`, the coset `d U_M⁺ = ζ z₀' U_M⁺` depends
only on `ζ`, and `ζ` is uniform on `𝒵` when `d` is uniform on `Φ_n`.) -/
def FibreHaarIdentity : Prop :=
  ∀ (M : ℕ), 1 ≤ M → ∀ n ∈ normSet gaussLattice,
    ∀ g : Ohat → ℝ, Continuous g → (∀ y z : Ohat, g (y + M • z) = g y) →
      ∫ y, g y ∂(sigmaFin (diagZ n))
        = (∑ v ∈ Vrep M, ∑ᶠ d ∈ Phi gaussLattice n, g (diag (GaussianInt.toComplex v * d)))
          / ((Vrep M).card * r gaussLattice n)

/-- The deterministic part from its two halves. -/
theorem fibreFourier_of (h1 : FibreFiniteLevel) (h6 : FibreHaarIdentity) : FibreFourier := by
  intro M k₀ δ hM hδ
  obtain ⟨Ξ, k₁, hΞ, hc⟩ := h1 M k₀ δ hM hδ
  refine ⟨Ξ, k₁, hΞ, fun n hn hω => ⟨(hc n hn hω).1, ?_⟩⟩
  intro g hgc hgl hgb
  have h2 := (hc n hn hω).2
  rw [h6 M hM n hn g hgc hgl]
  have hVpos : 0 < ((Vrep M).card : ℝ) := by
    exact_mod_cast Finset.card_pos.mpr (Vrep_nonempty hM)
  have hr : 0 < (r gaussLattice n : ℝ) := by exact_mod_cast r_pos' hn
  have hid : (∑ᶠ d ∈ Phi gaussLattice n, g (diag d)) / r gaussLattice n
      - (∑ v ∈ Vrep M, ∑ᶠ d ∈ Phi gaussLattice n, g (diag (GaussianInt.toComplex v * d)))
        / ((Vrep M).card * r gaussLattice n)
      = (∑ v ∈ Vrep M, (∑ᶠ d ∈ Phi gaussLattice n, g (diag d)
          - ∑ᶠ d ∈ Phi gaussLattice n, g (diag (GaussianInt.toComplex v * d))))
        / ((Vrep M).card * r gaussLattice n) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    field_simp
  rw [hid, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (Vrep M).card * r gaussLattice n),
    div_le_iff₀ (by positivity)]
  calc |∑ v ∈ Vrep M, (∑ᶠ d ∈ Phi gaussLattice n, g (diag d)
          - ∑ᶠ d ∈ Phi gaussLattice n, g (diag (GaussianInt.toComplex v * d)))|
      ≤ ∑ v ∈ Vrep M, |∑ᶠ d ∈ Phi gaussLattice n, g (diag d)
          - ∑ᶠ d ∈ Phi gaussLattice n, g (diag (GaussianInt.toComplex v * d))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _v ∈ Vrep M, δ * r gaussLattice n :=
        Finset.sum_le_sum fun v hv => h2 v (Finset.mem_filter.mp hv).2 g hgl hgb
    _ = δ * ((Vrep M).card * r gaussLattice n) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ## Proposition F -/

/-- Proposition F from Lemma `ds:lem:HR`, Step 3 and the deterministic part. -/
theorem propositionF_of_steps (hHR : HalberstamRichertLemma) (h3 : PxiDivergence)
    (hF : FibreFourier) : PropositionF :=
  have h := trig_of_fourier hHR h3 hF
  propositionF_of_trig h.1 h.2

/-- **Proposition `ds:prop:F`** from Hecke's theorem, the prime ideal theorem for `ℚ(i)`,
Lemma `ds:lem:HR`, and the part of the paper's proof that is not formalized here: Steps 1, 2, 5, 6
(`FibreFourier`). Steps 3, 4 and 7 are proved in this file. -/
theorem propositionF_of (hHecke : HeckeEquidistribution) (hPIT : GaussPrimeIdealTheorem)
    (hHR : HalberstamRichertLemma) (hSteps1256 : FibreFourier) :
    PropositionF :=
  propositionF_of_steps hHR (pxiDivergence_of_counting (pxiCounting_of_hecke hHecke hPIT))
    hSteps1256

/-- Proposition `ds:prop:F` with Lemma `ds:lem:HR` replaced by the classical statements from
which `ReductionProofs.lean` proves it. -/
theorem propositionF_of_classical (hHecke : HeckeEquidistribution)
    (hPIT : GaussPrimeIdealTheorem) (hHRI : HRProof.HalberstamRichertInequality)
    (hM : HRProof.MertensOneModFour) (hL : Classical.LandauTheorem)
    (hSteps1256 : FibreFourier) : PropositionF :=
  propositionF_of hHecke hPIT (HRProof.halberstamRichertLemma_of hHRI hM hL) hSteps1256

/-- Proposition `ds:prop:F` with the deterministic part split into Steps 1, 2, 5
(`FibreFiniteLevel`) and Step 6 (`FibreHaarIdentity`). -/
theorem propositionF_of_halves (hHecke : HeckeEquidistribution) (hPIT : GaussPrimeIdealTheorem)
    (hHR : HalberstamRichertLemma) (hSteps125 : FibreFiniteLevel) (hStep6 : FibreHaarIdentity) :
    PropositionF :=
  propositionF_of hHecke hPIT hHR (fibreFourier_of hSteps125 hStep6)

end

end ArithmeticRigidity.PartII.PropFProof

#print axioms ArithmeticRigidity.PartII.PropFProof.propositionF_of
#print axioms ArithmeticRigidity.PartII.PropFProof.propositionF_of_classical
#print axioms ArithmeticRigidity.PartII.PropFProof.propositionF_of_halves
