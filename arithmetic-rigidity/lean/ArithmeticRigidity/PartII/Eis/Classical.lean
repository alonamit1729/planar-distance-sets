import ArithmeticRigidity.PartII.Eis.NormSet
import ArithmeticRigidity.PartII.Classical

/-!
# Part II for `ℤ[ω]`: the classical theorems used as hypotheses

The analogues for `𝒪 = ℤ[ω]` of the statements of `PartII/Classical.lean` (which are for `ℤ[i]`).
Each `def … : Prop` is the statement of a classical theorem that is not in Mathlib and is **not
proved here**; nothing is asserted. `Classical.DelangeTauberianHalf` does not mention the ring and
is used as it is.

| name | theorem | `ℤ[i]` analogue |
|---|---|---|
| `LandauTheorem` | `𝒩(X) ∼ b_ω X/√(log X)` for the Loeschian numbers `a² - ab + b²` | `Classical.LandauTheorem` |
| `PracharTheorem` | Loeschian numbers in reduced residue classes | `Classical.PracharTheorem` |
| `HeckeMertensRayClasses` | Eisenstein primes in ray classes, Mertens form | `Classical.HeckeMertensRayClasses` |
| `LatticePointsInClasses` | points of a class of the triangular lattice in a disc | `Classical.LatticePointsInClasses` |
| `HalberstamRichertLemma` | Lemma `ds:lem:HR` for `ℤ[ω]` | `HalberstamRichertLemma` (`Reduction.lean`) |

The statements were written by transposing the `ℤ[i]` statements with the changes of the paper's
Section `ds:sec:eis` (6 units, conductor `3`, inert primes `≡ 2 (mod 3)`, cell area `√3/2`); they
were not compared with the literature.
-/

namespace ArithmeticRigidity.PartII.Eis.Classical

open Filter

/-- The constant `b_{ℤ[ω]} = π c_△ / (2√3) = 0.6389…` of the Loeschian numbers
(paper, end of Section `ds:sec:eis`: `c_{ℤ[ω]} = 2√3 b_{ℤ[ω]} / π`). -/
noncomputable def bTri : ℝ := Real.pi / (2 * Real.sqrt 3) * cTri

/-- **Landau's theorem for `ℤ[ω]`**: the number `𝒩(X)` of integers `1 ≤ n ≤ X` of the form
`a² - ab + b²` satisfies `𝒩(X) ∼ b_ω X / √(log X)`, with `b_ω = π c_△/(2√3)`.

Hypothesis, not proved here. -/
def LandauTheorem : Prop :=
  Tendsto (fun X : ℝ => (normCount triLattice X : ℝ) * Real.sqrt (Real.log X) / X) atTop
    (nhds bTri)

/-- **Prachar's theorem for `ℤ[ω]`**: for `M ≥ 1` and `c` prime to `M`, the number of `n ≤ X` of
the form `a² - ab + b²` with `n ≡ c (mod M)` is `(δ + o(1)) 𝒩(X)`, where `δ = 0` if `3 ∣ M` and
`c ≢ 1 (mod 3)`, and otherwise
`δ = [3 ∣ M ? 2 : 1] / M · ∏_{p ∣ M, p ≡ 2 (3)} (1 + 1/p)`.
(The quadratic character of `ℚ(ω)` has conductor `3`; this is the formula of the proof of Lemma
`ds:lem:normsAP` of the paper for classes prime to the modulus.)

Hypothesis, not proved here. -/
def PracharTheorem : Prop :=
  ∀ (M : ℕ) (c : ℤ), 0 < M → IsCoprime c (M : ℤ) →
    Tendsto (fun X : ℝ =>
        ({n : ℕ | n ∈ normSet triLattice ∧ (n : ℝ) ≤ X ∧ ((n : ℤ) : ZMod M) = (c : ZMod M)}.ncard : ℝ)
          / normCount triLattice X) atTop
      (nhds (if 3 ∣ M ∧ ¬ (3 : ℤ) ∣ c - 1 then 0 else
        (if 3 ∣ M then 2 else 1 : ℝ) / M
          * ∏ p ∈ M.primeFactors.filter (fun p => p % 3 = 2), (1 + 1 / (p : ℝ))))

/-- **Hecke's prime ideal theorem in ray classes, for `ℚ(ω)`, in Mertens' form**, as the lower
bound that is used: for a unit `w = (w₁, w₂)` of `ℤ[ω]/m = (ℤ/m)²` (that is,
`w₁² - w₁w₂ + w₂²` is a unit of `ℤ/m`),
`∑_{q ≤ x, q ≡ 1 (3) prime} #{(a, b) ∈ ℤ² : a² - ab + b² = q, (a, b) ≡ w (mod m)} / q
  ≥ (6 / φ) log log x - C`, where `φ = |(ℤ[ω]/m)^×|`. (Each prime ideal has `6` generators.)

Hypothesis, not proved here. -/
def HeckeMertensRayClasses : Prop :=
  ∀ (m : ℕ) [NeZero m] (w : ZMod m × ZMod m), IsUnit (w.1 ^ 2 - w.1 * w.2 + w.2 ^ 2) →
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      6 / (((Finset.univ : Finset (ZMod m × ZMod m)).filter
          fun z => IsUnit (z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2)).card : ℝ) * Real.log (Real.log x) - C
        ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ q % 3 = 1),
          ({z : ℤ × ℤ | z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2 = (q : ℤ) ∧
              ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / q

/-- The lattice point count used in Theorem `ds:thm:P` for `ℤ[ω]`: the number of `(a, b) ∈ ℤ²`
with `a² - ab + b² ≤ R²` in a fixed residue class modulo `m` is `(2π/√3) R² / m² + O_m(R)`
(the cell area of `ℤ[ω]` is `√3/2`); stated as the limit of the quotient.

Hypothesis, not proved here. -/
def LatticePointsInClasses : Prop :=
  ∀ (m : ℕ) [NeZero m] (w : ZMod m × ZMod m),
    Tendsto (fun R : ℝ =>
        ({z : ℤ × ℤ | ((z.1 : ℝ)) ^ 2 - z.1 * z.2 + (z.2 : ℝ) ^ 2 ≤ R ^ 2 ∧
            ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / R ^ 2) atTop
      (nhds (2 * Real.pi / Real.sqrt 3 / (m : ℝ) ^ 2))

open _root_.Classical in
/-- Statement of Lemma `ds:lem:HR` for `𝒪 = ℤ[ω]`: `𝒫` a set of split primes (`p ≡ 1 mod 3`),
`0 ≤ y ≤ 2`, `X ≥ 2` (paper, Section `ds:sec:eis`: "Lemma `ds:lem:HR` holds with the Euler factor
`(1 - 1/3)⁻¹` at `p = 3`"; the factor is absorbed in `C₁`). Not proved here. -/
def HalberstamRichertLemma : Prop :=
  ∃ C₁ : ℝ, ∀ (P : Set ℕ) (y X : ℝ), (∀ p ∈ P, p.Prime ∧ p % 3 = 1) → 0 ≤ y → y ≤ 2 → 2 ≤ X →
    (∑ n ∈ normsUpTo triLattice X, y ^ omegaP P n
        ≤ C₁ * normCount triLattice X *
          ∏ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p ∈ P), (1 - (1 - y) / p)) ∧
    (∑ n ∈ normsUpTo triLattice X, (2 : ℝ)⁻¹ ^ omegaStarP P n
        ≤ C₁ * normCount triLattice X *
          ∏ p ∈ (Finset.range (⌊X⌋₊ + 1)).filter (fun p => p ∈ P),
            (1 - 1 / (2 * (p : ℝ)) + 1 / (2 * (p : ℝ) ^ 2)))

end ArithmeticRigidity.PartII.Eis.Classical
