import ArithmeticRigidity.PartII.Reduction

/-!
# Part II: the classical theorems of analytic number theory that are used as hypotheses

Each `def … : Prop` below is the precise statement of a classical theorem that is **not** in
Mathlib (v4.37.1) and is **not proved here**. Nothing is asserted: a theorem of Part II that needs
one of them takes it as an explicit argument (as `thm_P_asymptotic_of_landau (hL : LandauTheorem) …`
in `LocalGlobal.lean`), so that no `axiom` and no
`sorry` is hidden behind these names. Each statement is a true, standard theorem, in the weakest
form that suffices for `LocalGlobal.lean`.

This file imports only Mathlib and `Reduction.lean` (for `gaussLattice`, `normSet`, `normCount`,
`cSq`), so that every file of Part II can import it.

| name | theorem | used for |
|---|---|---|
| `LandauTheorem` | Landau 1908: `𝒩(X) ∼ b X / √(log X)` | `ds:thm:P` |
| `PracharTheorem` | Prachar 1953: sums of two squares in reduced residue classes | `ds:thm:LG`(c) |
| `DelangeTauberianHalf` | Delange 1954, exponent `1/2` | `ds:lem:normsAP` (proof of Prachar) |
| `HeckeMertensRayClasses` | Hecke 1917/1920: Gaussian primes in ray classes, Mertens form | `ds:thm:LG`(b) |
| `LatticePointsInClasses` | Gauss: lattice points of a residue class in a disc | `ds:thm:P` |

Already in Mathlib and therefore not hypotheses: Dirichlet's theorem
(`Nat.setOf_prime_and_eq_mod_infinite`), the non-vanishing of Dirichlet `L`-functions on
`Re s ≥ 1` (`DirichletCharacter.LFunction_ne_zero_of_one_le_re`), the Wiener–Ikehara theorem and
the prime number theorem in the forms of `Mathlib/NumberTheory/LSeries/WienerIkehara.lean`,
`WeakPNT.lean`. Lemma `ds:lem:HR` of the paper (a consequence of the Halberstam–Richert
inequality) is `HalberstamRichertLemma` in `Reduction.lean`.
-/

namespace ArithmeticRigidity.PartII.Classical

open Filter

/-- **Landau's theorem** (E. Landau, *Über die Einteilung der positiven ganzen Zahlen in vier
Klassen …*, Arch. Math. Phys. 13 (1908); Hardy, *Ramanujan*, Lecture IV; Tenenbaum, *Introduction
to analytic and probabilistic number theory*, II.5 and II.7): the number `𝒩(X)` of integers
`1 ≤ n ≤ X` that are sums of two squares satisfies `𝒩(X) ∼ b X / √(log X)`, where `b = 0.7642…`
is the Landau–Ramanujan constant. Here `b = (π/4) c_□` (`cSq = (4/π) b`).

Hypothesis, not proved here. -/
def LandauTheorem : Prop :=
  Tendsto (fun X : ℝ => (normCount gaussLattice X : ℝ) * Real.sqrt (Real.log X) / X) atTop
    (nhds (Real.pi / 4 * cSq))

/-- **Prachar's theorem** (K. Prachar, *Über Zahlen der Form `a² + b²` in einer arithmetischen
Progression*, Math. Nachr. 10 (1953); see also H. Iwaniec, *The half dimensional sieve*, Acta
Arith. 29 (1976), Corollary 1): for `M ≥ 1` and `c` prime to `M`, the number of `n ≤ X` that are
sums of two squares and `≡ c (mod M)` is `(δ + o(1)) 𝒩(X)`, where `δ = 0` if `4 ∣ M` and
`c ≢ 1 (mod 4)`, and otherwise
`δ = (4, M) / ((2, M) M) · ∏_{p ∣ M, p ≡ 3 (4)} (1 + 1/p)`.
(The relative form: Prachar's constant is `δ b`.)

It follows from `DelangeTauberianHalf` and the non-vanishing of Dirichlet `L`-functions on
`Re s = 1` (in Mathlib); that deduction (the proof of Lemma `ds:lem:normsAP` of the paper for
classes prime to the modulus) is not formalized. Hypothesis, not proved here. -/
def PracharTheorem : Prop :=
  ∀ (M : ℕ) (c : ℤ), 0 < M → IsCoprime c (M : ℤ) →
    Tendsto (fun X : ℝ =>
        ({n : ℕ | n ∈ normSet gaussLattice ∧ (n : ℝ) ≤ X ∧ ((n : ℤ) : ZMod M) = (c : ZMod M)}.ncard : ℝ)
          / normCount gaussLattice X) atTop
      (nhds (if 4 ∣ M ∧ ¬ (4 : ℤ) ∣ c - 1 then 0 else
        (Nat.gcd 4 M : ℝ) / (Nat.gcd 2 M * M)
          * ∏ p ∈ M.primeFactors.filter (fun p => p % 4 = 3), (1 + 1 / (p : ℝ))))

/-- **Delange's Tauberian theorem** for the exponent `1/2` (H. Delange, *Généralisation du
théorème de Ikehara*, Ann. Sci. ENS 71 (1954), Théorème III; Tenenbaum, II.7, Theorem 7.28):
let `a n ≥ 0`, let the Dirichlet series `F(s) = ∑ a n n^{-s}` converge for `Re s > 1`, and
suppose `F(s) = (s - 1)^{-1/2} g(s) + h(s)` there, with `g`, `h` holomorphic at every point of the
closed half-plane `Re s ≥ 1` and `g(1) ≠ 0`. Then
`∑_{n ≤ x} a n ∼ g(1) / Γ(1/2) · x / √(log x)`, and `Γ(1/2) = √π`.

Hypothesis, not proved here. -/
def DelangeTauberianHalf : Prop :=
  ∀ (a : ℕ → ℝ) (g h : ℂ → ℂ), (∀ n, 0 ≤ a n) →
    (∀ s : ℂ, 1 < s.re → LSeriesSummable (fun n => (a n : ℂ)) s) →
    (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ g s) → (∀ s : ℂ, 1 ≤ s.re → AnalyticAt ℂ h s) →
    g 1 ≠ 0 →
    (∀ s : ℂ, 1 < s.re →
      LSeries (fun n => (a n : ℂ)) s = (s - 1) ^ (-(1 / 2) : ℂ) * g s + h s) →
    Tendsto (fun x : ℝ => (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n) * Real.sqrt (Real.log x) / x) atTop
      (nhds ((g 1).re / Real.sqrt Real.pi))

/-- **Hecke's prime ideal theorem in ray classes, for `ℚ(i)`, in Mertens' form** (E. Hecke,
*Über die L-Funktionen und den Dirichletschen Primzahlsatz für einen beliebigen Zahlkörper*,
Gött. Nachr. 1917; Landau, *Über Ideale und Primideale in Idealklassen*, Math. Z. 2 (1918);
Lang, *Algebraic Number Theory*, Ch. VIII §4 and Ch. XV; Narkiewicz, *Elementary and analytic
theory of algebraic numbers*, Ch. 7): the prime ideals of `ℤ[i]` prime to `m` are equidistributed
in the ray class group `(ℤ[i]/m)^× / ℤ[i]^×`, so `∑_{N𝔭 ≤ x, 𝔭 ∈ class} 1/N𝔭 = h⁻¹ log log x + O(1)`.

Stated for elements, and only as the lower bound that is used: for a unit `w = (w₁, w₂)` of
`ℤ[i]/m = (ℤ/m)²` (that is, `w₁² + w₂²` is a unit of `ℤ/m`),
`∑_{q ≤ x, q ≡ 1 (4) prime} #{(a, b) ∈ ℤ² : a² + b² = q, (a, b) ≡ w (mod m)} / q
  ≥ (4 / φ) log log x - C`, where `φ = |(ℤ[i]/m)^×|`. (Each prime ideal has `4` generators, and
the primes of degree two and the ramified prime contribute `O(1)`; for `m = 1` this is Mertens'
theorem for the primes `≡ 1 (mod 4)`.)

Hypothesis, not proved here. -/
def HeckeMertensRayClasses : Prop :=
  ∀ (m : ℕ) [NeZero m] (w : ZMod m × ZMod m), IsUnit (w.1 ^ 2 + w.2 ^ 2) →
    ∃ C : ℝ, ∀ x : ℝ, 3 ≤ x →
      4 / (((Finset.univ : Finset (ZMod m × ZMod m)).filter
          fun z => IsUnit (z.1 ^ 2 + z.2 ^ 2)).card : ℝ) * Real.log (Real.log x) - C
        ≤ ∑ q ∈ (Finset.range (⌊x⌋₊ + 1)).filter (fun q => q.Prime ∧ q % 4 = 1),
          ({z : ℤ × ℤ | z.1 ^ 2 + z.2 ^ 2 = (q : ℤ) ∧
              ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / q

/-- The lattice point count used in Theorem `ds:thm:P` (Gauss): the number of `(a, b) ∈ ℤ²` with
`a² + b² ≤ R²` in a fixed residue class modulo `m` is `π R² / m² + O_m(R)`; stated as the limit
of the quotient. Elementary (compare areas of unions of squares; Hardy–Wright, Theorem 339 for
`m = 1`), but not in Mathlib in this form.

Hypothesis, not proved here. -/
def LatticePointsInClasses : Prop :=
  ∀ (m : ℕ) [NeZero m] (w : ZMod m × ZMod m),
    Tendsto (fun R : ℝ =>
        ({z : ℤ × ℤ | ((z.1 : ℝ)) ^ 2 + (z.2 : ℝ) ^ 2 ≤ R ^ 2 ∧
            ((z.1 : ZMod m), (z.2 : ZMod m)) = w}.ncard : ℝ) / R ^ 2) atTop
      (nhds (Real.pi / (m : ℝ) ^ 2))

end ArithmeticRigidity.PartII.Classical
