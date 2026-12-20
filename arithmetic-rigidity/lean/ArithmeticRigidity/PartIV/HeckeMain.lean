import ArithmeticRigidity.PartIV.HeckeThick
import ArithmeticRigidity.PartIV.HeckePIT

/-!
# Part IV: the Hecke-type literature hypotheses, consolidated and audited

## Result

All Hecke-type (L) hypotheses of Part IV follow from ONE statement about a number field `k`,
`Hecke.HeckeMertens k` (file `HeckeStatement.lean`), in fact from its weaker form
`Hecke.HeckeMertensWeak k`:

* (i)  `∑_{N𝔓 ≤ y} 1/N𝔓 = log log y + O(1)`                         (Mertens for `k`);
* (ii) for a Grössencharacter `υ` mod `𝔪` (`EQ.IsGrossen`) that is not `N^{it}`
       (`EQ.IsNormPower`): `∑_{N𝔓 ≤ y, 𝔓 ∤ 𝔪} υ(𝔓)/N𝔓 = O(1)`      (`HeckeMertens`), or only
       `≤ ε log log y + C_ε` for every `ε > 0`                       (`HeckeMertensWeak`).

Proved here, with no further hypothesis (all `[propext, Classical.choice, Quot.sound]`):

* `Hecke.mertensK      : HeckeMertensWeak K.K → Mert.MertensK K`           (`HeckeSplit.lean`)
* `Hecke.splitMertens  : HeckeMertensWeak K.K → Sieve.SplitMertens K`          (`HeckeSplit.lean`)
* `Hecke.charMertens   : HeckeMertensWeak K.K → PFC.CharMertens K`         (`HeckeChar.lean`)
* `Hecke.thickChar     : HeckeMertensWeak K.K → PFC.ThickChar K`           (`HeckeChar.lean`)
* `Hecke.windowsExist  : HeckeMertensWeak K.K → Sieve.WindowsExist K`      (`HeckeWindow.lean`)
* `Hecke.heckeThick    : HeckeMertensWeak K.K → PFW.HeckeThick K 𝔞`        (`HeckeThick.lean`)
* `Hecke.HeckeMertens.weak : HeckeMertens k → HeckeMertensWeak k`          (`HeckeStatement.lean`)
* `Hecke.heckeMertensWeak_of_PIT : (i) → EQ.HeckePIT k → HeckeMertensWeak k` (`HeckePIT.lean`;
  partial summation), so that `EQ.HeckePIT` (stated in `EQClassical.lean`, until now unused)
  together with Mertens' theorem (i) is also enough.

In each case the character is shown to be a Grössencharacter in the sense of `EQ.IsGrossen` and
not a norm power:

* `charMertens`/`thickChar`: `𝔠 ↦ χ([τ𝔠/𝔠])`, `χ ≠ 1` on `𝒢^{(M)}`; modulus `(M)`, `ω_f = 1`,
  `ω_∞ = 1` (`isGrossen_wChar`, `not_normPower_wChar`).
* `windowsExist`: class group characters of `K`, modulus `(1)` (`isGrossen_clChar`,
  `not_normPower_clChar`); orthogonality gives the principal primes mass
  `(1/2h) log log y - C`, and the paired split primes inherit it.
* `heckeThick`: `ψ'(𝔠) = ψ(τ𝔠/𝔠)`; modulus `(M^{J+1})`, where `ξ_f` is trivial on the level-`J`
  congruence subgroup of `Γ_f` (`exists_level`, compactness); `ω_f(α) = ξ_f(κ_f(τα/α))`, well
  defined mod `M^{J+1}` by `kapP_congr`; `ω_∞(x) = ξ_∞(conj x / x)` (`omegaInf`). A finite-order
  character that is `N^{it}` on ideals prime to `𝔪` is trivial there
  (`eq_one_of_normPower_of_pow`; two coprime rational integers).

Nothing is left as (P). The only remaining (L) statement of this package is `HeckeMertens k`
(or `HeckeMertensWeak k`, or (i) + `EQ.HeckePIT k`).

## AUDIT of the (L) statements of Part IV

Verdicts: each statement below was read against the classical theorem; "faithful" means the
Lean statement is a correct statement of (or a direct consequence of) the cited theorem.

**New.**
* `Hecke.HeckeMertens k`. True. (i): Landau 1903 (Math. Ann. 56, prime ideal theorem with
  remainder); in this form M. Rosen, *A generalization of Mertens' theorem*, J. Ramanujan Math.
  Soc. 14 (1999) (theorem and lemma numbers not re-checked against the printed paper).
  (ii): Hecke 1918/1920 (Math. Z. 1, 357-376; 6, 11-51): `L(s,υ)` entire, non-vanishing on
  `Re s = 1`; the boundedness (indeed convergence) of `∑ υ(𝔓)/N𝔓` then follows from a zero-free
  region with the standard remainder (Landau 1918; Mitsui 1956, *Generalized prime number
  theorem*, Jap. J. Math. 26; Iwaniec-Kowalski Thm 5.13) by partial summation, or from the
  Newman/Ingham Tauberian theorem. DOUBT (the reason for `HeckeMertensWeak`): the bare
  `o(y/log y)` form `EQ.HeckePIT` gives only `o(log log y)`, not `O(1)`; every consumer here
  needs only the `ε log log y + C_ε` form, so all results are proved from `HeckeMertensWeak`,
  which does follow from `EQ.HeckePIT` (`heckeMertensWeak_of_PIT`).
  No uniformity in `υ`, `𝔪` is claimed (`C` depends on them). All sums are finite sums over
  `primesUpTo k y` (a `Finset`): no junk values. (ii) holds for all real `y` (empty sum for
  small `y`), (i) for `y ≥ 3`. Imprimitive characters are allowed by `IsGrossen`; harmless,
  since only finitely many primes are affected.

**`EQClassical.lean`.**
* `EQ.IsGrossen k 𝔪 υ`: faithful to Hecke's Grössencharacter mod `𝔪` on ideals prime to `𝔪`
  (`υ((α)) = ω_f(α) ω_∞(α)`, `ω_f` a `MulChar` of `𝓞/𝔪`, `ω_∞` a continuous unitary character
  of the mixed space units). `υ` is unconstrained on ideals not prime to `𝔪`, but every user
  restricts to `𝔓 ∤ 𝔪`. For `𝔪 = ⊤` the ring `𝓞/𝔪` is trivial and `ω_f = 1`: fine.
* `EQ.HeckeL` (entire, no zero on `Re s = 1`): true, Hecke 1918/1920 (Tate 1950). The `tsum`
  in the series is only used for `Re s > 1`, where it converges absolutely: no junk. Stated for
  possibly imprimitive `υ`; the extra Euler factors vanish only on `Re s = 0`. Unused so far.
* `EQ.HeckeZeta`: true, Hecke 1917 (Landau 1903 suffices for `Re s ≥ 1`). Unused so far.
* `EQ.HeckePIT`: true; Landau 1903 (PIT), Hecke 1920 with Landau's Tauberian argument for
  characters. `Nat.card`/`finsum` are over finite sets (`finite_primes_le`): no junk. Now used
  by `heckeMertensWeak_of_PIT`.
* `EQ.Delange`: faithful; H. Delange, Ann. Sci. ENS 71 (1954), Théorème III (see Tenenbaum,
  II.7 Thm 15). The term `n = 0` is harmless.
* `HasseNormTheorem`: true; Hasse 1931 (cyclic extensions); for quadratic `K/F` it is
  Hasse-Minkowski for `x² + N(δ)y² = a z²`. `IsLocalNorm` depends on the choice of `δ` only
  through `N(δ)` up to squares of `F`: fine.
* `LocalSymbols`: true (local class field theory of quadratic extensions; Serre, *Local
  Fields*, Ch. V, XIV). RESIDUAL DOUBT: it depends on `IsRamPrime` being the correct notion at
  dyadic primes; I did not re-derive that definition.
* `SymbolProductFormula`: true (Hilbert reciprocity / Artin product formula, Hecke 1923,
  Hasse); finiteness of the set is part of the statement, so `ncard` is not junk.
* `WeakApproximation`, `CharacterExtension` (Pontryagin; Hewitt-Ross 24.12; quantifies over
  `Type`, universe 0, enough for the uses), `CharactersDense` (Peter-Weyl /
  Stone-Weierstrass): true and faithful.

**Others (now theorems under `HeckeMertensWeak K.K`).**
* `Mert.MertensK K`, `PFC.CharMertens K`, `PFC.ThickChar K` (constant `1/7 < 1/6`),
  `Sieve.WindowsExist K` (the `Window` structure is satisfiable and its mass tends to
  infinity), `PFW.HeckeThick K 𝔞`: true, and not vacuous; quantifier order is "constant after
  the character", as in the literature.

## ISSUES

1. `O(1)` versus `o(log log y)`: see the doubt under `HeckeMertens`. `EQ.HeckePIT` (the form
   `o(y/log y)` quoted in Section `nc:sub:cited`) does not by itself give
   `∑ υ(𝔓)/N𝔓 = O(1)`; if the paper states `O(1)` anywhere (I did not re-read the paper for
   this), it should cite the remainder form of the prime ideal theorem. The proofs need only
   `o(log log y)`.
2. `PFW.HeckeThick`: `Γ_f` is not reduced mod `M`, so the conductor of `ψ'` is a power of `M`
   depending on `ξ` (as ISSUE 1 of `PFWGroup.lean` says); proved here with `M^{J+1}`.
3. `PFXKappa.lean` (another worker) derives `ThickChar` from `HeckeThick`; with this package
   both come from `HeckeMertensWeak K.K` directly.
-/

open NumberField IsDedekindDomain
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace Hecke

open PartIII Sieve PFC

attribute [local instance] numberField_K numberField_F

/-- Everything the Hecke-type hypotheses of Part IV assert about `K`, in one structure. -/
structure Consequences (K : CField) : Prop where
  mertensK : Mert.MertensK K
  splitMertens : SplitMertens K
  charMertens : PFC.CharMertens K
  thickChar : PFC.ThickChar K
  windowsExist : Sieve.WindowsExist K
  heckeThick : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, PFW.HeckeThick K 𝔞

/-- All Hecke-type (L) hypotheses of Part IV from the weak Hecke-Mertens statement. -/
theorem consequences_of_weak (K : CField) (h : HeckeMertensWeak K.K) : Consequences K :=
  ⟨mertensK K h, splitMertens K h, charMertens K h, thickChar K h, windowsExist K h,
    fun 𝔞 => heckeThick K 𝔞 h⟩

/-- All Hecke-type (L) hypotheses of Part IV from the single literature statement
`HeckeMertens K.K` (Landau 1903; Hecke 1918/1920). -/
theorem consequences (K : CField) (h : HeckeMertens K.K) : Consequences K :=
  consequences_of_weak K h.weak

/-- The same from Mertens' theorem for `K` and the prime ideal theorem for Grössencharacters
(`EQ.HeckePIT`). -/
theorem consequences_of_PIT (K : CField)
    (hM : ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
      |∑ 𝔓 ∈ primesUpTo K.K y, 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ) - Real.log (Real.log y)| ≤ C)
    (hP : EQ.HeckePIT K.K) : Consequences K :=
  consequences_of_weak K (heckeMertensWeak_of_PIT K.K hM hP)

end Hecke
end PartIV
end ArithmeticRigidity
