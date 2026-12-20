/-
# Part IV, Section `nc:sec:EQ`, "Integrality": Lemma `nc:lem:integral`(b) (package `EQI`)

Paper: `hexagon/part4.tex`, lines 1166 to 1225 (Lemma `nc:lem:integral`(b) and its proof), with
`nc:sub:cited` ((D), (H)) and the proof of Lemma `nc:lem:dirichlet`(a) (`𝒟₁`).

## Files (`ArithmeticRigidity/PartIV/EQI*.lean`, namespace `PartIV.EQI`)

* `EQIRankin.lean`: the coefficients `coeff γ z n = ∑_{𝔪 ∈ S, N𝔪 = n} z^{𝗉_γ(𝔪)}`; Rankin's trick
  (`rankin`); from an asymptotic formula to a bound for all `y ≥ 1` (`bound_of_tendsto`); the
  exponents (`kappaG`, `varpi`, `varpi_pos`, `varpi_half_le`); absolute convergence
  (`coeff_summable`); and the Tauberian step `integralB_of_genSeries : Delange → (∀ γ ≠ 1,
  GenSeries K γ (1/2) (varpi K γ (1/2))) → IntegralB K`.
* `EQIChain.lean`: `𝒬_γ` (`Qset`), `𝒟₁` (`D1`), the product over `𝒬_γ` (`QProd`); the statements
  `EulerFactor`, `D1Form`, `QProdForm`; the exponent bookkeeping `genSeries_of`.
* `EQISum.lean`: `∑_I N(I)^{-x} < ∞` for `x > 1` over the ideals of a number field
  (`summable_absNorm_rpow`); the statement `PrimeSum`; `qProdForm_of_primeSum : PrimeSum K γ →
  QProdForm K γ z` for `0 ≤ z ≤ 1` (logarithm of the product, the remainder
  `∑_𝔭 (log(1 - c N𝔭^{-s}) + c N𝔭^{-s})` is holomorphic in `Re s > 3/4`).
* `EQIEuler.lean`: **the Euler product** `eulerFactor : EulerFactor K γ z` for `0 ≤ z ≤ 1`, proved
  (no hypotheses), with the facts on `S` it needs: `S` is closed under products, contains the
  split primes, and `𝔭𝔪 ∈ S ⇒ 𝔪 ∈ S` for split `𝔭` (`𝔭𝒪_K = 𝔓·τ𝔓`, `map_of_split`).
* `EQISPaper.lean`: **`SNorm K` is the set `S` of the paper** (`SNorm_eq_SPaper`): even valuation
  at every inert prime (`𝔭` inert: `𝔭𝒪_K` is prime).
* `EQINormLC.lean`: **`EQS.NormLocallyConstant K 𝔞`** proved (`normLocallyConstant`), with
  `N₀ = L + 3` (the Hensel argument of `EQSRange.lean` with the level made explicit).
* `EQIFinal.lean` (this file): the assembly.

## Main results (axioms `propext`, `Classical.choice`, `Quot.sound`)

* `integralB_of_primeSum : Delange → D1Form K → (∀ γ ≠ 1, PrimeSum K γ) → IntegralB K`.
* `integralB_of_literature : (EQLiterature K → D1Form K) → (EQLiterature K → ∀ γ ≠ 1,
  PrimeSum K γ) → EQLiterature K → IntegralB K`, and `step2_of_primeSum` (`EQ.Step2 K 𝔞`).
* `eulerFactor`, `qProdForm_of_primeSum`, `genSeries_of`, `integralB_of_genSeries`, `rankin`.
* `normLocallyConstant : EQS.NormLocallyConstant K 𝔞`.
* `SNorm_eq_SPaper : SNorm K = SPaper K`.

## What remains

(L) used: only `EQLiterature.delange` (D) in the proved part.

(P) `D1Form K`: `𝒟₁(s) = ∑_{𝔪 ∈ S} N𝔪^{-s} = (s-1)^{-1/2} g₁(s)`, `g₁` holomorphic near `Re s ≥ 1`,
`g₁(1) ≠ 0` (proof of Lemma `nc:lem:dirichlet`(a)). Route: `𝒟₁² = ζ_K · ℋ` with
`ℋ = ∏_{ram} (1 - N𝔭^{-s})^{-1} ∏_{inert} (1 - N𝔭^{-2s})^{-1}` holomorphic without zeros in
`Re s > 1/2` (Euler products; `SNorm_eq_SPaper` gives the Euler product of `𝒟₁`), then
`HeckeZeta K.K` and a holomorphic square root near `Re s ≥ 1`. (The paper writes
`ζ_K = ζ_F L(·, χ)` and uses (H) for both; `HeckeZeta K.K` alone suffices.)

(P) `PrimeSum K γ` (`γ ≠ 1`): `∑_{𝔭 ∈ 𝒬_γ} N𝔭^{-s} = κ_γ log(1/(s-1)) + H(s)`, `H` holomorphic near
`Re s ≥ 1`. Route (the paper's): for a character `ψ` of `𝒢`, `ψ ∘ φ` is a character of `Cl_K`,
hence a Grössencharacter of `K` modulo `(1)` (`IsGrossen K.K ⊤`, with `ω_f = 1`, `ω_∞ = 1`), not
of the form `N^{it}` unless `ψ = 1`; `log L(s, ψ∘φ) = ∑_𝔓 ψ(γ_𝔓) N𝔓^{-s} +` holomorphic in
`Re s > 1/2`; `HeckeL K.K` (`ψ ≠ 1`) and `HeckeZeta K.K` (`ψ = 1`); orthogonality on `𝒢`; and the
primes of `K` with `γ_𝔓 ∈ {γ, γ⁻¹}` are the two primes above the `𝔭 ∈ 𝒬_γ`, of norm `N𝔭`
(a `τ`-stable prime has `γ_𝔓 = 1 ≠ γ`).

Both need, besides the cited theorems: Euler products over the ideals of a number field (not in
Mathlib), and a holomorphic logarithm of a function without zeros on a neighbourhood of the
closed half-plane `Re s ≥ 1` (local branches on discs centred on `Re s = 1`, glued by the
identity theorem).

## ISSUES

1. **The cited theorems, as formalized in `EQClassical.lean`.** `Delange`, `HeckeL`, `HeckeZeta`
   were compared with the classical statements (not with a printed source).
   (a) `Delange` is Delange's theorem (1954) for real `ϖ > 0` with `g`, `h` holomorphic on
   (a neighbourhood of every point of) `Re s ≥ 1` and `g(1) ≠ 0`; no integrality of `ϖ` is assumed,
   as needed (`ϖ = 1/2 - κ_γ/2 ∈ [1/4, 1/2)` here). `(s-1)^{-ϖ}` is the principal branch, correct
   for `Re s > 1`. The limit `Re g(1)/Γ(ϖ)` is right (`g(1)` is real and positive when
   `a_n ≥ 0`). The sum is over `1 ≤ n ≤ y` and `LSeries` ignores `a_0`. Faithful and true.
   (b) `HeckeL k`: for a Grössencharacter modulo `𝔪` not of the form `N^{it}` on the ideals prime
   to `𝔪`, the series over the ideals prime to `𝔪` continues to an entire function without zeros
   on `Re s = 1`. True also for imprimitive characters (finitely many Euler factors
   `1 - υ(𝔭)N𝔭^{-s}` are removed, entire and without zeros on `Re s = 1`). `IsGrossen` asks for
   `υ((α)) = ω_f(α) ω_∞(α)` for integers `α` prime to `𝔪` only; that is equivalent to the usual
   definition. For `𝔪 = (1)` the quotient ring is trivial and `ω_f = 1`. Faithful and true.
   (c) `HeckeZeta k`: `ζ_k(s) = ρ_k/(s-1) + g(s)`, `g` entire, no zero on `Re s = 1`, `s ≠ 1`.
   True.
   (d) Strength. No uniformity is needed: `z = 1/2`, `γ`, `n` are fixed and the constant may
   depend on them. Non-vanishing on `Re s = 1` is in both fields. **Not in the fields:**
   non-vanishing of `ζ_k` and `L(s, υ)` for `Re s > 1`. The deduction needs `log ζ_K`, `log L` and
   `√((s-1)𝒟₁²)` on a neighbourhood of `Re s ≥ 1`, hence no zeros in `Re s > 1` either. This is
   elementary (absolutely convergent Euler product) but is not a consequence of the fields as
   stated and must be proved (or added: "no zero in `Re s ≥ 1`"); it is part of (P) `D1Form`,
   `PrimeSum` here. With this, the fields `delange`, `heckeK`, `zetaK` suffice for Lemma
   `nc:lem:integral`(b); `heckeF`, `zetaF` are not needed for it.
2. Paper, proof of Lemma `nc:lem:integral`(b): correct. Points of wording:
   (a) (D) as quoted needs `g(1) ≠ 0`; the proof does not say it. It holds
   (`g = g₁ · exp(…)`, `g₁(1) ≠ 0`), and is part of `D1Form`, `QProdForm`, `GenSeries`.
   (b) "primes of `K` not above split primes contribute a function holomorphic in `Re s > 1/2`":
   for `γ ≠ 1` there are none among the primes with `γ_𝔓 ∈ {γ, γ⁻¹}` (a `τ`-stable prime has
   `γ_𝔓 = 1`), so the sentence is not needed.
   (c) `ϖ > 0` uses `κ_γ ≤ 1/2`, that is `|𝒢| ≥ 2`, which holds because `γ ≠ 1` (`kappaG_le`).
   (d) The Euler product is proved here without Euler products: `z^{𝗉_γ(𝔪)} =
   ∑_{T ⊆ 𝒬_γ, 𝔡_T ∣ 𝔪} (z-1)^{|T|}`, `𝔡_T = ∏_{𝔭 ∈ T} 𝔭`, and `{𝔪 ∈ S : 𝔡_T ∣ 𝔪} = 𝔡_T · S`;
   the double series converges absolutely for `Re s > 1`.
3. The task description called the density statement "`nc:lem:G0`(b)"; in the paper Lemma
   `nc:lem:G0`(b) is about the discontinuities of `G_{h₀}`. The density of `𝒬_γ` is inside the
   proof of Lemma `nc:lem:integral`(b) (here `PrimeSum`).
4. Lean, `SNorm` (ISSUE 7 of `EQSIdeal.lean`): the equivalence with the paper's definition is now
   proved (`SNorm_eq_SPaper`), with "inert" in the standard sense (`𝔭𝒪_K` prime). The equivalence
   of that with `kindOf K 𝔭 = .inert` (`Setting.lean`: not split and `τ` not trivial on `𝒪_K/𝔓`)
   is not formalized here.
5. Lean, `EQS.NormLocallyConstant` (a (P) hypothesis of `EQSMeasure.lean`, used in
   `cellMeasure`): proved (`normLocallyConstant`), `N₀ = L + 3` for every `M`. For `𝔞 = 0` the
   statement is vacuous (`NonTail` fails at `ν₀ = 0` when a prime divides `M`).
-/
import ArithmeticRigidity.PartIV.EQIEuler
import ArithmeticRigidity.PartIV.EQINormLC

open MeasureTheory Filter Topology NumberField
open scoped Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQI

open PartIII EQ EQS

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- The form `(s-1)^{-ϖ} g(s)` of the generating series, for `0 ≤ z ≤ 1`, from the two analytic
inputs. -/
theorem genSeries_of_primeSum (γ : Ggrp K) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) (h2 : D1Form K)
    (h3 : PrimeSum K γ) : GenSeries K γ z (varpi K γ z) :=
  genSeries_of K γ z (eulerFactor K γ hz hz1) h2 (qProdForm_of_primeSum K γ hz hz1 h3).1

/-- **Lemma `nc:lem:integral`(b)** from Delange's theorem (D) and the two analytic inputs
`D1Form` (for `𝒟₁`) and `PrimeSum` (the density of `𝒬_γ`, in logarithmic form). -/
theorem integralB_of_primeSum (hD : Delange) (h2 : D1Form K)
    (h3 : ∀ γ : Ggrp K, γ ≠ 1 → PrimeSum K γ) : IntegralB K :=
  integralB_of_genSeries K hD fun γ hγ =>
    genSeries_of_primeSum K γ (by norm_num) (by norm_num) h2 (h3 γ hγ)

/-- **Lemma `nc:lem:integral`(b)** from the cited theorems, in the form consumed by
`EQS.step2_of`. -/
theorem integralB_of_literature (h2 : EQLiterature K → D1Form K)
    (h3 : EQLiterature K → ∀ γ : Ggrp K, γ ≠ 1 → PrimeSum K γ) :
    EQLiterature K → IntegralB K :=
  fun hL => integralB_of_primeSum K hL.delange (h2 hL) (h3 hL)

/-- Step 2 of the proof of Theorem `nc:thm:EQ` from the cited theorems and the two analytic
inputs. -/
theorem step2_of_primeSum (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)
    (h2 : EQLiterature K → D1Form K)
    (h3 : EQLiterature K → ∀ γ : Ggrp K, γ ≠ 1 → PrimeSum K γ) : EQ.Step2 K 𝔞 :=
  step2_of K 𝔞 (integralB_of_literature K h2 h3)

end
end EQI
end PartIV
end ArithmeticRigidity
