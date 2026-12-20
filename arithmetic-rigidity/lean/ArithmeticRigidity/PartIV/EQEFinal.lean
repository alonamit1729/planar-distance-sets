/-
# Part IV, Section `nc:sec:EQ`: the Dirichlet-series layer for general `K` (package `EQE`)

Assembly of the package `EQE*`. Everything here is proved from the cited theorems
(`EQ.EQLiterature`): (D) Delange and (H) Hecke. No (P) hypothesis remains for Step 2 of Theorem
`nc:thm:EQ` or for Lemma `nc:lem:dirichlet`.

## Main results

* `d1Form : HeckeZeta K.K → EQI.D1Form K` (`EQED1.lean`);
* `primeSum : HeckeL K.K → HeckeZeta K.K → ∀ γ, EQI.PrimeSum K γ` (`EQEPrimeSum.lean`);
* `integralB : EQLiterature K → EQS.IntegralB K`, `step2 : EQ.Step2 K 𝔞` (this file);
* `lemDirichlet : Delange → HeckeL K.F → HeckeZeta K.F → HeckeZeta K.K → EQO.LemDirichlet K`
  (`EQEDir.lean`), with parts `dirichletA` (a), `dirichletB` (b), `count_ideals` and `hecke_small`
  (c).

## Files

General lemmas (any number field `k`, or pure analysis):

* `EQEEuler.lean`: the Euler product over the ideals of a number field in sieve form
  (`euler_abstract`, `ideal_euler`), non-vanishing (`ideal_euler_ne_zero`) and the exponential
  form `∑ F = exp(-∑_𝔭 log(1 - a_𝔭))` (`ideal_euler_exp`); any exponents `m 𝔭 ≠ 0`.
* `EQELog.lean`: `log_extend`: a function `Λ` holomorphic on `Re s > 1` with `exp Λ = Φ`, where `Φ`
  is analytic and non-zero at the points of `Re s = 1`, extends analytically to `Re s ≥ 1`
  (`import Mathlib` only).
* `EQEAn.lean`: `hecke_euler` (Euler product of `∑ υ(I) N I^{-s}` for a completely multiplicative
  `υ` with `‖υ‖ ≤ 1`), `hecke_ne_zero` (non-vanishing on `Re s > 1`), `heckeLog`,
  `dedekindZeta_eq_exp`.
* `EQETaub.lean`: (D) for sums over ideals (`delange_ideals`), and `small_of_delange`: twisted
  sums are `o(y (log y)^{ϖ-1})` when the twists by `υ` and `conj υ` are analytic near `Re s ≥ 1`.
* `EQEDirC.lean`: `count_ideals`, `isGrossen_conj`, `isNormPower_of_conj`, `hecke_small`.

For `K/F`:

* `EQEPrimes.lean`: regrouping the primes of `K` by the primes of `F` below them (`tsum_primeK`,
  `fibre_sum`), inert primes (`IsInert`, `sq_le_absNorm_of_inert`), the Euler structure of the
  set `S` (`pow_mul_mem_SNorm_iff`).
* `EQED1.lean`: `D1_eq_exp`, `two_d1Log`, `d1Form`.
* `EQEChar.lean`: the characters of `𝒢` as Grössencharacters mod `(1)` of `K`
  (`isGrossen_ups`, `not_isNormPower_ups`) and `charSum`.
* `EQEPrimeSum.lean`: `classSum`, `primeSum`.
* `EQEConst.lean`: exact norms (`absNorm_map`, `absNorm_Pov`), `stableEquiv`,
  `exp_hD_one : exp(h(1)) = E`, and `d1Value`: `g₁(1) = √(ρ_K E)`.
* `EQESa.lean`: the structure of `S_a` (`mem_Sa_mul`, `Pa_dvd_of_mem`, `Pa_mem_iff`), the Euler
  product over the ideals of `S` prime to `V` (`sa_euler`), `sa_series`.
* `EQEDirA.lean`: `inert_iff`, `sa_one`, `cFac_one` (`E_a(1) = d_a`), `dirichletA`.
* `EQEDirB.lean`: `twist_analytic`, `chiF_prime`, `dirichletB`.
* `EQEDir.lean`: `lemDirichlet`.
* `EQEFinal.lean` (this file): `integralB`, `step2`.

## Remaining hypotheses

* (L) `EQ.EQLiterature K`, of which this package uses `delange`, `heckeF`, `zetaF`, `heckeK`,
  `zetaK` only (Step 2: `delange`, `heckeK`, `zetaK`; Lemma `nc:lem:dirichlet`: `delange`,
  `heckeF`, `zetaF`, `zetaK`).
* (P) none for `EQI.D1Form`, `EQI.PrimeSum`, `EQS.IntegralB`, `EQ.Step2`, `EQO.LemDirichlet`.
* Not done here: `EQO.LemChar K` (still (P) in `EQOLemmas.lean`).

## ISSUES

1. `EQ.HeckeL`, `EQ.HeckeZeta` give non-vanishing only on the line `Re s = 1`. The paper's
   "holomorphic logarithm near `Re s ≥ 1`" also needs non-vanishing on `Re s > 1`; this is the
   Euler product, proved here (`hecke_ne_zero`, `dedekindZeta_eq_exp`), so the definitions are
   sufficient as they stand. The paper's simply connected set `Ω₀` is replaced by `log_extend`
   (local logarithms on discs centred on `Re s = 1`, glued by the identity theorem).
2. `EQI.PrimeSum K γ` carries no hypothesis `γ ≠ 1` and is true for `γ = 1` as well (the two
   classes `γ`, `γ⁻¹` then coincide and the factor `2/|𝒢|` is right because `γ_𝔓̄ = γ_𝔓⁻¹`
   pairs the two primes above a split prime). It is proved here for every `γ`.
3. `EQI.D1Form K` needs only `HeckeZeta K.K`; the fields `heckeF`, `zetaF` of `EQLiterature` are not
   used for Step 2.
4. In `not_isNormPower_ups` the paper's "a non-trivial character of a finite group is not a power
   of the norm" is proved through `n^{itd} = 1` for all integers `n` (`d = [K:ℚ]`), which forces
   `t = 0`; the statement `IsNormPower` quantifies over all ideals prime to `𝔣`, so principal
   ideals `(n)` suffice.
5. Lemma `nc:lem:dirichlet`(a): the paper writes `𝒟₁² = ζ_F L(·, χ) ℋ₁` and
   `g₁(1) = √(ρ_F L(1, χ) E)`. Here `𝒟₁² = ζ_K e^h` is used directly (`two_d1Log`), and
   `PartIII.LOneChi K` is by definition `ρ_K/ρ_F`, so `b_K = √(ρ_K E/π)` (`bK_eq`). The identity
   `ζ_K = ζ_F L(·, χ)` (class field theory) is never needed. `E` is `PartIII.eulerE` (a product over
   the conjugation-stable primes of `K`); `exp_hD_one` identifies it through the exact norms
   `N𝔓 = N𝔭²` (inert), `N𝔓 = N𝔭` (ramified), proved in `absNorm_Pov`.
6. Lemma `nc:lem:dirichlet`(b): the hypotheses `V ⊆ Σ₁`, `V ⊆ Σ₂`, `Ram ⊆ Σ₂` of
   `EQO.LemDirichlet` are not used. `EQO.chiF` has the value `1` at the ramified primes, so the
   Euler factors of `L(s, υ)` and `L(s, υχ)` at a ramified prime outside the conductors agree with
   those of the left side, and the factors at `V` are split off before the comparison. Only the
   values of `χ` at the primes enter (`chiF_prime`); `χ` real gives the hypotheses for `conj υ`.
   The remainder `ℋ` is shown holomorphic on `Re s > 3/4` (the paper: `Re s > 1/2`), which
   suffices.
7. (D) as quoted needs `a_n ≥ 0` and `g(1) ≠ 0`. For the `o`-statements it is applied to
   `1 + Re υ` and `1 + Im υ` (as in the paper), which needs the continuation for `conj υ` too
   (`isGrossen_conj`, `isNormPower_of_conj`); the case `d_a = 0` (`S_a = ∅`) is separate.
8. `EQO.dLoc` and `EQO.chiF` speak of primes that are "neither split nor ramified"
   (`IsSplitPrime`, `IsRamPrime`); the set `S` (`EQI.SNorm_eq_SPaper`) of primes `𝔭` with `𝔭𝒪_K`
   prime. `inert_iff` proves that the two notions agree.
-/
import ArithmeticRigidity.PartIV.EQED1
import ArithmeticRigidity.PartIV.EQEPrimeSum
import ArithmeticRigidity.PartIV.EQELog
import ArithmeticRigidity.PartIV.EQEDir

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

variable (K : CField)

/-- **Lemma `nc:lem:integral`(b)** from the cited theorems (D), (H) for `K`. -/
theorem integralB (hL : EQLiterature K) : IntegralB K :=
  EQI.integralB_of_primeSum K hL.delange (d1Form K hL.zetaK)
    (fun γ _ => primeSum K hL.heckeK hL.zetaK γ)

/-- **Step 2 of the proof of Theorem `nc:thm:EQ`**, from the cited theorems only. -/
theorem step2 (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K) : EQ.Step2 K 𝔞 :=
  EQI.step2_of_primeSum K 𝔞 (fun hL => d1Form K hL.zetaK)
    (fun hL γ _ => primeSum K hL.heckeK hL.zetaK γ)

end
end EQE
end PartIV
end ArithmeticRigidity
