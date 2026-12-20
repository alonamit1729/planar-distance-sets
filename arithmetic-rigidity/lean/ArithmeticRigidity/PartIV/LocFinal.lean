/-
# Part IV, local theory at the finite places: summary and consequences for the `Fib` package

Paper: `hexagon/part3.tex`, Lemma `cm:lem:local`(d), (e), Lemma `cm:lem:fibreprops`(a), (c);
`part4.tex`, Section `nc:sub:fibre`, Lemma `nc:lem:fibreprops`(a), (c), Proposition `nc:prop:N`.

The four local hypotheses (P) of the round-ten `Fib` package are proved in the `Loc` files, for
every `K : CField` and every fractional ideal `𝔞` (also `𝔞 = 0`), with the objects of
`SettingAdelic.lean` unchanged:

| hypothesis | proved in | name |
|---|---|---|
| `FibN.RegularAE K 𝔞` | `LocRegular.lean` | `Loc.regularAE` |
| `FibP.NormSetOpen K 𝔞` | `LocRegular.lean` | `Loc.normSetOpen` |
| `FibM.FibrePropsAFin K 𝔞` | `LocOrbit.lean` | `Loc.fibrePropsAFin` |
| `FibP.SigmaLocMap K 𝔞` | `LocSigma.lean` | `Loc.sigmaLocMap` |

The local objects that `SettingAdelic.lean` only characterises exist and are the intended ones:
`Loc.snP_eq` (`𝗇_p` is the normalised restriction of the Haar measure; `Haar(N(𝔞_p)) > 0`),
`Loc.exists_inverse_U1P` (`U1P` is a group), `Loc.isInvProbP_orbitHaar`, `Loc.isInvProbP_unique`,
`Loc.orbitMeasureP_orbitP` (the orbit measure exists and is unique: the image of the Haar
measure of the compact group `Loc.GU`), `Loc.orbitsP_finite`, `Loc.sigmaP_apply` (for regular
`δ ∈ N(𝔞_p)`, `σ_{p,δ}` is the equal-weight average over the finitely many orbits). No
definition of `SettingAdelic.lean` had to be corrected.

## Consequences (no `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`)

* **`fibrePropsC : FibrePropsC K 𝔞`**: Lemma `nc:lem:fibreprops`(c), without hypotheses.
* **`propNStep : PropNStep K 𝔞`**: the step of `SettingMain.lean`, without hypotheses.
* **`fibrePropsA : FibM.HaarOneNeZero K → FibrePropsA K 𝔞`**: Lemma `nc:lem:fibreprops`(a).
* **`propositionN : NormKneserInf K 𝔞 → FibM.HaarOneNeZero K → PropositionN K 𝔞`**:
  Proposition `nc:prop:N` from Theorem `nc:thm:NKinf` and the existence of `Haar¹`.

## Remaining hypotheses of the `Fib` package after this file

(P) `FibM.HaarOneNeZero K` (existence of `Haar¹` on `K¹_ℝ`, archimedean), `PropFTypical`,
`PropFExceptional` (Proposition F). Nothing local at the finite places remains.

## Model and the places `v` of `F`

All statements are for the product over the primes `v ∣ p` of `F` (the model of
`SettingAdelic.lean`). No decomposition `𝔞 ⊗ ℤ_p = ∏_{v ∣ p} 𝔞_v` was needed: the conditions
"`δ_v ≠ 0` for all `v ∣ p`" (`IsRegularP`), "`x` is invertible in `K_p`" and the orbit structure
are expressed through the rings `𝒪_{F,p} = 𝒪_F ⊗ ℤ_p` (`Loc.RF`) and `𝒪_{K,p}` (`Loc.RK`) in
coordinates. Statements that do need the individual places `v` are **not** covered here:
Lemma `cm:lem:local`(a) and Lemma `nc:lem:localnorms` (the values `1`, `q_v/(q_v+1)`, `1/2` of the
Haar measure of `N(𝔞_v)`, the description of `N(𝔞_v)` by `η_v`), the number of orbits in
Lemma `cm:lem:local`(e), and (b), (c) (the norm Kneser inequality, package `NKLevel`).

## ISSUES found in the paper (details in the headers of `LocRegular`, `LocOrbit`, `LocSigma`)

1. part3.tex, proof of Lemma `cm:lem:fibreprops`(c): the sentence "the continuous image of a
   compact open subgroup … under a homomorphism with open image is open" is not a proof that
   `N(1 + M𝒪_{K,v})` is open in `𝒪_v^×`. The statement is true: `N(1 + M𝒪_{K,v})` contains the
   squares of `1 + 2M𝒪_v`, which are `1 + 4M𝒪_v` (for `v ∣ M`). The same remark gives
   Lemma `cm:lem:local`(d) ("`N(𝒪_{K,v}^×)` is an open subgroup") uniformly, including wildly
   ramified `v ∣ 2`, without (LC).
2. part4.tex, after `nc:eq:sigmabox`: "the complement of `𝒟_Ψ` in `F_ℝ^• × supp 𝗇` is a null
   set, by Lemma `cm:lem:local`(d)". For the infinite product over all `v` one also needs
   countable additivity over the places (done in `FibPropN.typeMeasure_zero_finite`); no gap.
3. No error was found in Lemma `cm:lem:local`(d), (e) or in Lemma `cm:lem:fibreprops`(a), (c)
   as statements, for ramified primes or for `p = 2`.
-/
import ArithmeticRigidity.PartIV.LocSigma
import ArithmeticRigidity.PartIV.FibSection

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Loc
noncomputable section
open PartIII
attribute [local instance] numberField_K numberField_F

variable (K : CField) (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K)

/-- **Lemma `nc:lem:fibreprops`(c)**, without hypotheses. -/
theorem fibrePropsC : FibrePropsC K 𝔞 :=
  FibS.fibrePropsC_final K 𝔞 (normSetOpen K 𝔞) (sigmaLocMap K 𝔞)

/-- **The step `PropNStep`** of `SettingMain.lean`, without hypotheses. -/
theorem propNStep : PropNStep K 𝔞 := FibP.propNStep (regularAE K 𝔞)

/-- **Lemma `nc:lem:fibreprops`(a)**, from the existence of `Haar¹`. -/
theorem fibrePropsA (hne : FibM.HaarOneNeZero K) : FibrePropsA K 𝔞 :=
  FibM.fibrePropsA_of hne (fibrePropsAFin K 𝔞)

/-- **Proposition `nc:prop:N`**, from Theorem `nc:thm:NKinf` and the existence of `Haar¹`. -/
theorem propositionN (hNK : NormKneserInf K 𝔞) (hne : FibM.HaarOneNeZero K) :
    PropositionN K 𝔞 :=
  FibP.propositionN_final hNK hne (fibrePropsAFin K 𝔞) (regularAE K 𝔞)

end
end Loc
end PartIV
end ArithmeticRigidity
