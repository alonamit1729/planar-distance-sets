/-
# Part IV, Theorem `nc:thm:NKinf`: the adelic step, with the local theory of `LocRegular.lean`

`AdlMain.lean` proves `NKinfAdelicStep K 𝔞` from three local statements. Two of them are
theorems of `LocRegular.lean` (`Loc.normSetOpen`, `Loc.regularAE`); the third follows from a
count of norm classes at finite level (`AdlCount.lean`). So:

* **`nkinfAdelicStep : 𝔞 ≠ 0 → NormClassCount K → NKinfAdelicStep K 𝔞`**;
* `normKneserInf : 𝔞 ≠ 0 → NormClassCount K → NormKneserLevel K → NormKneserInf K 𝔞`
  (Theorem `nc:thm:NKinf` from Theorem `cm:thm:NK` and the count);
* `nkinfStep : 𝔞 ≠ 0 → NormClassCount K → NKinfStep K 𝔞` (the step of `SettingMain.lean`);
* the same with `LocalNorms K 𝔞` of `SettingStatements.lean` in place of `NormClassCount K`.

The only remaining hypothesis is `NormClassCount K` (see `AdlCount.lean`): the upper bound of
Lemma `nc:lem:localnorms` for the measure of the local norms, at finite level.
No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound`.
-/
import ArithmeticRigidity.PartIV.AdlCount
import ArithmeticRigidity.PartIV.LocRegular

open NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace Adl

open PartIII Arch

attribute [local instance] numberField_K numberField_F

variable {K : CField} {𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K}

/-- **The adelic step of Theorem `nc:thm:NKinf`** (`NKinfAdelicStep` of `ArchNKinf.lean`), for
`𝔞 ≠ 0`, from the count of norm classes at finite level. -/
theorem nkinfAdelicStep (h𝔞 : 𝔞 ≠ 0) (hC : NormClassCount K) : NKinfAdelicStep K 𝔞 :=
  nkinfAdelicStep_of_local h𝔞 (Loc.normSetOpen K 𝔞) (Loc.regularAE K 𝔞)
    (normDensityLe_of_count h𝔞 hC)

/-- The same from `LocalNorms K 𝔞` (Lemma `nc:lem:localnorms`, measures, in the adelic model). -/
theorem nkinfAdelicStep_of_localNorms' (h𝔞 : 𝔞 ≠ 0) (hL : LocalNorms K 𝔞) :
    NKinfAdelicStep K 𝔞 :=
  nkinfAdelicStep_of_localNorms h𝔞 (Loc.normSetOpen K 𝔞) (Loc.regularAE K 𝔞) hL

/-- **Theorem `nc:thm:NKinf`** for `𝔞 ≠ 0`, from Theorem `cm:thm:NK` (level by level) and the
count of norm classes. -/
theorem normKneserInf (h𝔞 : 𝔞 ≠ 0) (hC : NormClassCount K) (hNK : NormKneserLevel K) :
    NormKneserInf K 𝔞 :=
  nkinfAdelicStep h𝔞 hC (nkinfFiniteLevel K hNK)

/-- The step `NKinfStep` of `SettingMain.lean`. -/
theorem nkinfStep (h𝔞 : 𝔞 ≠ 0) (hC : NormClassCount K) : NKinfStep K 𝔞 :=
  nkinfStep_of_adelic K 𝔞 (nkinfAdelicStep h𝔞 hC)

/-- `ncMainAt_of_sections''` of `ArchNKinf.lean` with the hypothesis `NKinfAdelicStep` (for all
`𝔞 ≠ 0`) replaced by the count of norm classes at finite level. -/
theorem ncMainAt_of_sections''' {c : ℝ} (hbal : Balancing K c) (hNK : NormKneserLevel K)
    (hC : NormClassCount K)
    (hbox : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → BoxCount K 𝔞 c)
    (h0 : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → Step0 K 𝔞 c)
    (hE : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → TheoremE K 𝔞)
    (hF : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropositionF K 𝔞)
    (hEQ : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → TheoremEQ K 𝔞 c)
    (hred : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → ReductionLemma K 𝔞)
    (horb : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → OrbitCount K 𝔞)
    (hA : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsA K 𝔞)
    (hB : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsB K 𝔞)
    (hCc : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → FibrePropsC K 𝔞)
    (hstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LimitStep K 𝔞 c)
    (hTstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → LemmaTStep K 𝔞 c)
    (hNstep : ∀ 𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K, 𝔞 ≠ 0 → PropNStep K 𝔞) :
    NcMainAt K :=
  ncMainAt_of_sections'' K hbal hNK hbox h0 hE hF hEQ hred horb hA hB hCc hstep hTstep hNstep
    (fun _ h𝔞 => nkinfAdelicStep h𝔞 hC)

end Adl
end PartIV
end ArithmeticRigidity
