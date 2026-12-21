/-
# Part IV, Lemma `nc:lem:char`: local characters are Grössencharacters up to a factor at infinity

Paper: `hexagon/part4.tex`, Lemma `nc:lem:char`. Package `EQC`:

| file | content |
|---|---|
| `EQCLocal.lean` | conductor `fId α`, the character `omf α` of `(𝒪_F/𝔣)^×`, `isGrossenOn` ((ii), first statement), `exists_int_approx` |
| `EQCTriv.lean` | `infChar_eq_one_of_lattice`, `normPower_case` ((ii), second statement) |
| `EQCInf.lean` | `exists_alphaInf`, `exists_idealChar`, `part_i` ((i)) |
| `EQCMain.lean` | `lemChar : EQ.EQLiterature K → EQO.LemChar K` |

## Result

`lemChar (hL : EQ.EQLiterature K) : EQO.LemChar K`, the statement of `EQOLemmas.lean` unchanged.
Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## What is used from the literature

Only the field `charExt` of `EQLiterature K` ((P), `EQ.CharacterExtension`), once: for the closed
subgroup `ℝ_{>0} U` of the locally compact group `F_ℝ^×` (`lemChar_of_charExt`). Part (ii) uses
nothing from the literature (`part_ii`).

## Differences from the paper's proof

1. (i): the paper extends `α|_U` from `U` to `F¹_ℝ` and then trivially to `F_ℝ^× = F¹_ℝ × ℝ_{>0}`.
   Here the character `α` on `U`, `1` on `ℝ_{>0}` of the subgroup `ℝ_{>0} U ⊆ F_ℝ^×` is extended
   in one step. That `ℝ_{>0} U` is closed and the character continuous is proved from the
   discreteness of the lattice `𝒪_F` in `F_ℝ` (the paper says "closed subgroup" without proof).
   The extension of `(ν) ↦ α(ν) α_∞(ν)⁻¹` from the principal ideals to `I_F` is
   `PFX.exists_extension` (the circle is divisible), not literature.
2. (ii), `υ = N^{it}`: the paper uses (WA) to see that the `b ∈ F^×` with `b ≡ 1` modulo `𝔣` at
   `V'` are dense in `F_ℝ^×`. Here (WA) is not needed: `t = 0` comes first, from the rational
   integers prime to `V'` (`Hecke.eq_one_of_normPower_of_nat`: `α` has finite order and `ω_∞` is
   trivial on `ℝ_{>0}`); then `ω_∞ = 1` on `1 + N𝔣·𝒪_F`, and the quotients
   `(1 + Nz)/(1 + Nk)`, `z ∈ 𝒪_F`, `k ∈ ℕ`, are dense in `F_ℝ` because `𝒪_F` is a lattice
   (`infChar_eq_one_of_lattice`). The last step (surjectivity onto
   `∏ 𝒪_v^×/(1 + 𝔭_v^{f_v})`) is `exists_int_approx` and the Chinese remainder theorem.

## ISSUES

None in the paper's statement or proof. Remark: `LemChar` states the conclusion "`t = 0`" as
"`υ = 1` on `I^{V'}`", which is what is proved.
-/
import ArithmeticRigidity.PartIV.EQCInf

open MeasureTheory Filter Topology NumberField NumberField.InfinitePlace IsDedekindDomain
open NumberField.mixedEmbedding
open scoped ENNReal Pointwise Classical nonZeroDivisors

namespace ArithmeticRigidity
namespace PartIV
namespace EQC

open PartIII EQ EQS EQO

noncomputable section

attribute [local instance] numberField_K numberField_F

variable {K : CField}

/-- **Lemma `nc:lem:char`(ii)**, without hypotheses. -/
theorem part_ii {V' : Finset (PrimeF K)} (α : LocalChar K V') (υ : Ideal (𝓞 K.F) → ℂ)
    (ωinf : mixedSpace K.F → ℂ) (hυ : IsIdealChar K.F υ) (hω : IsInfChar0 K ωinf)
    (h : ∀ ν : K.Fˣ, ∀ a : 𝓞 K.F, ((a : 𝓞 K.F) : K.F) = (ν : K.F) → (∀ v ∈ V', a ∉ v.asIdeal) →
        υ (Ideal.span {a}) = α.eval K ν * ωinf (mixedEmbedding K.F (ν : K.F))) :
    IsGrossenOn K V' υ ∧
      (IsNormPower K.F (prodP K V') υ →
        (∀ 𝔠 : Ideal (𝓞 K.F), 𝔠 ≠ ⊥ → IsCoprime 𝔠 (prodP K V') → υ 𝔠 = 1) ∧
        (∀ x : mixedSpace K.F, mixedEmbedding.norm x ≠ 0 → ωinf x = 1) ∧ α.Unramified K) :=
  ⟨isGrossenOn α hυ hω h, normPower_case α hω h⟩

/-- **Lemma `nc:lem:char`** from (P). -/
theorem lemChar_of_charExt (hP : CharacterExtension) : LemChar K :=
  fun _ α => ⟨part_i hP α, fun υ ωinf hυ hω h => part_ii α υ ωinf hυ hω h⟩

/-- **Lemma `nc:lem:char`** from the cited theorems. -/
theorem lemChar (hL : EQLiterature K) : LemChar K := lemChar_of_charExt hL.charExt

end
end EQC
end PartIV
end ArithmeticRigidity
