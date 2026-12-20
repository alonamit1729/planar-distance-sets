/-
# Part IV, Lemma `nc:lem:R`, case (II): the three items

Paper: `hexagon/part4.tex`, proof of Lemma `nc:lem:R`, items 5, 6, 7; `part3.tex`, proof of
Lemma `cm:lem:R`, "Case (II): small denominators", `cm:eq:classes`, `cm:eq:cellint`, `cm:eq:J`,
"The Ramanujan-type sum".

Three statements are defined here (nothing is asserted); they are proved in
`CaseIIClassSums.lean` (`classSums`, with `CaseIILattice.lean`, `CaseIIClass.lean`),
`CaseIIArch.lean` (`archSum`), `CaseIIRam.lean` (`ramanujanSum`), and `CaseII K 𝔞 c` is derived
from them in `CaseIIMain.lean` (`caseII_of_items`, with `CaseIISplit.lean`, `CaseIIConcl.lean`).  With `T_𝔢(θ) = ∑_{y ∈ 𝔢𝔞 ∩ 𝔅(Y)} e(⟨θ, y⟩)` (`LemR.typeISum`),
`φ = t + η`, `𝔣 = 𝔣_𝔞(t)`, `|η_σ| ≤ h/ϱ`:

* `ClassSums K 𝔞 c` (item 5, the comparison of sums over classes; `cm:eq:classes`,
  `cm:eq:cellint`): for an integral ideal `𝔢` with `C N𝔣 h (N𝔢)^{1/2g} ≤ ϱ`,
  `|T_𝔢(φ)| ≤ C N𝔣 (1 + (𝓎/N𝔢)^{1-1/2g})` if `𝔣 ∤ 𝔢`, and
  `|T_𝔢(φ) - T_{(1)}(η)/N𝔢| ≤ C h (1 + (𝓎/N𝔢)^{1-1/2g})` if `𝔣 ∣ 𝔢`;
* `ArchSum K 𝔞 c` (item 6, the archimedean factor `nc:eq:J`, for the lattice sum
  `T_{(1)}(η)` in place of `J(η, Y)/covol(𝔞)`): `|T_{(1)}(η)| ≤ C 𝓎` and
  `|T_{(1)}(η)| ≤ C 𝓎 / (|η_σ| Y_σ)` for every `σ`;
* `RamanujanSum K` (item 7): for a finite set `𝔓𝔓` of primes of `K` and an ideal `𝔣 ≠ 0`,
  `|∑_{𝔡 ∣ ∏𝔓𝔓, 𝔣 ∣ 𝔡} μ(𝔡)/N𝔡| ≤ ∏_{𝔓 ∈ 𝔓𝔓}(1 - 1/N𝔓) · min(1, C N𝔣^{-1/2})`.

See the header of `CaseIIMain.lean` for the comparison with the paper (ISSUES).
-/
import ArithmeticRigidity.PartIV.CaseIIBasic

open MeasureTheory NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped ENNReal NNReal Classical

namespace ArithmeticRigidity
namespace PartIV
namespace CaseII

open PartIII Geo Sieve LemR

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K.K)) K.K

/-- **Item 5** (sums over the classes modulo the conductor; `cm:eq:classes`, `cm:eq:cellint`).
For `φ = t + η` with `|η_σ| ≤ h/ϱ`, `𝔣 = 𝔣_𝔞(t)`, and an integral ideal `𝔢 ≠ 0` with
`C N𝔣 h (N𝔢)^{1/2g} ≤ ϱ`: if `𝔣 ∤ 𝔢` then `|T_𝔢(φ)| ≤ C N𝔣 (1 + (𝓎/N𝔢)^{1-1/2g})`;
if `𝔣 ∣ 𝔢` then `|T_𝔢(φ) - T_{(1)}(η)/N𝔢| ≤ C h (1 + (𝓎/N𝔢)^{1-1/2g})`. -/
def ClassSums (𝔞 : FI) (c : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : (K.K →+* ℂ) → ℝ), IsRadii K.K Y → IsBalanced K c Y →
    ∀ 𝔢 : Ideal (𝓞 K.K), 𝔢 ≠ ⊥ → ∀ (t : K.K) (η : mixedSpace K.K) (h : ℝ), 1 ≤ h →
      (∀ w : InfinitePlace K.K, normAtPlace w η ≤ h / rho K Y) →
      C * (Ideal.absNorm (condIdeal K 𝔞 t) : ℝ) * h
          * (Ideal.absNorm 𝔢 : ℝ) ^ (1 / (K.degree : ℝ)) ≤ rho K Y →
      (¬ 𝔢 ≤ condIdeal K 𝔞 t →
        ‖typeISum K 𝔞 𝔢 Y (mixedEmbedding K.K t + η)‖
          ≤ C * (Ideal.absNorm (condIdeal K 𝔞 t) : ℝ)
            * (1 + (xR K Y / (Ideal.absNorm 𝔢 : ℝ)) ^ (1 - 1 / (K.degree : ℝ)))) ∧
      (𝔢 ≤ condIdeal K 𝔞 t →
        ‖typeISum K 𝔞 𝔢 Y (mixedEmbedding K.K t + η)
            - typeISum K 𝔞 ⊤ Y η / (Ideal.absNorm 𝔢 : ℝ)‖
          ≤ C * h * (1 + (xR K Y / (Ideal.absNorm 𝔢 : ℝ)) ^ (1 - 1 / (K.degree : ℝ))))

/-- **Item 6** (the archimedean factor, `nc:eq:J`), for the lattice sum
`T_{(1)}(η) = ∑_{y ∈ 𝔞 ∩ 𝔅(Y)} e(⟨η, y⟩)`, which replaces `J(η, Y)/covol(𝔞)`:
`|T_{(1)}(η)| ≤ C 𝓎`, and `|T_{(1)}(η)| |η_σ| Y_σ ≤ C 𝓎` for every `σ` when `|η_σ| ≤ h/ϱ` for
all `σ` and `C h ≤ ϱ`. -/
def ArchSum (𝔞 : FI) (c : ℝ) : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (Y : (K.K →+* ℂ) → ℝ), IsRadii K.K Y → IsBalanced K c Y → 1 ≤ xR K Y →
    ∀ η : mixedSpace K.K, ‖typeISum K 𝔞 ⊤ Y η‖ ≤ C * xR K Y ∧
      ∀ h : ℝ, 1 ≤ h → (∀ w : InfinitePlace K.K, normAtPlace w η ≤ h / rho K Y) →
        C * h ≤ rho K Y → ∀ w : InfinitePlace K.K,
          ‖typeISum K 𝔞 ⊤ Y η‖ * (normAtPlace w η * Y w.embedding) ≤ C * xR K Y

/-- **Item 7** (the Ramanujan-type sum): for a finite set `𝔓𝔓` of primes of `K` and an ideal
`𝔣 ≠ 0`, `|∑_{S ⊆ 𝔓𝔓, 𝔣 ∣ ∏S} (-1)^{|S|}/N(∏S)| ≤ ∏_{𝔓 ∈ 𝔓𝔓}(1 - 1/N𝔓) · min(1, C N𝔣^{-1/2})`.
(The paper: the left side is `|c_ℛ(ψ)|/M^{2g}`, the product is `|ℛ|/M^{2g}`, `C = 2^g`.) -/
def RamanujanSum : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ (PP : Finset (PrimeK K)) (𝔣 : Ideal (𝓞 K.K)), 𝔣 ≠ ⊥ →
    |∑ S ∈ PP.powerset.filter (fun S => LemR.idl S ≤ 𝔣),
        (-1 : ℝ) ^ S.card / (Ideal.absNorm (LemR.idl S) : ℝ)|
      ≤ (∏ 𝔓 ∈ PP, (1 - 1 / (Ideal.absNorm 𝔓.asIdeal : ℝ)))
        * min 1 (C / Real.sqrt (Ideal.absNorm 𝔣 : ℝ))

end

end CaseII
end PartIV
end ArithmeticRigidity
