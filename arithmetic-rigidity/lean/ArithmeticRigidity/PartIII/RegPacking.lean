/-
Part IV, Section `nc:sub:packing`: Theorem `nc:thm:packing` as a statement about the lattice
`Λ' = pos(U¹)` of `RegUnits.lean`, and the reduction of `NonCM.PackingRegulator` to it.

* `PackingCovolume` : **Theorem `nc:thm:packing`** (a step of the paper): for `α ∈ (0, π/2]`, `c > 0`,
  `b ∈ (0, π/2)` with `(2 sin α)^e (2 sinh (c/2))^l (2 sinh b)^{2s} ≤ 1`,
  `Reg¹ = 2^s covol(Λ) ≥ 2^s w_K (α/π)^e (c/2)^l (b²/2)^s`, where
  `Reg¹ = regOne K = covolume (posLattice K)` (the lattice `Λ` with the complex coordinates
  doubled). It is stated here as a `Prop` and PROVED in `RegPackingProof.lean`
  (`Reg.packingCovolume`), by Lemma `nc:lem:vol` (a packing argument) and Lemma
  `nc:lem:avoid` (`NonCM.one_le_prod_sub_one`).
* `packingRegulator_of_covolume` : `PackingCovolume → NonCM.PackingRegulator`, by
  Lemma `nc:lem:reg` (b) (`regulator_relation`, proved).

No `sorry`.
-/
import ArithmeticRigidity.PartIII.RegUnits

open NumberField NumberField.Units

namespace ArithmeticRigidity
namespace PartIII
namespace Reg

attribute [local instance] numberField_K numberField_F

/-- **Theorem `nc:thm:packing`** (Part IV; a paper step, PROVED as `Reg.packingCovolume` in
`RegPackingProof.lean`), with `Reg¹ = 2^s covol(Λ)` the covolume of the
lattice `posLattice K`. -/
def PackingCovolume : Prop :=
  ∀ K : CField, ∀ α c b : ℝ, 0 < α → α ≤ Real.pi / 2 → 0 < c → 0 < b → b < Real.pi / 2 →
    (2 * Real.sin α) ^ sigE K * (2 * Real.sinh (c / 2)) ^ sigL K *
      (2 * Real.sinh b) ^ (2 * sigS K) ≤ 1 →
    2 ^ sigS K * Units.torsionOrder K.K * (α / Real.pi) ^ sigE K * (c / 2) ^ sigL K *
        (b ^ 2 / 2) ^ sigS K ≤ regOne K

/-- `PackingRegulator` (`GapNonCM.lean`) from Theorem `nc:thm:packing` and Lemma
`nc:lem:reg` (b). -/
theorem packingRegulator_of_covolume (h : PackingCovolume) : NonCM.PackingRegulator := by
  intro K α c b hα hα' hc hb hb' hcond
  have h1 := h K α c b hα hα' hc hb hb' hcond
  have h2 := regulator_relation K
  have h3 : (0 : ℝ) ≤ (NonCM.normUnitUnits K).index * regulator K.F :=
    mul_nonneg (Nat.cast_nonneg _) (regulator_pos K.F).le
  exact (mul_le_mul_of_nonneg_left h1 h3).trans h2

end Reg
end PartIII
end ArithmeticRigidity
