/-
# Part IV, Section `nc:sec:EQ`: Lemma `nc:lem:dirichlet` (package `EQE`)

**`lemDirichlet : Delange → HeckeL K.F → HeckeZeta K.F → HeckeZeta K.K → EQO.LemDirichlet K`**:
Lemma `nc:lem:dirichlet`(a), (b), (c) from the cited theorems (D), (H). See the header of
`EQEFinal.lean`; parts (a), (b), (c) are `dirichletA`, `dirichletB`, `count_ideals` and
`hecke_small`.
-/
import ArithmeticRigidity.PartIV.EQEDirB
import ArithmeticRigidity.PartIV.EQFinal

open Filter Topology NumberField

namespace ArithmeticRigidity
namespace PartIV
namespace EQE

open PartIII EQ EQS EQI

noncomputable section

attribute [local instance] numberField_K numberField_F

variable (K : CField)

/-- **Lemma `nc:lem:dirichlet`** from (D) and (H) for `F` and `ζ_K`. -/
theorem lemDirichlet (hD : Delange) (hLF : HeckeL K.F) (hZF : HeckeZeta K.F)
    (hZK : HeckeZeta K.K) : EQO.LemDirichlet K :=
  ⟨fun V a => dirichletA K V a hD hZK,
    fun V S1 S2 a υ _ _ _ hG1 hG2 hN1 hN2 => dirichletB K V a hD hLF hZK S1 S2 υ hG1 hG2 hN1 hN2,
    count_ideals K.F,
    fun υ hG hN => hecke_small hD hLF hZF υ hG hN⟩

/-- **Lemma `nc:lem:dirichlet`** from the cited theorems. -/
theorem lemDirichlet_of_literature (hL : EQLiterature K) : EQO.LemDirichlet K :=
  lemDirichlet K hL.delange hL.heckeF hL.zetaF hL.zetaK

end
end EQE
end PartIV
end ArithmeticRigidity
