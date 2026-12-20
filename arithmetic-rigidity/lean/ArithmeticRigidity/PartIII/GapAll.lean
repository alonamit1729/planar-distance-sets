/-
The gap `κ_K ≥ 1.066` for every field other than `ℚ(√-3)`, `ℚ(i)` (Theorem `qr:thm:gap` (b), (c)
with the constant `1.066`), combined from the CM case (`cmGap_of_four`,
`GapCMCyclotomic.lean`) and the non-CM case (`NonCM.nonCMGapWeak_of`, `GapNonCM.lean`).

Hypotheses.
(L) literature: `NonCM.ChevalleyAmbiguous`, `NonCM.XiMonotone`, `NonCM.DedekindZetaTwoLe`,
    `DedekindRamified`.
(P) steps of the paper (Part IV, Section `nc:sec:kappa`): `NonCM.PackingRegulator`
    (`nc:lem:reg` (b) with `nc:thm:packing`), `NonCM.MinkowskiRegulator` (`nc:lem:reg` (b),
    `nc:lem:plus`, Minkowski's theorem in the proof of `nc:thm:l1`).
    Both are now PROVED: `Reg.minkowskiRegulator` (`RegMinkowski.lean`) and
    `Reg.packingRegulator` (`RegPackingProof.lean`). The theorems `gapOther`, `otherFields`,
    `inputs_of_literature` at the end of this file therefore take only the four statements
    of the literature (and, for the last two, the theorems on point sets of the other parts).

* `gapOther_of`          : `1.066 ≤ κ_K` for all `K` with `K.K ≠ Qω`, `K.K ≠ Qi`.
* `otherFields_of_ncMain`: with Theorem `nc:thm:main` at these fields, `MS*(K, κ')` for all
                           `κ' < 1.066`; this is the statement `OtherFields` of `Summary.lean`
                           (written out, since `Summary.lean` is not imported).
* `inputs_of_gapOther`   : the three inputs for `kappaMin` from Part II at the two quadratic
                           fields, Theorem `nc:thm:main` at the others, and the six hypotheses.

ISSUES: none. `OddRam` (Lemma `nc:lem:oddram`) is not needed for the constant `1.066`.
-/
import ArithmeticRigidity.PartIII.GapCMCyclotomic
import ArithmeticRigidity.PartIII.RegMinkowski
import ArithmeticRigidity.PartIII.RegPacking
import ArithmeticRigidity.PartIII.RegPackingProof

namespace ArithmeticRigidity
namespace PartIII

/-- **`κ_K ≥ 1.066` for every field other than `ℚ(√-3)`, `ℚ(i)`**, from four statements of the
literature and two steps of the paper. -/
theorem gapOther_of (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified)
    (hpack : NonCM.PackingRegulator) (hmink : NonCM.MinkowskiRegulator) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → 1.066 ≤ kappa K := by
  intro K h1 h2
  by_cases hK : IsCM K
  · exact cmGap_of_four hCh hΞ hζ hD K hK h1 h2
  · exact NonCM.nonCMGapWeak_of hCh hΞ hζ (ramificationBound_of_dedekind hD) hpack hmink K hK

/-- The statement `OtherFields` of `Summary.lean` from Theorem `nc:thm:main` at the fields
other than `ℚ(√-3)`, `ℚ(i)` and the gap. -/
theorem otherFields_of_ncMain (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified)
    (hpack : NonCM.PackingRegulator) (hmink : NonCM.MinkowskiRegulator)
    (hmain : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → NcMainAt K) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → ∀ κ' : ℝ, κ' < 1.066 → MSstar K κ' :=
  fun K h1 h2 _ hκ' => msstar_of_ncMainAt K (hmain K h1 h2)
    (lt_of_lt_of_le hκ' (gapOther_of hCh hΞ hζ hD hpack hmink K h1 h2))

/-- The three inputs of the rigidity theorems for `kappaMin`. -/
theorem inputs_of_gapOther (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified)
    (hpack : NonCM.PackingRegulator) (hmink : NonCM.MinkowskiRegulator)
    (hω : ∀ K : CField, K.K = Qω → ∀ κ' : ℝ, κ' < cTri → MSstar K κ')
    (hi : ∀ K : CField, K.K = Qi → ∀ κ' : ℝ, κ' < cSq → MSstar K κ')
    (hmain : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → NcMainAt K) :
    DenseSubsetBound kappaMin ∧ DenseSubsetBoundGeneral kappaMin ∧ Gap kappaMin :=
  inputs_of_minimal hω hi (otherFields_of_ncMain hCh hΞ hζ hD hpack hmink hmain)

/-! ## With the steps proved in `Reg*.lean`

`NonCM.MinkowskiRegulator` is proved (`Reg.minkowskiRegulator`), and `NonCM.PackingRegulator`
follows from Theorem `nc:thm:packing` in the form `Reg.PackingCovolume`. -/

/-- **`κ_K ≥ 1.066` for every field other than `ℚ(√-3)`, `ℚ(i)`**, from four statements of the
literature and one step of the paper, Theorem `nc:thm:packing` (`Reg.PackingCovolume`). -/
theorem gapOther_of_packing (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified) (hpack : Reg.PackingCovolume) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → 1.066 ≤ kappa K :=
  gapOther_of hCh hΞ hζ hD (Reg.packingRegulator_of_covolume hpack) Reg.minkowskiRegulator

/-- `OtherFields` of `Summary.lean` from Theorem `nc:thm:main` at the fields other than
`ℚ(√-3)`, `ℚ(i)`, four statements of the literature and `Reg.PackingCovolume`. -/
theorem otherFields_of_packing (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified) (hpack : Reg.PackingCovolume)
    (hmain : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → NcMainAt K) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → ∀ κ' : ℝ, κ' < 1.066 → MSstar K κ' :=
  otherFields_of_ncMain hCh hΞ hζ hD (Reg.packingRegulator_of_covolume hpack)
    Reg.minkowskiRegulator hmain

/-- For fields with a real place (`l ≥ 1`) the gap needs only the literature:
`κ_K² ≥ 1.419`. -/
theorem kappa_sq_of_real_place (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified) (K : CField) (hl : 1 ≤ sigL K) :
    1.419 ≤ kappa K ^ 2 :=
  NonCM.kappa_sq_l1 hCh hΞ hζ (ramificationBound_of_dedekind hD) Reg.minkowskiRegulator K hl

/-! ## Final form: only the literature -/

/-- **`κ_K ≥ 1.066` for every field other than `ℚ(√-3)`, `ℚ(i)`** (Theorem `qr:thm:gap` (b),
(c) with the constant `1.066`), from the four statements of the literature only. -/
theorem gapOther (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → 1.066 ≤ kappa K :=
  gapOther_of hCh hΞ hζ hD Reg.packingRegulator Reg.minkowskiRegulator

/-- `OtherFields` of `Summary.lean` from Theorem `nc:thm:main` at the fields other than
`ℚ(√-3)`, `ℚ(i)` and the four statements of the literature. -/
theorem otherFields (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified)
    (hmain : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → NcMainAt K) :
    ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → ∀ κ' : ℝ, κ' < 1.066 → MSstar K κ' :=
  otherFields_of_ncMain hCh hΞ hζ hD Reg.packingRegulator Reg.minkowskiRegulator hmain

/-- The three inputs of the rigidity theorems for `kappaMin`, with the gap proved from the
literature. -/
theorem inputs_of_literature (hCh : NonCM.ChevalleyAmbiguous) (hΞ : NonCM.XiMonotone)
    (hζ : NonCM.DedekindZetaTwoLe) (hD : DedekindRamified)
    (hω : ∀ K : CField, K.K = Qω → ∀ κ' : ℝ, κ' < cTri → MSstar K κ')
    (hi : ∀ K : CField, K.K = Qi → ∀ κ' : ℝ, κ' < cSq → MSstar K κ')
    (hmain : ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → NcMainAt K) :
    DenseSubsetBound kappaMin ∧ DenseSubsetBoundGeneral kappaMin ∧ Gap kappaMin :=
  inputs_of_gapOther hCh hΞ hζ hD Reg.packingRegulator Reg.minkowskiRegulator hω hi hmain

end PartIII
end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity PartIII
#print axioms gapOther_of
#print axioms otherFields_of_ncMain
#print axioms gapOther_of_packing
#print axioms kappa_sq_of_real_place
#print axioms gapOther
#print axioms otherFields
#print axioms inputs_of_literature
#print axioms Reg.packingRegulator
#print axioms Reg.minkowskiRegulator
#print axioms Reg.regulator_relation
end AxiomCheck
