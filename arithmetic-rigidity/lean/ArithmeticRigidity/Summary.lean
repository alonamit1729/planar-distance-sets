import ArithmeticRigidity.PartII.Final
import ArithmeticRigidity.PartII.Eis.Final
import ArithmeticRigidity.PartII.Eis.LemmaRCoset
import ArithmeticRigidity.PartII.Eis.PropFHaar
import ArithmeticRigidity.PartIII.Quadratic

/-!
# Summary: what is machine-checked, in one place

* `mainTheoremEisenstein_of_literature`: the Main Theorem of Part II for the triangular lattice
  `ℤ[ω]` (constant `c_△`) from nine classical statements (the `ℚ(ω)` forms of Landau, Prachar,
  Mertens for ray classes, Mertens for primes `≡ 1 mod 3`, Hecke equidistribution and the prime
  ideal theorem; and the ring-independent Halberstam–Richert inequality, Mertens product formula
  and Bessel decay). The fundamental lemma of the sieve was a tenth one until 2 January 2027; it
  is now proved (`PartII/SieveFundamentalLemma.lean`).
* `PartII.Final.mainTheoremGauss_of_literature`: the same for `ℤ[i]` (constant `c_□`).
* `inputs_of_literature_and_other_fields`: the three inputs of the rigidity theorems of Part I
  (`DenseSubsetBound`, `DenseSubsetBoundGeneral`, `Gap`) from those classical statements and
  one remaining statement of the paper, `OtherFields`: the lower bound `MS*(K, κ')` for every
  `κ' < 1.066` and every field `K` other than `ℚ(i)` and `ℚ(ω)` (Parts III and IV; not
  formalized).
-/

namespace ArithmeticRigidity

open PartII

/-- The classical statements used for `ℤ[ω]`. -/
structure EisLiterature : Prop where
  landau : Eis.Classical.LandauTheorem
  prachar : Eis.Classical.PracharTheorem
  heckeMertens : Eis.Classical.HeckeMertensRayClasses
  mertens3 : Eis.HRProof.MertensOneModThree
  hecke : Eis.PropFProof.HeckeEquidistribution
  pit : Eis.PropFProof.EisPrimeIdealTheorem

/-- The classical statements used for `ℤ[i]`. -/
structure GaussLiterature : Prop where
  landau : Classical.LandauTheorem
  prachar : Classical.PracharTheorem
  heckeMertens : Classical.HeckeMertensRayClasses
  mertens4 : HRProof.MertensOneModFour
  hecke : PropFProof.HeckeEquidistribution
  pit : PropFProof.GaussPrimeIdealTheorem

/-- The classical statements that do not mention the ring. -/
structure CommonLiterature : Prop where
  halberstamRichert : HRProof.HalberstamRichertInequality
  mertensProduct : LemmaRProof.MertensProduct
  bessel : LemmaRProof.BesselDecay

theorem mainTheoremEisenstein_of_literature (c : CommonLiterature) (e : EisLiterature) :
    MainTheoremEisenstein :=
  Eis.Final.mainTheoremEisenstein_final
    (Eis.LemmaRCoset.lemmaR_of_sieve LemmaRProof.fundamentalLemma_proof c.mertensProduct
      e.mertens3 c.bessel)
    (Eis.PropFHaar.propositionF_of_classical_inputs e.hecke e.pit
      (Eis.HRProof.halberstamRichertLemma_of c.halberstamRichert e.mertens3 e.landau))
    e.landau e.prachar e.heckeMertens c.halberstamRichert e.mertens3

theorem mainTheoremGauss_of_literature (c : CommonLiterature) (g : GaussLiterature) :
    MainTheoremGauss :=
  Final.mainTheoremGauss_of_literature g.landau g.prachar g.heckeMertens c.halberstamRichert
    g.mertens4 LemmaRProof.fundamentalLemma_proof c.mertensProduct c.bessel g.hecke g.pit

/-- The remaining statement of the paper (Parts III and IV), not formalized. -/
def OtherFields : Prop :=
  ∀ K : CField, K.K ≠ Qω → K.K ≠ Qi → ∀ κ' : ℝ, κ' < 1.066 → MSstar K κ'

theorem inputs_of_literature_and_other_fields (c : CommonLiterature) (g : GaussLiterature)
    (e : EisLiterature) (hother : OtherFields) :
    DenseSubsetBound PartIII.kappaMin ∧ DenseSubsetBoundGeneral PartIII.kappaMin ∧
      Gap PartIII.kappaMin :=
  PartIII.inputs_of_partII_and_other_fields (mainTheoremGauss_of_literature c g)
    (mainTheoremEisenstein_of_literature c e) hother

end ArithmeticRigidity
