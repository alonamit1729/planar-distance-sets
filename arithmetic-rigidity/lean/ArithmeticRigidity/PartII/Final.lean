import ArithmeticRigidity.PartII.Assembly
import ArithmeticRigidity.PartII.FibreSumsProofs
import ArithmeticRigidity.PartII.ReductionProofs
import ArithmeticRigidity.PartII.BrunnMinkowski

/-!
# Part II: the Main Theorem for `ℤ[i]`, final assembled form

`mainTheoremGauss_final` deduces the Main Theorem of Part II for the Gaussian integers from

* two results of the paper that are not yet formalized: Lemma R (`ds:lem:R`, the sieve
  estimate of Section 5) and Proposition F (`ds:prop:F`, Section 6, which rests on Hecke's
  equidistribution theorem);
* five classical statements: Landau's theorem, Prachar's theorem, Mertens' theorem for ray
  classes of `ℚ(i)` (lower bound), the upper bound of Mertens for primes `≡ 1 (mod 4)`, and
  the Halberstam–Richert inequality (Hall–Tenenbaum, *Divisors*, Theorem 01).

Everything else in Sections 2 to 7, including Brunn–Minkowski in the plane, is proved.
-/

namespace ArithmeticRigidity.PartII.Final

open ArithmeticRigidity ArithmeticRigidity.PartII

theorem mainTheoremGauss_final
    (hR : FibreSums.LemmaR) (hF : Fibres.PropositionF)
    (hL : Classical.LandauTheorem) (hP : Classical.PracharTheorem)
    (hH : Classical.HeckeMertensRayClasses)
    (hHRI : HRProof.HalberstamRichertInequality) (hM : HRProof.MertensOneModFour) :
    MainTheoremGauss :=
  Assembly.mainTheoremGauss_assembled
    (FibreSums.thmE_of_lemR_classical hR (HRProof.halberstamRichertLemma_of hHRI hM hL) hL hH)
    hF RedProof.reductionLemma_proof hL hP BM.brunnMinkowskiPlane_proof

end ArithmeticRigidity.PartII.Final
