import ArithmeticRigidity.PartII.Assembly
import ArithmeticRigidity.PartII.FibreSumsProofs
import ArithmeticRigidity.PartII.ReductionProofs
import ArithmeticRigidity.PartII.BrunnMinkowski
import ArithmeticRigidity.PartII.LemmaRProof
import ArithmeticRigidity.PartII.PropFProof
import ArithmeticRigidity.PartII.LemmaRCoset
import ArithmeticRigidity.PartII.PropFHaar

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

/-- The Main Theorem for `ℤ[i]` from classical statements and three exponential-sum and
finite-level steps of the paper that are not yet formalized (`TypeIBound`, `SmallTypeI` in the
proof of Lemma R; `FibreFourier`, Steps 1, 2, 5, 6 of the proof of Proposition F).
Classical: Landau, Prachar, Mertens (ray classes, lower bound; primes `≡ 1 mod 4`, upper bound;
product formula), the Halberstam–Richert inequality, the fundamental lemma of the sieve, the
decay of the Bessel-type integral `J`, Hecke's equidistribution theorem for `ℚ(i)` and the
prime ideal theorem for `ℚ(i)`. The fundamental lemma (`hFL`) is proved since 2 January 2027
(`LemmaRProof.fundamentalLemma_proof`). -/
theorem mainTheoremGauss_classical
    (hL : Classical.LandauTheorem) (hP : Classical.PracharTheorem)
    (hH : Classical.HeckeMertensRayClasses)
    (hHRI : HRProof.HalberstamRichertInequality) (hM : HRProof.MertensOneModFour)
    (hFL : LemmaRProof.FundamentalLemma) (hMP : LemmaRProof.MertensProduct)
    (hB : LemmaRProof.BesselDecay)
    (hHecke : PropFProof.HeckeEquidistribution) (hPIT : PropFProof.GaussPrimeIdealTheorem)
    (hT : LemmaRProof.TypeIBound) (hSm : LemmaRProof.SmallTypeI)
    (hFF : PropFProof.FibreFourier) :
    MainTheoremGauss :=
  mainTheoremGauss_final (LemmaRProof.lemmaR_of_classical hFL hMP hM hT hSm hB)
    (PropFProof.propositionF_of_classical hHecke hPIT hHRI hM hL hFF) hL hP hH hHRI hM

/-- **The Main Theorem of Part II for `ℤ[i]` from classical statements only.**
Every step of the paper's proof is machine-checked; the hypotheses are ten statements of the
literature: Landau, Prachar, Mertens for ray classes of `ℚ(i)` (lower bound), Mertens for
primes `≡ 1 mod 4` (upper bound), Mertens' product formula, the Halberstam–Richert
inequality, the fundamental lemma of the sieve, the decay of the Bessel-type integral `J`,
Hecke's equidistribution theorem for `ℚ(i)`, and the prime ideal theorem for `ℚ(i)`. One of the
ten, the fundamental lemma (`hFL`), is proved since 2 January 2027
(`LemmaRProof.fundamentalLemma_proof`), and `Summary.lean` states the theorem without it. -/
theorem mainTheoremGauss_of_literature
    (hL : Classical.LandauTheorem) (hP : Classical.PracharTheorem)
    (hH : Classical.HeckeMertensRayClasses)
    (hHRI : HRProof.HalberstamRichertInequality) (hM : HRProof.MertensOneModFour)
    (hFL : LemmaRProof.FundamentalLemma) (hMP : LemmaRProof.MertensProduct)
    (hB : LemmaRProof.BesselDecay)
    (hHecke : PropFProof.HeckeEquidistribution) (hPIT : PropFProof.GaussPrimeIdealTheorem) :
    MainTheoremGauss :=
  mainTheoremGauss_classical hL hP hH hHRI hM hFL hMP hB hHecke hPIT
    LemmaRTypeI.typeIBound LemmaRCoset.smallTypeI PropFHaar.fibreFourier

end ArithmeticRigidity.PartII.Final
