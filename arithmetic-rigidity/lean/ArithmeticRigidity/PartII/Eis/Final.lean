import ArithmeticRigidity.PartII.Eis.Assembly
import ArithmeticRigidity.PartII.Eis.FibreSumsProofs
import ArithmeticRigidity.PartII.Eis.Reduction
import ArithmeticRigidity.PartII.Eis.HRProof
import ArithmeticRigidity.PartII.BrunnMinkowski

/-!
# Part II: the Main Theorem for `ℤ[ω]`, final assembled form

`mainTheoremEisenstein_final` deduces the Main Theorem of Part II for the Eisenstein integers
(`MainTheoremEisenstein = MainTheoremFor triLattice cTri` of `Reduction.lean`) from

* two results of the paper, in their `ℤ[ω]` form: Lemma R (`Eis.FibreSums.LemmaR`, `ds:lem:R`,
  the sieve estimate of Section 5) and Proposition F (`Eis.Fibres.PropositionF`, `ds:prop:F`,
  Section 6); they are hypotheses here, so that this file does not depend on the files in which
  they are being proved;
* five classical statements: Landau's theorem and Prachar's theorem for the Loeschian numbers,
  Mertens' theorem for ray classes of `ℚ(ω)` (lower bound), the upper bound of Mertens for the
  primes `≡ 1 (mod 3)`, and the Halberstam–Richert inequality (the same statement as for
  `ℤ[i]`, it does not mention the ring).

Everything else in Sections 2 to 7 for `ℤ[ω]`, including Brunn–Minkowski in the plane, is proved:
Section 7 in `Eis/MainProofCounting.lean`, `Eis/MainProof.lean`, the bridges in
`Eis/Assembly.lean`.

All the hypotheses are the Eisenstein statements (`Eis.` namespaces); the only ring-independent
one is `HRProof.HalberstamRichertInequality`.
-/

namespace ArithmeticRigidity.PartII.Eis.Final

open ArithmeticRigidity ArithmeticRigidity.PartII

/-- **The Main Theorem of Part II for `ℤ[ω]`**, from Lemma R and Proposition F for `ℤ[ω]` and
five classical statements. -/
theorem mainTheoremEisenstein_final
    (hR : Eis.FibreSums.LemmaR) (hF : Eis.Fibres.PropositionF)
    (hL : Eis.Classical.LandauTheorem) (hP : Eis.Classical.PracharTheorem)
    (hH : Eis.Classical.HeckeMertensRayClasses)
    (hHRI : PartII.HRProof.HalberstamRichertInequality)
    (hM : Eis.HRProof.MertensOneModThree) :
    MainTheoremEisenstein :=
  Eis.Assembly.mainTheoremEisenstein_assembled
    (Eis.FibreSums.thmE_of_lemR_classical hR
      (Eis.HRProof.halberstamRichertLemma_of hHRI hM hL) hL hH)
    hF Eis.RedProof.reductionLemma_proof hL hP BM.brunnMinkowskiPlane_proof

/-- The same with Theorem E (`ds:thm:E` for `ℤ[ω]`) in place of Lemma R and of the classical
statements used only in its proof. -/
theorem mainTheoremEisenstein_of_thmE
    (hE : Eis.FibreSums.TheoremE) (hF : Eis.Fibres.PropositionF)
    (hL : Eis.Classical.LandauTheorem) (hP : Eis.Classical.PracharTheorem) :
    MainTheoremEisenstein :=
  Eis.Assembly.mainTheoremEisenstein_assembled hE hF Eis.RedProof.reductionLemma_proof hL hP
    BM.brunnMinkowskiPlane_proof

end ArithmeticRigidity.PartII.Eis.Final
