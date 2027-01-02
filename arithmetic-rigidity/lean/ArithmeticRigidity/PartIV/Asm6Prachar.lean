import ArithmeticRigidity.PartIV.Asm5Main
import ArithmeticRigidity.PartII.Eis.PracharFinal

/-!
# Prachar's formula for `ℤ[ω]` is no longer a hypothesis

`PartII.Eis.pracharTheorem_of_delange` proves `Eis.Classical.PracharTheorem` (Loeschian numbers
in reduced residue classes, all moduli) from Delange's Tauberian theorem for the exponent `1/2`
(`PartII.Classical.DelangeTauberianHalf`; Tenenbaum, Theorem II.7.28) and Mathlib's results on
Dirichlet `L`-functions. This file restates the list of classical statements for `ℤ[ω]` with
Delange's theorem in place of Prachar's formula.

Since 2 January 2027 the list of the final theorems, `Asm5.Remaining5`, leaves Prachar's formula
out itself: it states Delange's theorem in the general form `PartIV.EQ.Delange`, and
`PartIV.EQ.delangeTauberianHalf_of_delange` gives the exponent `1/2`
(`Asm5.EisLiterature5.toEisLiterature` in `Asm5Main.lean`). `EisLiterature6` is kept for
reference.
-/

namespace ArithmeticRigidity

open PartII

/-- The classical statements used for `ℤ[ω]`, with Delange's theorem in place of Prachar's
formula. -/
structure EisLiterature6 : Prop where
  landau : Eis.Classical.LandauTheorem
  delange : Classical.DelangeTauberianHalf
  heckeMertens : Eis.Classical.HeckeMertensRayClasses
  mertens3 : Eis.HRProof.MertensOneModThree
  hecke : Eis.PropFProof.HeckeEquidistribution
  pit : Eis.PropFProof.EisPrimeIdealTheorem

theorem EisLiterature6.toEisLiterature (h : EisLiterature6) : EisLiterature where
  landau := h.landau
  prachar := Eis.pracharTheorem_of_delange h.delange
  heckeMertens := h.heckeMertens
  mertens3 := h.mertens3
  hecke := h.hecke
  pit := h.pit

end ArithmeticRigidity

section AxiomCheck
open ArithmeticRigidity
#print axioms PartII.Eis.pracharTheorem_of_delange
#print axioms EisLiterature6.toEisLiterature
end AxiomCheck
