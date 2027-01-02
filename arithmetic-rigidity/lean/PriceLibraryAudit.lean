import PriceLibrary

/- What the library `PriceLibrary` proves from Price's Lean library extended to every ratio bound
(the package `erdos89` in `../price-library/every-ratio-4.37.1/`), and what Theorems C and D and
Corollary E still assume. Not part of the library. Run `lake env lean PriceLibraryAudit.lean`
after `lake build`; the output is `PriceLibraryAudit.log`. `standard_only` fails on any axiom other
than `propext`, `Classical.choice`, `Quot.sound`, in particular on `sorryAx`; it is the command of
`GoelAudit.lean`. `same_statement` fails unless the two theorems have the same statement, as Lean
expressions. -/

open Lean Elab Command

elab "standard_only " n:ident : command => do
  let decl ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on unexpected axiom {ax}"
  logInfo m!"PASS {decl} {axioms}"

elab "same_statement " a:ident b:ident : command => do
  let ca ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo a
  let cb ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo b
  let env ← getEnv
  let some ia := env.find? ca | throwError "unknown {ca}"
  let some ib := env.find? cb | throwError "unknown {cb}"
  unless ia.type == ib.type do
    throwError "{ca} and {cb} have different statements"
  logInfo m!"SAME STATEMENT {ca} {cb}"

open ArithmeticRigidity

-- Price's theorems in the port to Lean 4.37.1: his main theorem, and Assertions B and C at every
-- ratio bound as the bridges use them.
standard_only Erdos89.erdos_89
standard_only Erdos89.box_improvement_fixed
standard_only Erdos89.first_box_all

-- The statements that this project assumed, proved. The first two are the statements of the two
-- `sorry`s `price_P2_P3` (`ArithmeticRigidity/Price.lean`) and `goel_inputs_a`
-- (`ArithmeticRigidity/GoelBridge.lean`).
same_statement price_P2_P3 PriceLibrary.price_P2_P3
same_statement goel_inputs_a PriceLibrary.goelInputA
standard_only PriceLibrary.price_P2_P3
standard_only PriceLibrary.goelInputA
standard_only PriceLibrary.priceB
standard_only PriceCBridge.prop45
standard_only PriceLibrary.price_hypothesis
standard_only PriceLibrary.goelHypothesis

-- Theorems C and D, the spectrum theorem and Corollary E from the classical statements cited from the
-- literature (`Asm5.Remaining5`) and, for the statements about constants and Corollary E, Bernays'
-- theorem.
standard_only PriceLibrary.theoremC
standard_only PriceLibrary.theoremD
standard_only PriceLibrary.theoremD_full
standard_only PriceLibrary.spectrum
standard_only PriceLibrary.corollaryE
standard_only PriceLibrary.erdos_fishburn_strong_large_k

-- The statements, as Lean prints them.
#check @price_P2_P3
#check @goel_inputs_a
#check @PriceLibrary.priceB
#check @PriceCBridge.prop45
#check @PriceLibrary.theoremC
#check @PriceLibrary.theoremD
#check @PriceLibrary.erdos_fishburn_strong_large_k
