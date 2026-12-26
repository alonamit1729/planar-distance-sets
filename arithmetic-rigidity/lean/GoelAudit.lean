import ArithmeticRigidity
import Mathlib.Util.PrintSorries

/- What rests on D. Goel's Lean proof of his Theorem 5.6, and what is still assumed after it.
Not part of the library. Run `lake env lean GoelAudit.lean` after `lake build`; the output is
`GoelAudit.log`. `standard_only` fails on any axiom other than `propext`, `Classical.choice`,
`Quot.sound`, in particular on `sorryAx`. Adapted from an audit file written by ChatGPT. -/

open Lean Elab Command

elab "standard_only " n:ident : command => do
  let decl ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on unexpected axiom {ax}"
  logInfo m!"PASS {decl} {axioms}"

namespace ArithmeticRigidity

/-- Theorem D (rigidity below `c_□`) from Goel's Propositions 3.9 and 4.5 and the classical
literature list `Asm5.Remaining5`. -/
theorem audit_theoremD (h : Asm5.Remaining5) (ha : GoelInputA) : RigidityBelow cSq :=
  Asm5.theoremD_of_literature h (goel_structure_of_inputA ha)

/-- Corollary E, first statement (Erdős-Fishburn for large `k`, with the proportion), from the
same inputs and Bernays' theorem. -/
theorem audit_corollaryE (h : Asm5.Remaining5) (ha : GoelInputA) (hB : PartI.BernaysTheorem) :
    ∀ ϑ : ℝ, cTri / cSq < ϑ → PartI.CorollaryEMain ϑ :=
  (Asm4.corollaryE_full_of_remaining (Asm5.remaining4 h) (goel_structure_of_inputA ha) hB).1

end ArithmeticRigidity

open ArithmeticRigidity

standard_only PlanarDistinctDistances.mertens_split_primes_quad
standard_only PlanarDistinctDistances.thm_5_6_tail
standard_only goel_input_52
standard_only goel_input_56
standard_only goel_inputs_b
standard_only goelHypothesis_of_inputs
standard_only goel_structure_of_inputA
standard_only theoremD_of_inputs
standard_only corollaryE_of_inputs
standard_only audit_theoremD
standard_only audit_corollaryE

-- The statement proved, and the statement of Goel's it comes from.
#print GoelInput56
#check @PlanarDistinctDistances.thm_5_6_tail
#check @audit_theoremD
#check @audit_corollaryE

-- The closed forms, which still contain `sorry`: the inputs that remain in this chain.
#print axioms goel_structure_theorem
#print sorries goel_structure_theorem
#print sorries theoremD
#print sorries erdos_fishburn_strong_large_k
