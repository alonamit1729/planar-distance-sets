import ArithmeticRigidity
import Mathlib.Util.PrintSorries

/- Price's Assertion A in this library: the theorems of ChatGPT (GPT-6.3 Astra)'s Lean package
`priceEntropy24` (folder `../assertion-a/extended` of this repository) that the library uses, their
translation into our vocabulary (`ArithmeticRigidity/AssertionA.lean`), and what the route through
Price's manuscript still assumes now that (P1) is proved. Not part of the library. Run
`lake env lean AssertionAAudit.lean` after `lake build`; the output is `AssertionAAudit.log`.
`standard_only` fails on any axiom other than `propext`, `Classical.choice`, `Quot.sound`, in
particular on `sorryAx`. It is the command of `GoelAudit.lean`. -/

open Lean Elab Command

elab "standard_only " n:ident : command => do
  let decl ← liftCoreM <| Lean.Elab.realizeGlobalConstNoOverloadWithInfo n
  let axioms ← Lean.collectAxioms decl
  for ax in axioms do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
      throwError "{decl} depends on unexpected axiom {ax}"
  logInfo m!"PASS {decl} {axioms}"

namespace ArithmeticRigidity

/-- Theorem C of the paper (rigidity below `0.9 c_□`) from the route of `AssertionB/Chain.lean`
with Assertion A supplied. Of that file's five named hypotheses four are left: the classical
list, the core of Assertion B and Assertion C. -/
theorem audit_theoremC (h : Asm5.Remaining5) (hB : AssertionB.PriceBCore (9 / 10)) {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (h3 : PriceP3 δ₀) : RigidityBelow' (0.9 * cSq) :=
  AssertionB.theoremC_of_assertions h price_P1 hB hδ₀ h3

/-- The strong conjecture of Erdős and Fishburn for all sufficiently large `k`, from the same
route with Assertion A supplied: the classical list, Bernays's theorem, the core of Assertion B
and Assertion C are left. -/
theorem audit_erdos_fishburn (h : Asm5.Remaining5) (hBer : PartI.BernaysTheorem)
    (hB : AssertionB.PriceBCore (9 / 10)) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (h3 : PriceP3 δ₀) :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ P : Finset ℂ, D P = k →
      (∀ Q : Finset ℂ, D Q = k → Q.card ≤ P.card) → SimilarToSubsetOfTriLattice P :=
  AssertionB.erdos_fishburn_strong_large_k_of_assertions h hBer price_P1 hB hδ₀ h3

end ArithmeticRigidity

open ArithmeticRigidity

-- The package's theorems: Assertion A for normalized families of points, as printed and at the
-- exponent 9/20 (`Application/PriceObstruction.lean`), and for arbitrary finite sets after a
-- similarity (`Application/PriceDegree.lean`).
standard_only PriceEntropy.normalized_degree
standard_only PriceEntropy.normalized_degree_nine_twentieths
standard_only PriceEntropy.assertion_A
standard_only PriceEntropy.assertion_A_nine_twentieths

-- The translation into the vocabulary of this library (`ArithmeticRigidity/AssertionA.lean`).
standard_only AssertionA.segmentLengths_coe
standard_only AssertionA.mem_adjoin_iff_mem_closure
standard_only AssertionA.of_normalized_degree
standard_only AssertionA.as_printed
standard_only AssertionA.nine_twentieths
standard_only AssertionA.every_constant

-- (P1) of the paper (`ArithmeticRigidity/Price.lean`), and the route with (P1) supplied.
standard_only price_P1
standard_only audit_theoremC
standard_only audit_erdos_fishburn

-- The statements, as Lean prints them.
#print PriceP1
#check @price_P1
#check @AssertionA.as_printed
#check @AssertionA.nine_twentieths
#check @AssertionA.every_constant
#check @PriceEntropy.normalized_degree
#check @PriceEntropy.normalized_degree_nine_twentieths
#check @PriceEntropy.assertion_A
#check @PriceEntropy.assertion_A_nine_twentieths
#check @audit_theoremC
#check @audit_erdos_fishburn

-- What Hypothesis P of the paper still assumes in this library: Assertions B and C.
#print axioms price_hypothesis
#print sorries price_hypothesis
