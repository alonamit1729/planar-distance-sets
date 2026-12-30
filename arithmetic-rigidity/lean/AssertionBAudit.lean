import ArithmeticRigidity

/- What is proved in Lean of the proof of Price's Assertion B (folder
`ArithmeticRigidity/AssertionB/`), and what the route through Price's manuscript to the
Erdős-Fishburn conjecture for large `k` still assumes. Not part of the library. Run
`lake env lean AssertionBAudit.lean` after `lake build`; the output is `AssertionBAudit.log`.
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

open ArithmeticRigidity ArithmeticRigidity.AssertionB

-- The statement to target, and the deductions from it (`PriceB.lean`).
standard_only PriceB.mono
standard_only priceP2_of_priceB
standard_only priceBoxIn_of_admitsBoxWithField
standard_only prop39_of_priceB

-- The count of Section 22.6 (`AssertionB/PairsToPoints.lean`).
standard_only card_inter_rel
standard_only card_rel
standard_only sum_card_cls_le
standard_only card_pass_inter_rel_le
standard_only sq_card_le_card_image_mul
standard_only outside_le
standard_only exists_card_rel_le
standard_only pairs_to_points
standard_only pairs_to_points_coloured
standard_only PassBound.on_classes
standard_only error_small_classes
standard_only error_medium_classes
standard_only pairs_to_points_explicit
standard_only tendsto_error

-- The cut and the colours of Section 25.6 (`AssertionB/Cut.lean`).
standard_only card_filter_lt_le
standard_only card_kept_ge
standard_only card_colours_le
standard_only two_rpow_le_rpow_iff
standard_only two_pow_le_rpow
standard_only card_colours_le_rpow
standard_only colour_condition_5770
standard_only colour_condition_5771
standard_only colour_condition_retuned
standard_only pairs_to_points_after_cut

-- The last paragraph of the proof (`AssertionB/Box.lean`).
standard_only isBoxData_of_bound
standard_only rpow_fifth_add_one_le
standard_only priceB_of_core

-- What remains (`AssertionB/Chain.lean`).
standard_only priceHypothesis_of_assertions
standard_only theoremC_of_assertions
standard_only corollaryE_of_assertions
standard_only erdos_fishburn_strong_large_k_of_assertions

-- The statements.
#print PriceB
#print PriceBCore
#check @pairs_to_points_explicit
#check @pairs_to_points_after_cut
#check @card_kept_ge
#check @card_colours_le_rpow
#check @two_rpow_le_rpow_iff
#check @colour_condition_5770
#check @colour_condition_5771
#check @colour_condition_retuned
#check @priceB_of_core
#check @erdos_fishburn_strong_large_k_of_assertions
