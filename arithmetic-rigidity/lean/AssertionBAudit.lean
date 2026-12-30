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

-- Estimate (22.4) of Section 22.2 with explicit constants, and the final step of
-- Section 25.2 (`AssertionB/Overlap.lean`).
standard_only SmallFree.mono
standard_only smallFree_one
standard_only smallFree_of_le_norm
standard_only rotSum_card_le
standard_only rotPt_succ
standard_only rotPt_mem
standard_only pow_le_card_rotSum
standard_only le_of_forall_pow_le_pow_mul
standard_only overlap_pow_le
standard_only mem_denIdeal
standard_only denIdeal_ne_bot
standard_only absNorm_denIdeal_le
standard_only smallFree_of_pow_le_absNorm
standard_only rotHeight_nonneg
standard_only exists_smallFree_of_height
standard_only overlap_le_of_height
standard_only overlap_le_of_height'
standard_only card_ratioPairs_le
standard_only card_ratioPairs_le_of_height
standard_only card_sub_sub_sub_le
standard_only card_ratioPairs_le_of_kappa
standard_only sum_card_ratioPairs_le
standard_only sum_card_ratioPairs_le_explicit

-- The number of elements of bounded height, Section 22.2 (`AssertionB/HeightCount.lean`).
standard_only boundedIntegers_finite
standard_only ncard_boundedIntegers_le
standard_only height_subset
standard_only height_finite
standard_only ncard_height_le_mul
standard_only ncard_height_le

-- The omissions of Section 22.2 (`AssertionB/SmallMatches.lean`).
standard_only sum_card_matchSet_le
standard_only card_fiber_le
standard_only mul_rpow_le_of_le
standard_only card_smallComparisons_le
standard_only sum_card_largeComparisons_le
standard_only card_passComparisons_le
standard_only sum_card_smallComparisons_le
standard_only omission_small_matches
standard_only small_height_cost

-- The sum of squares from the bound of Guth and Katz (`AssertionB/RichMotions.lean`).
standard_only sum_sq_le_of_tail_dyadic
standard_only sum_sq_le_of_tail
standard_only card_matchSet_image
standard_only sum_sq_matchSet_le_of_tail
standard_only small_height_cost_of_tail

-- Sums of rotated copies of the progression, Section 22.3 (`AssertionB/RotatedSums.lean`).
standard_only card_sub_image_mul_card_inter_le
standard_only card_sub_image_mul_le
standard_only card_image_sub_image_mul_le
standard_only card_sub_image_prod_le
standard_only card_biUnion_sub_le
standard_only sum_image_subset
standard_only card_sum_image_le
standard_only card_sub_image_le_of_overlap
standard_only card_sum_image_le_of_overlap
standard_only card_sum_image_le_explicit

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
#print SmallFree
#print denIdeal
#print rotHeight
#print ratioPairs
#check @overlap_pow_le
#check @exists_smallFree_of_height
#check @overlap_le_of_height
#check @overlap_le_of_height'
#check @card_ratioPairs_le_of_kappa
#check @sum_card_ratioPairs_le_explicit
#print boundedIntegers
#print matchSet
#print smallComparisons
#print largeComparisons
#check @ncard_height_le
#check @card_smallComparisons_le
#check @omission_small_matches
#check @sum_card_largeComparisons_le
#check @small_height_cost
#print RichMotionTail
#check @sum_sq_le_of_tail
#check @sum_sq_matchSet_le_of_tail
#check @small_height_cost_of_tail
#check @card_sum_image_le
#check @card_sum_image_le_of_overlap
#check @card_sum_image_le_explicit
#check @priceB_of_core
#check @erdos_fishburn_strong_large_k_of_assertions
