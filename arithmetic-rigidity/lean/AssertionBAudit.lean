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

-- The count at a fixed ideal, Section 22.2 (`AssertionB/FixedIdeal.lean`).
standard_only isIntegral_div_of_denIdeal_eq
standard_only denIdeal_ringEquiv_eq
standard_only isIntegral_div_of_rotation
standard_only ncard_boundedIntegers_exp_one_le
standard_only card_le_of_integral_ratios
standard_only card_rotations_of_denIdeal_le
standard_only card_rotations_of_denIdeal_le_of_height
standard_only two_mul_add_two_pow_mul_exp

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

-- The module over `E`, Section 22.3: the basis of monomials, the integral elements, the level
-- `H` (`AssertionB/ModuleOverE.lean`).
standard_only exists_eq_succ_of_monotone
standard_only monomials_mono
standard_only one_mem_monomials
standard_only mul_mem_monomials
standard_only monomials_subset_adjoin
standard_only span_monomials_eq_of_eq_succ
standard_only span_monomials_eq_adjoin
standard_only exists_monomial_basis
standard_only exists_monomial_basis_adjoin
standard_only exists_basis_card_sum_image_le
standard_only IntBounded.mono
standard_only shortRelations_mono
standard_only relSpan_mono
standard_only relSpan_le_ker
standard_only exists_stable_level_of_ratio
standard_only exists_stable_level
standard_only ClearedBy.mono
standard_only clearedBy_one
standard_only ClearedBy.mul
standard_only clearedBy_list_prod
standard_only clearedBy_of_mem_monomials
standard_only exists_integral_multiple_of_mem_monomials
standard_only clearedBy_of_rotHeight
standard_only clearedBy_of_rotHeight_algebraMap

-- Lifting the motion equation, Section 22.4 (`AssertionB/Lifting.lean`).
standard_only card_filter_mul_mem_le
standard_only card_filter_mul_mem_le_of_height
standard_only exists_long_direction
standard_only card_filter_mul_mem_le_of_progression
standard_only offsets_eq_of_witnesses
standard_only eval_lift_eq_zero
standard_only liftC_apply
standard_only liftC'_apply
standard_only intBounded_intVec
standard_only natCast_absNorm_span_singleton
standard_only exists_cofactor
standard_only exists_clearing
standard_only exists_clearing_explicit
standard_only lift_mem_relSpan
standard_only lifted_motion_equation
standard_only lifted_motion_equation_quotient
standard_only lifted_motion_equation_of_height

-- The discriminant of the basis and integer coordinates, Section 22.3
-- (`AssertionB/IntegralBasis.lean`).
standard_only abs_trace_le
standard_only exists_int_eq_trace
standard_only abs_det_le_of_rat
standard_only discrBound_nonneg
standard_only abs_traceMatrix_le
standard_only exists_discr_int
standard_only exists_int_coords
standard_only discr_eq_index_sq_mul
standard_only abs_numberField_discr_le
standard_only index_span_sq_le

-- The count of evaluations, Section 22.3 (`AssertionB/Evaluations.lean`).
standard_only exists_centred_div
standard_only mem_intBox
standard_only card_intBox
standard_only mem_prog
standard_only card_coverSet_le
standard_only prog_mul_subset
standard_only card_sum_le_prod_card
standard_only exists_finset_evaluations
standard_only evaluations_exponent_le
standard_only discrBound_le_exp
standard_only two_mul_ceil_add_one_le_exp
standard_only norm_le_of_algebraMap
standard_only exists_integral_basis
standard_only card_evaluations_le

-- Rounding in the basis, Section 22.3 (`AssertionB/Rounding.lean`).
standard_only mixedEmbedding_mem_span
standard_only span_mixedEmbedding_basis
standard_only normAtPlace_mixedEmbedding_le
standard_only norm_le_of_normAtPlace_le
standard_only exists_round
standard_only exists_round_of_heights

-- The lattice count (22.5), Section 22.3 (`AssertionB/LatticeCount.lean`).
standard_only toMixed_apply
standard_only toMixed_zero
standard_only toMixed_add
standard_only toMixed_sub
standard_only toMixed_smul
standard_only toMixed_mem_span_image
standard_only exists_coeffs_of_mem_span_image
standard_only toMixed_mem_relSpanReal
standard_only relSpanReal_eq_span_image_relSpan
standard_only InBody.of_sub_mem
standard_only evalQ_mk
standard_only mk_mem_latticeInterBody
standard_only exists_finset_span_eq_relSpan
standard_only exists_intBounded_lift
standard_only evalQ_injOn
standard_only evalQ_mapsTo
standard_only ncard_latticeInterBody_le
standard_only ncard_latticeInterBody_le_explicit
standard_only exists_level_ncard_latticeInterBody_le

-- Cramer's rule with a cleared denominator (`AssertionB/Cramer.lean`).
standard_only norm_det_le
standard_only det_mul_repr
standard_only exists_clearing_of_basis
standard_only exists_clearing_of_span

-- The long indices, Section 22.3 (`AssertionB/LongIndices.lean`).
standard_only restr_apply
standard_only restr_single
standard_only wCls_mem_longSpan
standard_only projLong_eq_zero_iff
standard_only longSpan_ne_bot
standard_only mem_span_single_iff
standard_only mk_mem_longSpan_iff
standard_only mk_mem_longSpan_iff_restr
standard_only exists_cleared_basis_projLong
standard_only clearing_bound_le_exp
standard_only exists_cleared_basis_projLong_explicit

-- The fibers of the projection and estimate (22.9), Section 22.5
-- (`AssertionB/ProjectionFibers.lean`).
standard_only image_intBox_mul_subset
standard_only card_image_intBox_mul_le
standard_only mem_zeroFiber
standard_only zero_mem_zeroFiber
standard_only zeroFiber_subset_sub
standard_only card_image_le_mul_card_zeroFiber
standard_only card_image_mul_card_sub_le_image
standard_only card_image_mul_card_sub_le
standard_only card_image_intBox_pos
standard_only card_zeroFiber_sub_le
standard_only mem_sources
standard_only card_sources_le
standard_only pow_thirtyFive_le_exp
standard_only card_sources_mul_le
standard_only evInt_apply
standard_only projInt_apply
standard_only intVec_single
standard_only projInt_eq_zero_of_evInt_eq_zero
standard_only card_image_projInt_le
standard_only card_image_projInt_le_exp
standard_only card_image_projLong_add_le
standard_only image_evInt_linearCombination
standard_only mem_sourcesProj
standard_only sourcesProj_subset_sources
standard_only card_sourcesProj_mul_le
standard_only card_sourcesProj_mul_le_of_two_witnesses

-- The coordinate that carries the denominator, Section 22.5
-- (`AssertionB/ClearedProjection.lean`).
standard_only mk_eq_sum_wCls
standard_only projLong_mk_eq_sum
standard_only smul_projLong_mk_eq_sum
standard_only clearedCoord_eq_of_projLong_eq_smul
standard_only exists_clearedCoord_ne_zero
standard_only clearedCoord_isIntegral
standard_only norm_clearedCoord_le
standard_only coordinate_bound_le_exp
standard_only exists_integral_coordinate_of_two_witnesses
standard_only exists_integral_coordinate_of_height

-- The sum over the denominators and the product (22.10), Section 22.5
-- (`AssertionB/DenominatorSum.lean`).
standard_only exists_prime_dvd_of_natCast_mem
standard_only prime_eq_of_natCast_mem
standard_only exists_smooth_mul_rough
standard_only valuation_le_one_of_isIntegral
standard_only isIntegral_of_forall_valuation_le_one
standard_only smallPlace_or_largePlace
standard_only mem_placeDen
standard_only denIdeal_le_placeDen
standard_only denIdeal_eq_inf
standard_only smallDen_eq_of_sameOrdersUpTo
standard_only natCast_mem_largeDen
standard_only sum_divisors_le_prod
standard_only two_pow_card_normalizedFactors_le
standard_only lt_absNorm_of_natCast_mem
standard_only exists_rough_ideal
standard_only normWeight_apply
standard_only normWeight_nonneg
standard_only sum_normWeight_denIdeal_le
standard_only prod_inv_one_sub_normWeight_le
standard_only sum_normWeight_denIdeal_le_exp_one
standard_only sum_rotations_normWeight_le

-- The first exceptional count for one offset pair, Section 22.5
-- (`AssertionB/NonzeroProjection.lean`).
standard_only denIdeal_eq_comap
standard_only absNorm_denIdeal_le_absNorm_denIdeal
standard_only log_absNorm_denIdeal_le_rotHeight
standard_only exp_neg_height_le
standard_only sum_card_sourcesProj_nonzero_le
standard_only card_pairs_le_sum
standard_only card_pairs_nonzero_le

-- The second exceptional count, Section 22.5: a basis among the long generators over a
-- valuation ring, and the 2 selected coordinates (`AssertionB/ValuationBasis.lean`).
standard_only exists_valuation_basis
standard_only coord_eq_of_smul_sum_eq
standard_only valuation_mul_le_one_of_smul_sum_eq
standard_only valuation_natCast_le_one
standard_only valuation_intCast_le_one
standard_only valuation_intCast_eq_one
standard_only valuation_natCast_eq_one
standard_only pow_succ_dvd_of_valuation_le_one
standard_only exists_two_coordinates

-- The integer points of a box under congruences on 2 coordinates, Section 22.5
-- (`AssertionB/BoxCongruences.lean`).
standard_only coordModulus_pos
standard_only pow_dvd_coordModulus
standard_only prod_ite_two_mul_sq
standard_only prod_coordModulus_mul_sq
standard_only card_mul_sq_le_of_congruences

-- Estimate (22.11) for one rotation, Section 22.5 (`AssertionB/ZeroProjection.lean`).
standard_only prime_of_mem_support_filter_factorization
standard_only factorization_primePart
standard_only primePart_ne_zero
standard_only factorization_primePart_of_dvd
standard_only isIntegral_absNorm_denIdeal_mul
standard_only exists_pos_isIntegral_natCast_mul
standard_only intDen_pos
standard_only isIntegral_intDen_mul
standard_only intDen_le
standard_only intDen_le_absNorm_denIdeal
standard_only intDen_le_exp_rotHeight
standard_only exists_valuation_of_minimal
standard_only exists_valuation_of_prime_dvd_intDen
standard_only mk_eq_sum_wCls_of_eq_zero
standard_only exists_modulus_smul_mk_eq
standard_only exists_modulus_card_sourcesProj_zero_le
standard_only exists_modulus_card_sourcesProj_zero_le_primePart

-- The sum over the rotations in the second count, Section 22.5
-- (`AssertionB/ZeroProjectionSum.lean`).
standard_only le_mul_rpow_mul_rpow
standard_only sum_Icc_rpow_le
standard_only primePart_dvd
standard_only not_dvd_div_primePart
standard_only card_divisors_le_two_pow
standard_only pow_card_normalizedFactors_le_absNorm
standard_only card_ideals_natCast_mem_pow_le
standard_only natCast_mem_placeDen
standard_only primePart_mem_placeDen
standard_only intDen_mem_denIdeal
standard_only denIdeal_eq_inf_three
standard_only natCast_pow_mem_placeDen
standard_only finrank_le_finrank_of_algebra
standard_only pow_thirteen_le_rpow
standard_only sum_normWeight_le_exp_one_of_pow_mem
standard_only sum_rpow_le_four_of_natCast_mem
standard_only sum_rotations_roughPart_weight_le
standard_only exp_neg_height_div_le
standard_only exists_long_index_of_finrank_pos
standard_only sum_card_sourcesProj_zero_le
standard_only card_pairs_zero_le

-- The sum over the pairs of offsets and the bound `n exp(−R^0.18)`, Section 22.5
-- (`AssertionB/ExceptionalPairs.lean`).
standard_only isLift_liftOf
standard_only eval_eq_of_isLift
standard_only intVec_single_int
standard_only card_filter_smul_mem_le
standard_only card_exceptional_offset_le
standard_only card_exceptional_le
standard_only nine_le_exp_three
standard_only four_le_exp_two
standard_only pow_le_exp_three_mul
standard_only const_mul_pow_le_pow
standard_only exceptional_saving_le
standard_only log_two_mul_sq_add_two_le
standard_only bound_one_rotation_le
standard_only bound_nonzero_le
standard_only bound_zero_le
standard_only exceptional_total_le
standard_only card_exceptional_le_exp

-- The cost of the exceptional comparisons, Section 22.6
-- (`AssertionB/ComparisonCost.lean`).
standard_only mul_rpow_le_rpow_mul_of_le
standard_only mul_rpow_le_rpow_mul
standard_only card_pass_inter_rel_domain_le
standard_only card_excComparisons_fiber_le
standard_only card_rel_matchSet_le
standard_only card_excComparisons_le
standard_only sum_card_excComparisons_le
standard_only intVec_sub
standard_only excLabels_iff
standard_only exceptional_of_excComparison
standard_only card_image_ptLabel_le
standard_only card_image_ptLabel_le_exp
standard_only sq_card_image_ptLabel_le_exp
standard_only seven_mul_sq_mul_le_cube
standard_only excComparisons_total_le
standard_only three_mul_rpow_mul_exp_le
standard_only sum_card_excComparisons_le_exp
standard_only sum_card_excComparisons_le_rpow

-- The relation (22.12) and its size, Section 22.6
-- (`AssertionB/LabelRelation.lean`).
standard_only motionSol_of_comparison
standard_only mem_rel_relLabels
standard_only card_filter_fst_relLabels_le
standard_only card_filter_snd_relLabels_le
standard_only excComparison_of_not_mem_rel
standard_only card_le_sum_card_of_forall_exists
standard_only le_rpow_of_pow_le
standard_only outside_total_le
standard_only card_monoPairs_outside_le
standard_only card_sdiff_rel_le
standard_only pairs_to_relation
standard_only pairs_to_relation_explicit
standard_only card_offsets_le_exp
standard_only rel_relLabels_large

-- Lattice points of a fractional ideal in a box, with multiplicity, Section 22.7
-- (`AssertionB/LatticePoints.lean`).
standard_only sum_measure_le_mul_of_card_le
standard_only exists_card_lt_forall_mem_vadd
standard_only exists_card_lt_lattice_of_mul_measure_lt
standard_only exists_card_lt_mem_ideal_lt
standard_only prod_pow_mult_le_of_card_le

-- The fractional ideal, the radii and the volume estimate, Section 22.7
-- (`AssertionB/IdealRadii.lean`).
standard_only normAtPlace_diagMixed
standard_only diagMixed_eq_sum
standard_only diagMixed_mem
standard_only toMixed_smul_single
standard_only inLine_mixedEmbedding_iff
standard_only inLine_one
standard_only mk_eq_sum_smul_wCls
standard_only exists_smul_wCls_eq
standard_only InLine.of_normAtPlace_le
standard_only mem_lineCoeffs
standard_only one_mem_lineCoeffs
standard_only isFractional_lineCoeffs
standard_only mem_lineIdeal
standard_only one_mem_lineIdeal
standard_only lineIdeal_ne_zero
standard_only mem_lattice_inter_longSpan_iff
standard_only prod_mk_embeddings_eq
standard_only smul_wCls_mem_latticeInterBody
standard_only prod_normAtPlace_pow_le
standard_only normAtPlace_finset_sum_le
standard_only exists_bound_of_inLine
standard_only normAtPlace_le_lineRadius
standard_only one_le_lineRadius
standard_only inLine_of_normAtPlace_lt_lineRadius
standard_only prod_lineRadius_pow_le
standard_only apply_le_mul_lineRadius
standard_only wCls_ne_zero
standard_only prod_lineRadius_le_explicit

-- The points of the box, Section 22.7, last paragraph (`AssertionB/BoxPoints.lean`).
standard_only card_eq_sum_card_rows
standard_only exists_row_card_ge
standard_only exists_row_card_ge_mul
standard_only exp_add_four_le
standard_only discr_exponent_le
standard_only finrank_longSpan_eq_one
standard_only exists_box_point
standard_only log_abs_discr_adjoin_le
standard_only log_abs_discr_adjoin_le_pow
standard_only box_exponent_le
standard_only prod_exp_mul_radii_le
standard_only box_of_relation_param
standard_only box_of_relation_explicit

-- The significant rotations, their field and its conjugation, Section 22.2, last paragraph
-- (`AssertionB/RotationField.lean`).
standard_only conj_eq_inv_of_norm_eq_one
standard_only exists_conj_mem_adjoin
standard_only emb_conjOn
standard_only emb_conjEquiv
standard_only mul_conjEquiv_eq_one
standard_only card_matchSet_eq_card_inter
standard_only mem_ratios_of_two_matches
standard_only rotField_conj
standard_only finrank_rotField_le
standard_only emb_rotConj
standard_only sigRot_spec
standard_only listedRot_spec
standard_only exists_mem_listedRot

-- The box as a property of a set of elements of a number field, and its invariance under
-- isomorphisms (`AssertionB/BoxTransport.lean`).
standard_only absNorm_map_ringOfIntegers
standard_only exists_fractionalIdeal_map
standard_only InBox.mono
standard_only InBox.map

-- Proposition 22.1, first conclusion: Sections 22.2 to 22.7 joined in the setting of
-- Section 22.1 (`AssertionB/BoxFromRotations.lean`).
standard_only long_index_arith
standard_only false_of_le_of_add_le
standard_only two_mul_le_exp_of_le
standard_only exp_pow_le_of_le_rpow_log
standard_only one_lt_mul_exp_neg
standard_only eventually_mul_log_pow_le
standard_only loss_le
standard_only degree_conditions
standard_only eventually_box_conditions
standard_only assembly_arith
standard_only sub_le_sub_of_three_le
standard_only card_pos_of_exp_le
standard_only linearCombination_intVec
standard_only ProgressionHyp.card_prog
standard_only ProgressionHyp.sizes
standard_only ProgressionHyp.exists_rep
standard_only prod_widths_le_of_short
standard_only ProgressionHyp.exists_long
standard_only PassBound.mono_right
standard_only SieveHyp.mono_right
standard_only box_of_rotations_explicit
standard_only box_of_rotations
standard_only rotField_map
standard_only coe_rotFieldEquiv
standard_only rotFieldC_numberField
standard_only rotFieldC_conj
standard_only inBox_rotFieldC
standard_only rotFieldC_subset_range
standard_only finrank_rotFieldC_le
standard_only InBox.param
standard_only AdmitsBoxCounted.admitsBoxWithField
standard_only admitsBoxCounted_of_inBox
standard_only priceBCore_iff_admitsBoxCounted
standard_only admitsBox_of_rotations
standard_only admitsBox_of_guthKatz

-- Estimate (5.3) of Section 5.1 from the theorem of Sanders, the hypotheses (22.1) from a bound
-- for the difference set, and Proposition 22.1 with that bound
-- (`AssertionB/DoublingProgression.lean`).
standard_only card_nsmul_sub_nsmul_le
standard_only sub_add_sub_eq_nsmul
standard_only add_sub_add_sub_eq_nsmul
standard_only exists_cover_of_large_subset
standard_only neg_prog
standard_only prog_sub_prog
standard_only ne_zero_of_injOn
standard_only sum_comp_of_injective
standard_only prog_comp_of_width_zero
standard_only image_sub_ringHom
standard_only SandersBR.comap
standard_only exists_progression_of_doubling
standard_only doubling_arith
standard_only exists_progression_of_doubling'
standard_only exists_progression_of_doubling_pow
standard_only exists_progressionHyp_of_doubling
standard_only admitsBox_of_doubling
standard_only admitsBox_of_guthKatz_of_sanders

-- The theorem of Guth and Katz, from the package `priceEntropy24` of ChatGPT (GPT-6.3 Astra), and
-- Proposition 22.1 with it supplied (`AssertionB/GuthKatzBound.lean`).
standard_only GuthKatzBridge.rich_motions
standard_only GuthKatzBridge.guthKatz_richMotions
standard_only guthKatz
standard_only admitsBox_of_progression
standard_only admitsBox_of_sanders

-- Section 21.5: estimate (2.10), from the same package, and the ratios of the wide generators
-- (`AssertionB/WideGenerators.lean`).
standard_only div_mem_ratioField
standard_only ratioField_le_iff
standard_only ratioField_eq_adjoin
standard_only ratioField_image_similarity
standard_only richMultipliers_subset_ratioField
standard_only exists_adjoin_richMultipliers
standard_only mem_of_card_sq_lt
standard_only mem_of_cover
standard_only mem_prog_single
standard_only ProperCover.card_prog
standard_only ProperCover.sizes
standard_only prod_short_le
standard_only ProperCover.card_le_of_short
standard_only ProperCover.cosets_le
standard_only ProperCover.ratio_mem_ratioField
standard_only exists_adjoin_wideRatios
standard_only eventually_wide_arith
standard_only exists_wide_generators

-- Section 21.4: Proposition 21.1 from the theorem of Sanders, Proposition 18.1 and the height
-- assertion of Section 21.2 (`AssertionB/HeightCompression.lean`).
standard_only exists_clear_denominator
standard_only exists_integral_similarity
standard_only prog_map
standard_only ProperCover.map
standard_only coverSize_map
standard_only prog_add_prog_subset
standard_only add_one_rpow_le
standard_only eventually_compression_arith
standard_only exists_coverHyp_of_doubling
standard_only card_sub_image_similarity_le
standard_only exists_finset_of_mem
standard_only exists_compressed
standard_only CoverHyp.mono
standard_only conjStable_ratioField
standard_only log_two_mul_le
standard_only doubling_of_half
standard_only exists_compressed_of_statements

-- Section 20.3: integral roots of an irreducible polynomial in two variables
-- (`AssertionB/IntegralRoots.lean`).
standard_only natDegree_det_le_card_mul
standard_only card_common_zeros_le
standard_only exists_local_branch
standard_only exists_auxiliary_coeffs
standard_only prod_pow_sub_le
standard_only evalEval_boxPoly
standard_only coeff_boxPoly
standard_only boxPoly_ne_zero
standard_only natDegree_boxPoly_lt
standard_only natDegree_coeff_boxPoly_le
standard_only sum_two_mul_fst
standard_only card_class_le
standard_only card_residue_pairs_le
standard_only card_integral_points_le
standard_only abs_eval_le_of_coeff_le
standard_only abs_root_le
standard_only abs_derivative_le
standard_only exists_many_primes
standard_only card_integral_roots_le_nat
standard_only exists_card_integral_roots_le

-- Section 21.1: the contents of the values of an affine form, and the scalars between two forms
-- (`AssertionB/AffineContent.lean`, `AssertionB/AffineScalars.lean`).
standard_only natCast_mem_iff
standard_only intCast_mem_iff
standard_only resChar_prime
standard_only resChar_le_absNorm
standard_only prod_absNorm_dvd
standard_only two_pow_card_primes_le
standard_only card_primes_above_le
standard_only card_mul_width_le
standard_only card_le_of_dvd_sub
standard_only card_line_le
standard_only card_le_of_line_congr
standard_only mem_vecContent
standard_only vecContent_le
standard_only const_mem_formContent
standard_only coeff_mem_formContent
standard_only formContent_le
standard_only affForm_mem
standard_only vecContent_affForm_le
standard_only affForm_sub
standard_only dvd_or_mem_mul
standard_only dvd_sub_of_hits
standard_only exists_hit_variable
standard_only mem_primeSet
standard_only mem_smallPrimes
standard_only card_le_finrank_mul_card_image
standard_only card_smallPrimes_le
standard_only sum_inv_resChar_le
standard_only sum_powersetCard_prod_le
standard_only card_le_of_line_le
standard_only minorAt_sub
standard_only minorAt_eq
standard_only card_minorAt_zero_le
standard_only card_hits_list_le
standard_only card_hits_minor_le
standard_only card_small_hits_le
standard_only prod_mem_finset_pow
standard_only card_contents_le
standard_only exists_good_points
standard_only scale_vecContent
standard_only isIntegral_div_of_vecContent
standard_only log_conjugate_bounds
standard_only natAbs_norm_le
standard_only card_scalars_le
standard_only exists_minor_of_rank
standard_only norm_affForm_le
standard_only poly_le_exp
standard_only exceptional_arith
standard_only contents_arith
standard_only exists_content_count_param
standard_only eventually_content_param
standard_only exists_content_count
standard_only exists_scalar_count

-- Sections 19.2 to 19.4: the coefficient field, the model of a list and its products, the finite
-- fibres, and Lemma 19.1 from the elimination estimate (19.2) (`AssertionB/CoefficientField.lean`,
-- `AssertionB/ShortModel.lean`, `AssertionB/FiniteFibers.lean`, `AssertionB/ZeroDivisors.lean`).
standard_only LogSize.mono
standard_only smallField_mono
standard_only mem_smallField
standard_only exists_eq_succ_of_doubling
standard_only exists_coefficientField
standard_only exists_extend_embedding
standard_only linEval_apply
standard_only prodEval_apply
standard_only prodEval_tens
standard_only exists_stable_pair
standard_only QuotCoords.map_eq_zero_of_mem
standard_only QuotCoords.map_eq_zero_iff
standard_only QuotCoords.map_of_supp
standard_only QuotCoords.map_map
standard_only QuotCoords.map_eq_iff
standard_only exists_quotCoords
standard_only tens_single_single
standard_only eq_sum_single
standard_only tens_single_mem
standard_only tens_mem_relProd
standard_only proj_tens
standard_only linEval_proj
standard_only prodEval_proj
standard_only prodEval_proj_tens
standard_only proj_eq_zero_of_prodEval
standard_only proj_eq_zero_of_linEval
standard_only exists_quotCoords_relLin
standard_only exists_quotCoords_relProd
standard_only eval_eq_zero_of_mem_span
standard_only zeros_finite_of_bounded
standard_only rankLeOne_tensC
standard_only exists_eq_tensC
standard_only linT_tensC
standard_only exists_bound_tensC
standard_only mem_zeros_fiberEqs
standard_only finite_fiber
standard_only exists_transport
standard_only finrank_adjoin_le_prod
standard_only norm_trace_le
standard_only CoeffBound.add
standard_only CoeffBound.sub
standard_only CoeffBound.sum
standard_only coeffBound_monomial
standard_only minpoly_eq_of_forall
standard_only forall_natCast_mul
standard_only isIntegral_of_forall
standard_only isIntegral_rat_of_natCast_mul
standard_only aeval_ringHom_eq_zero
standard_only false_of_algebraic_relation
standard_only eval₂_monomial_pair
standard_only totalDegree_monomial_pair_le
standard_only no_zero_divisors

-- Section 20: the bounds for factors, the elimination estimate (19.1) as a named hypothesis and
-- its consequences, the rational specializations, the polynomial factors, and Lemma 20.1
-- (`AssertionB/FactorBounds.lean`, `AssertionB/Elimination.lean`, `AssertionB/MovingProduct.lean`,
-- `AssertionB/PolynomialFactors.lean`, `AssertionB/MovingFactors.lean`).
standard_only kron_eq_sum
standard_only kron_coeff
standard_only kron_coeff_eq
standard_only natDegree_kron_le
standard_only kron_ne_zero
standard_only norm_coeff_map_int
standard_only mahlerMeasure_map_int_le
standard_only abs_coeff_le_of_dvd
standard_only factor_bounds
standard_only mahlerMeasure_pow'
standard_only mahlerMeasure_le_of_bounds
standard_only abs_coeff_mul_pow_le
standard_only integralNormalization_bounds
standard_only mul_self_eq_one_of_isUnit
standard_only exists_monic_factors
standard_only two_pow_le_exp
standard_only self_le_exp
standard_only log_factor_bound
standard_only exists_rational_specializations
standard_only eq_zero_of_forall_embedding
standard_only sum_intCoord
standard_only weilC_eval₂
standard_only sum_quadEval_weil
standard_only weilC_coeff
standard_only natDegree_weilC_le
standard_only quadEvalσ_map
standard_only weilVec_coord
standard_only quadEval_weil_eq_zero
standard_only quadEvalσ_weil_eq_zero
standard_only weilVec_injective
standard_only finite_weil_fibre
standard_only intCoord_spec
standard_only aeval_eq_zero_of_evalEval
standard_only card_weil_le
standard_only exists_weil_elimination
standard_only exists_nat_eval_ne_zero
standard_only abs_rat_root_le
standard_only exists_int_mul_rat_root
standard_only abs_eval_nat_le
standard_only exists_rat_roots_bound
standard_only elim_count_arith
standard_only one_le_weilBound
standard_only le_weilBound
standard_only small_solutions_arith
standard_only quadEvalσ_C
standard_only quadEvalk_C
standard_only exists_small_solutions
standard_only sum_eq_sum_subtype
standard_only extZero_of_not_mem
standard_only extZero_val
standard_only bil_extZero
standard_only finite_supported_fiber
standard_only sum_mpQ
standard_only sum_mpQ_inr
standard_only sum_mpL
standard_only quadEvalσ_mp_iff
standard_only quadEvalk_mp_iff
standard_only finite_mp_fibre
standard_only candVec_eval
standard_only candDen_ne_zero
standard_only candDen_eval
standard_only natDegree_candDen_le
standard_only natDegree_candVec_le
standard_only candRes_eval
standard_only natDegree_candRes_le
standard_only mem_intRoots
standard_only card_intRoots_le
standard_only mp_coord_arith
standard_only mp_total_arith
standard_only mp_card_arith
standard_only mpL_cases
standard_only exists_moving_specializations
standard_only polyM_eval₂
standard_only polyM_eval
standard_only polyM_mul
standard_only rootFree_of_gcd_eq_one
standard_only isUnit_gcd_of_rootFree
standard_only exists_primitive
standard_only rootFree_polyM
standard_only exists_const_of_rootFree
standard_only map_bilk
standard_only bilk_eq_zero
standard_only natDegree_le_vdeg
standard_only vtop_ne_zero
standard_only vtop_supp
standard_only polyM_coeff_vdeg
standard_only polyM_coeff_gt
standard_only vdeg_linVec_le
standard_only linVec_mul
standard_only polyM_linVec_coeff
standard_only polynomial_factors
standard_only bilk_smul_left
standard_only bilk_smul_right
standard_only linVec_eval
standard_only polyM_linVec_eval
standard_only linVec_eval₂
standard_only linVec_ne_zero
standard_only rootFree_Q
standard_only linProd_map
standard_only linProd_cases
standard_only bilk_linProd
standard_only bil_zero_left
standard_only bil_zero_right
standard_only linProd_noZD
standard_only mpC0_C
standard_only fibre_card_arith
standard_only exists_fibre_set
standard_only bilk_comm
standard_only bilk_zero_left
standard_only bilk_zero_right
standard_only bilk_inv_smul
standard_only linVec_eq_zero_iff
standard_only eval_eq_vtop
standard_only exists_normalize
standard_only factor_cases
standard_only mf_count_arith
standard_only mf_bound_arith
standard_only mf_mp_arith
standard_only bilk_bound
standard_only exists_moving_factors
standard_only proj_tens_eq_bilk
standard_only linEval_single
standard_only prodEval_single
standard_only proj_single_symm
standard_only eval_cases
standard_only transfer_cross
standard_only model_third
standard_only exists_moving_factors_model

-- The last paragraph of the proof (`AssertionB/Box.lean`).
standard_only isBoxData_of_bound
standard_only rpow_fifth_add_one_le
standard_only priceB_of_core

-- What remains (`AssertionB/Chain.lean`).
standard_only priceHypothesis_of_assertions
standard_only theoremC_of_assertions
standard_only corollaryE_of_assertions
standard_only erdos_fishburn_strong_large_k_of_assertions

-- Assertion A at every constant, from the same package, in the field hypothesis of `PriceB` and in
-- Goel's Proposition 3.9 (`PriceB.lean`), and the end theorems without Assertion A as a hypothesis
-- (`AssertionB/Chain.lean`).
standard_only PriceDeduction.liesInField_of_P1
standard_only liesInField_of_fewDistances
standard_only prop39_of_priceB_of_constant
standard_only goelInputA_of_priceB
standard_only priceHypothesis_of_BC
standard_only theoremC_of_BC
standard_only corollaryE_of_BC
standard_only erdos_fishburn_strong_large_k_of_BC
standard_only admitsBoxWithField_of_priceBoxIn
standard_only exists_priceP3_of_prop45
standard_only goelHypothesis_of_BC
standard_only theoremD_of_BC
standard_only corollaryE_full_of_BC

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
#print monomials
#check @span_monomials_eq_adjoin
#check @exists_monomial_basis_adjoin
#check @exists_basis_card_sum_image_le
#print IntBounded
#print shortRelations
#print relSpan
#check @exists_stable_level
#print ClearedBy
#check @exists_integral_multiple_of_mem_monomials
#check @clearedBy_of_rotHeight_algebraMap
#check @card_filter_mul_mem_le_of_height
#check @card_filter_mul_mem_le_of_progression
#print liftC
#print liftC'
#print intVec
#check @offsets_eq_of_witnesses
#check @exists_cofactor
#check @exists_clearing
#check @exists_clearing_explicit
#check @lift_mem_relSpan
#check @lifted_motion_equation
#check @lifted_motion_equation_quotient
#check @lifted_motion_equation_of_height
#print discrBound
#check @exists_discr_int
#check @exists_int_coords
#check @discr_eq_index_sq_mul
#check @abs_numberField_discr_le
#check @index_span_sq_le
#print intBox
#print prog
#print coverSet
#check @card_coverSet_le
#check @prog_mul_subset
#check @exists_finset_evaluations
#check @exists_integral_basis
#check @card_evaluations_le
#check @exists_round
#check @exists_round_of_heights
#print toMixed
#print relSpanReal
#print InBody
#print latticeInterBody
#print evalQ
#check @mk_mem_latticeInterBody
#check @exists_intBounded_lift
#check @evalQ_injOn
#check @ncard_latticeInterBody_le
#check @ncard_latticeInterBody_le_explicit
#check @exists_level_ncard_latticeInterBody_le
#check @exists_clearing_of_basis
#check @exists_clearing_of_span
#print restr
#print wCls
#print longSpan
#print projLong
#check @longSpan_ne_bot
#check @mk_mem_longSpan_iff
#check @exists_cleared_basis_projLong
#check @exists_cleared_basis_projLong_explicit
#check @card_image_intBox_mul_le
#print zeroFiber
#check @card_image_le_mul_card_zeroFiber
#check @card_image_mul_card_sub_le
#print sources
#check @card_sources_le
#check @card_sources_mul_le
#print evInt
#print projInt
#check @projInt_eq_zero_of_evInt_eq_zero
#check @card_image_projInt_le
#check @card_image_projInt_le_exp
#check @card_image_projLong_add_le
#check @image_evInt_linearCombination
#print sourcesProj
#check @mem_sourcesProj
#check @card_sourcesProj_mul_le
#check @card_sourcesProj_mul_le_of_two_witnesses
#print clearedCoord
#check @smul_projLong_mk_eq_sum
#check @clearedCoord_eq_of_projLong_eq_smul
#check @exists_clearedCoord_ne_zero
#check @exists_integral_coordinate_of_two_witnesses
#check @exists_integral_coordinate_of_height
#check @isIntegral_div_of_denIdeal_eq
#check @isIntegral_div_of_rotation
#check @card_le_of_integral_ratios
#check @card_rotations_of_denIdeal_le
#check @card_rotations_of_denIdeal_le_of_height
#print SmallPlace
#print LargePlace
#print SameOrdersUpTo
#print placeDen
#print smallDen
#print largeDen
#check @denIdeal_eq_inf
#check @smallDen_eq_of_sameOrdersUpTo
#check @natCast_mem_largeDen
#check @sum_divisors_le_prod
#check @exists_rough_ideal
#print normWeight
#check @sum_normWeight_denIdeal_le
#check @prod_inv_one_sub_normWeight_le
#check @sum_normWeight_denIdeal_le_exp_one
#check @sum_rotations_normWeight_le
#check @absNorm_denIdeal_le_absNorm_denIdeal
#check @exp_neg_height_le
#check @sum_card_sourcesProj_nonzero_le
#check @card_pairs_nonzero_le
#check @exists_valuation_basis
#check @pow_succ_dvd_of_valuation_le_one
#check @exists_two_coordinates
#print coordModulus
#check @card_mul_sq_le_of_congruences
#print primePart
#check @factorization_primePart_of_dvd
#print intDen
#check @intDen_le_exp_rotHeight
#check @exists_valuation_of_prime_dvd_intDen
#check @exists_modulus_smul_mk_eq
#check @exists_modulus_card_sourcesProj_zero_le
#check @exists_modulus_card_sourcesProj_zero_le_primePart
#check @le_mul_rpow_mul_rpow
#check @sum_Icc_rpow_le
#check @card_ideals_natCast_mem_pow_le
#print PlaceAbove
#check @primePart_mem_placeDen
#check @denIdeal_eq_inf_three
#check @natCast_pow_mem_placeDen
#check @sum_normWeight_le_exp_one_of_pow_mem
#check @sum_rpow_le_four_of_natCast_mem
#check @sum_rotations_roughPart_weight_le
#check @sum_card_sourcesProj_zero_le
#check @card_pairs_zero_le
#print MotionSol
#print IsLift
#print Exceptional
#print liftOf
#check @isLift_liftOf
#check @eval_eq_of_isLift
#check @card_filter_smul_mem_le
#check @card_exceptional_offset_le
#check @card_exceptional_le
#check @exceptional_saving_le
#check @exceptional_total_le
#check @card_exceptional_le_exp
#check @card_pass_inter_rel_domain_le
#print excComparisons
#check @card_excComparisons_le
#check @sum_card_excComparisons_le
#print ProjSpace
#print ptLabel
#print ExcComparison
#print ExcLabels
#check @excLabels_iff
#check @exceptional_of_excComparison
#check @card_image_ptLabel_le
#check @sq_card_image_ptLabel_le_exp
#check @excComparisons_total_le
#check @three_mul_rpow_mul_exp_le
#check @sum_card_excComparisons_le_exp
#check @sum_card_excComparisons_le_rpow
#check @motionSol_of_comparison
#print RelLabel
#print relLabels
#check @mem_rel_relLabels
#check @card_filter_fst_relLabels_le
#check @card_filter_snd_relLabels_le
#check @excComparison_of_not_mem_rel
#print Listed
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @card_monoPairs_outside_le
#check @card_sdiff_rel_le
#check @pairs_to_relation
#check @pairs_to_relation_explicit
#check @card_offsets_le_exp
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @rel_relLabels_large
#check @exists_card_lt_forall_mem_vadd
#check @exists_card_lt_lattice_of_mul_measure_lt
#check @exists_card_lt_mem_ideal_lt
#check @prod_pow_mult_le_of_card_le
#print lineCoeffs
#print lineIdeal
#check @isFractional_lineCoeffs
#check @one_mem_lineIdeal
#check @mem_lattice_inter_longSpan_iff
#print InLine
#check @InLine.of_normAtPlace_le
#check @exists_bound_of_inLine
#print lineRadius
#check @normAtPlace_le_lineRadius
#check @one_le_lineRadius
#check @inLine_of_normAtPlace_lt_lineRadius
#check @prod_normAtPlace_pow_le
#check @prod_lineRadius_pow_le
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @prod_lineRadius_le_explicit
#check @apply_le_mul_lineRadius
#check @card_eq_sum_card_rows
#check @exists_row_card_ge
#check @exists_row_card_ge_mul
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_box_point
#check @log_abs_discr_adjoin_le
#check @log_abs_discr_adjoin_le_pow
#check @prod_exp_mul_radii_le
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @box_of_relation_param
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @box_of_relation_explicit
#check @exists_conj_mem_adjoin
#print sigRot
#print rotField
#check @rotField_conj
#print rotConj
#check @emb_rotConj
#check @sigRot_spec
#print listedRot
#check @listedRot_spec
#check @exists_mem_listedRot
#print InBox
#check @exists_fractionalIdeal_map
#check @InBox.map
#print ProgressionHyp
#check @ProgressionHyp.sizes
#check @ProgressionHyp.exists_rep
#check @ProgressionHyp.exists_long
#print GuthKatz
#print SieveHyp
#check @eventually_box_conditions
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @box_of_rotations_explicit
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @box_of_rotations
#print rotFieldC
#check @rotFieldEquiv
#check @coe_rotFieldEquiv
#check @rotFieldC_conj
#check @rotFieldC_subset_range
#check @finrank_rotFieldC_le
#check @inBox_rotFieldC
#check @InBox.param
#print AdmitsBoxCounted
#check @AdmitsBoxCounted.admitsBoxWithField
#check @admitsBoxCounted_of_inBox
#check @priceBCore_iff_admitsBoxCounted
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @admitsBox_of_rotations
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @admitsBox_of_guthKatz
#print SandersBR
#print Sanders
#check @SandersBR.comap
#check @card_nsmul_sub_nsmul_le
#check @exists_cover_of_large_subset
#check @neg_prog
#check @prog_sub_prog
#check @ne_zero_of_injOn
#check @prog_comp_of_width_zero
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_progression_of_doubling
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_progression_of_doubling'
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_progression_of_doubling_pow
#check @exists_progressionHyp_of_doubling
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @admitsBox_of_doubling
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @admitsBox_of_guthKatz_of_sanders
#check @guthKatz
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @admitsBox_of_progression
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @admitsBox_of_sanders
#print ratioField
#check @ratioField_le_iff
#check @ratioField_eq_adjoin
#check @ratioField_image_similarity
#print richMultipliers
#check @exists_adjoin_richMultipliers
#check @mem_of_card_sq_lt
#check @mem_of_cover
#print ProperCover
#print coverSize
#check @ProperCover.card_le_of_short
#check @ProperCover.cosets_le
#check @ProperCover.ratio_mem_ratioField
#print wideRatios
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_adjoin_wideRatios
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_wide_generators
#check @exists_clear_denominator
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_integral_similarity
#check @prog_map
#check @ProperCover.map
#check @coverSize_map
#print SmallDifferenceSets
#print CoverHyp
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#print HeightsFromCover
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#print Compressed
#check @exists_coverHyp_of_doubling
#check @conjStable_ratioField
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_compressed_of_statements
#check @card_common_zeros_le
#check @exists_local_branch
#check @exists_auxiliary_coeffs
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @card_class_le
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @card_integral_points_le
#check @exists_many_primes
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @card_integral_roots_le_nat
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_card_integral_roots_le
#print resChar
#print affForm
#print vecContent
#print formContent
#print Hit
#check @two_pow_card_primes_le
#check @card_primes_above_le
#check @card_le_of_line_congr
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_hit_variable
#print primeSet
#print smallPrimes
#check @sum_inv_resChar_le
#check @sum_powersetCard_prod_le
#print minorAt
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_good_points
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @card_contents_le
#check @isIntegral_div_of_vecContent
#check @log_conjugate_bounds
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @card_scalars_le
#print coeffVectors
#check @exists_minor_of_rank
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_content_count_param
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_content_count
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_scalar_count
#print LogSize
#print smallField
#check @exists_coefficientField
#print relLin
#print relProd
#print QuotCoords
#check @exists_stable_pair
#check @exists_quotCoords_relLin
#check @exists_quotCoords_relProd
#check @proj_eq_zero_of_prodEval
#check @zeros_finite_of_bounded
#check @finite_fiber
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#print SmallSolutions
#print zdBound
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @false_of_algebraic_relation
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @no_zero_divisors
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#print EliminationEstimate
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_rational_specializations
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_weil_elimination
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_small_solutions
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_moving_specializations
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @polynomial_factors
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_moving_factors
set_option pp.deepTerms true in
set_option pp.maxSteps 1000000 in
#check @exists_moving_factors_model
#check @priceB_of_core
#check @erdos_fishburn_strong_large_k_of_assertions
#check @liesInField_of_fewDistances
#check @prop39_of_priceB_of_constant
#check @goelInputA_of_priceB
#check @erdos_fishburn_strong_large_k_of_BC
#check @exists_priceP3_of_prop45
#check @theoremD_of_BC
#check @corollaryE_full_of_BC
