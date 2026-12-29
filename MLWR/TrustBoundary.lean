module

public import MLWR.Meta.AxiomCheck
public import MLWR.Power2Ring
public import MLWR.ParityInvisibility
public import MLWR.SearchReduction
public import MLWR.Barriers

/-!
# Trust boundary census for `MLWR`

Pins the exact axiom and computability footprint of every deliverable theorem and computable
reduction definition in `MLWR`. Checked on every build by `MLWR.CensusCheck`
(`assert_endpoint_census`) and `scripts/check_endpoint_census.sh`.
-/

/-! ## `MLWR.Power2Ring` -/

assert_axioms MLWR.Rq
assert_axioms MLWR.coeffEquiv
assert_axioms MLWR.epsHom
assert_axioms MLWR.secretIdeal
assert_axioms MLWR.isGoodSecret
assert_axioms MLWR.card_Rq
assert_axioms MLWR.epsHom_coeff_sum
assert_axioms MLWR.mem_span_two_iff_even_coeffs
assert_axioms MLWR.two_mem_span_X_sub_one
assert_axioms MLWR.ker_epsHom_eq_span_X_sub_one
assert_axioms MLWR.isUnit_iff_epsHom_eq_one
assert_axioms MLWR.X_sub_one_pow_eq_two_mul_unit
assert_axioms MLWR.isGoodSecret_iff_exists_odd_coeff
assert_axioms MLWR.two_mem_secretIdeal_of_isGoodSecret

/-! ## `MLWR.ParityInvisibility` -/

assert_computable MLWR.roundFloor
assert_computable MLWR.roundNear
assert_computable MLWR.intraBinOffset
assert_computable MLWR.finsetAvg +choice
assert_axioms MLWR.CoordReflectInvariant
assert_axioms MLWR.roundNear_eq_floor_add
assert_axioms MLWR.roundFloor_add_int_eq_iff
assert_axioms MLWR.roundNear_add_int_eq_iff
assert_axioms MLWR.inner_prod_pushforward_uniform
assert_axioms MLWR.parity_invisibility_general
assert_axioms MLWR.parity_invisibility_prod
assert_axioms MLWR.modK_ideal_contains_two
assert_axioms MLWR.parity_invisibility_rq_ideal

/-! ## `MLWR.SearchReduction` -/

assert_axioms MLWR.NoisePMF
assert_axioms MLWR.SecretPMF
assert_axioms MLWR.pBad
assert_axioms MLWR.advMLWR
assert_axioms MLWR.advMLWE
assert_computable MLWR.noiseToInt
assert_computable MLWR.noiseCoeffPMF +choice
assert_computable MLWR.roundShift
assert_computable MLWR.roundAdv +choice
assert_computable MLWR.pStay +choice
assert_computable MLWR.rhoAlpha +choice
assert_computable MLWR.cbd1 +choice
assert_computable MLWR.cbd4 +choice
assert_axioms MLWR.pStay_ge_half_one_add_zero
assert_axioms MLWR.pStay_pos_of_two_mul_le
assert_axioms MLWR.pStay_pos_of_zero_pos
assert_axioms MLWR.pStay_reflect_symm
assert_axioms MLWR.holder_rat_restricted
assert_axioms MLWR.cbd1_optimal_minEntropy_ge_one
assert_axioms MLWR.rho4_cbd1_K8_eq
assert_axioms MLWR.rho4_cbd1_K8_pow_768_le
assert_axioms MLWR.rho4_cbd1_K8_pow_1792_le
assert_axioms MLWR.rho4_cbd1_K8_pow_2048_le
assert_axioms MLWR.pBad_eq_two_pow_neg_of_even_half
assert_axioms MLWR.pBad_cbd1_eq
assert_axioms MLWR.pBad_cbd4_eq
assert_axioms MLWR.roundShift_eq_roundFloor
assert_axioms MLWR.roundShift_two_pow_sub_one_eq_roundNear
assert_axioms MLWR.roundShift_add_int_eq_of_stay
assert_axioms MLWR.pStay_eq_roundShift_stayProb
assert_axioms MLWR.search_mlwe_to_mlwr_prob_le
assert_axioms MLWR.search_mlwe_to_mlwr_prob_le_of_two_mul_le
assert_axioms MLWR.kopis768_pk_search_mlwr_capstone
assert_axioms MLWR.kopis_rank7_K8_search_mlwr_capstone
assert_axioms MLWR.kopis_rank8_K8_search_mlwr_capstone

/-! ## `MLWR.Barriers` -/

assert_computable MLWR.filterZAlpha +choice
assert_computable MLWR.kernelZAlphaShift +choice
assert_computable MLWR.completeKernel +choice
assert_computable MLWR.W_bin05_K8 +choice
assert_computable MLWR.yStar_bin05_K8
assert_computable MLWR.T_floor
assert_computable MLWR.T_rand +choice
assert_computable MLWR.noiseStayMatrix +choice
assert_axioms MLWR.completeKernel_nonneg
assert_axioms MLWR.completeKernel_sum_eq_one
assert_axioms MLWR.completeKernel_acceptMean_eq_one
assert_axioms MLWR.le_completeKernel
assert_axioms MLWR.single_ring_filter_renyi_lower_bound
assert_axioms MLWR.single_ring_kernel_renyi_lower_bound
assert_axioms MLWR.single_ring_kernel_renyi_lower_bound_shift
assert_axioms MLWR.kronecker_tensorization_floor
assert_axioms MLWR.bin05_randomized_rounding_beats_floor_capstone
assert_axioms MLWR.sum_noiseStayMatrix_eq_pStay
assert_axioms MLWR.filterZAlpha_noiseStayMatrix_one_eq_rhoAlpha_pow
assert_axioms MLWR.single_ring_filter_rhoAlpha_lower_bound
assert_axioms MLWR.kronecker_tensorization_floor_bin05_K8
