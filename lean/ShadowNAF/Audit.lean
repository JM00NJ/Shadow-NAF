-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (c) 2026 Erenay Ozkan (JM00NJ / Vesqer)
import ShadowNAF

-- Core
#print axioms ShadowNAF.B4_Q_Sigma0_complement
#print axioms ShadowNAF.Maj_disjoint_mask_invariance
#print axioms ShadowNAF.Ch_e6_modular_cancel

-- Trichotomy (Theorem 10, 12b, 23)
#print axioms ShadowNAF.theorem10_carry_free
#print axioms ShadowNAF.theorem10_exact
#print axioms ShadowNAF.theorem10_no_below
#print axioms ShadowNAF.theorem10_has_below
#print axioms ShadowNAF.theorem12b_iff
#print axioms ShadowNAF.theorem23_Sigma0
#print axioms ShadowNAF.theorem23_Sigma1

-- Theorem 34c
#print axioms ShadowNAF.theorem34c_shr_tail_lock
#print axioms ShadowNAF.theorem34c_ones_run_saturation

-- Ladder (Theorem 3, 4, 6)
#print axioms ShadowNAF.theorem4_step
#print axioms ShadowNAF.theorem6_le_Mstar
#print axioms ShadowNAF.theorem4_6_surjective
#print axioms ShadowNAF.theorem3_extinction_rot7_18
#print axioms ShadowNAF.theorem3_extinction_sigma0

-- Theorem 7, Lemma 14a, Theorem 29
#print axioms ShadowNAF.theorem7_general
#print axioms ShadowNAF.theorem7_sigma0_p0
#print axioms ShadowNAF.lemma14a_distinct_eq
#print axioms ShadowNAF.theorem29_general_upper_bound
#print axioms ShadowNAF.theorem29_disjoint_exact
#print axioms ShadowNAF.theorem29_overlap_counterexample

-- Theorem B4
#print axioms ShadowNAF.B4_linear_secDeriv_zero
#print axioms ShadowNAF.B4_allOnes_Sigma0_collapse
#print axioms ShadowNAF.B4_singleBit_Sigma0_ranks
#print axioms ShadowNAF.B4_singleBit_Sigma1_ranks

-- Chains (Theorem 8, 9, 10b/c, 11, 12c)
#print axioms ShadowNAF.theorem8_Cval_no_triple
#print axioms ShadowNAF.lemma10b_q1_two_term
#print axioms ShadowNAF.theorem10c_q1_gap_iff
#print axioms ShadowNAF.theorem9_sha256_super_extinction
#print axioms ShadowNAF.theorem9_sha256_q1_short_exact
#print axioms ShadowNAF.lemma11c_super_extinction_iff
#print axioms ShadowNAF.theorem11a_super_extinction
#print axioms ShadowNAF.lemma12c_ap_toggle

-- Fermat (§28, Theorem 28)
#print axioms ShadowNAF.fermat_ladder_gcd
#print axioms ShadowNAF.theorem28_six_classes
#print axioms ShadowNAF.theorem28_collapse_two_classes

-- A4Inverse (Explicit inverses, Theorem 32, §32 A4.5)
#print axioms ShadowNAF.Sigma0_inv_right
#print axioms ShadowNAF.Sigma1_inv_right
#print axioms ShadowNAF.sigma0_inv_right
#print axioms ShadowNAF.sigma1_inv_right
#print axioms ShadowNAF.theorem32_sigma0_mitm_dual
#print axioms ShadowNAF.A4_5_sigma1_msb_mem
#print axioms ShadowNAF.A4_sigma1_inv_B2_only_p0

-- Supplements (Lemma 13, Theorem 2bis/5, Lemma 19, Lemma 23, B4 w=31)
#print axioms ShadowNAF.lemma13a_two_step_carry_free
#print axioms ShadowNAF.theorem2bis_explicit_two_term
#print axioms ShadowNAF.theorem5_four_distinct
#print axioms ShadowNAF.lemma19_v2_two_term
#print axioms ShadowNAF.corollary19a_Sigma0
#print axioms ShadowNAF.corollary19a_Sigma1
#print axioms ShadowNAF.lemma23_attained_maxGap3
#print axioms ShadowNAF.lemma23_Sigma0_max_and_extinction
#print axioms ShadowNAF.B4_weight31_Sigma0_ge_3
#print axioms ShadowNAF.B4_weight31_Sigma1_ge_3

-- CrossGate (Track 1: M-Cross, Ch-Cross, Ch-EqChain, C1/C2, Active-Affine Collapse)
#print axioms ShadowNAF.fa_realizable_exact_33
#print axioms ShadowNAF.maj_cross_2round_bv32
#print axioms ShadowNAF.maj_2round_closed_form_exact
#print axioms ShadowNAF.maj_3round_2round_complete
#print axioms ShadowNAF.ch_cross_3round_unary_sound
#print axioms ShadowNAF.ch_eq_chain_3round
#print axioms ShadowNAF.ch_eq_chain_pappa_bv32
#print axioms ShadowNAF.ch_3round_closed_form_exact
#print axioms ShadowNAF.carry_absorb_passive_iff
#print axioms ShadowNAF.sigma_ch_star_conflict
#print axioms ShadowNAF.active_affine_collapse_maj
#print axioms ShadowNAF.active_affine_collapse_ch
#print axioms ShadowNAF.affine_closure_xor3
#print axioms ShadowNAF.active_affine_collapse_fa
#print axioms ShadowNAF.passive_non_affine_counterexample-- LowNAF (Track 2: Carry-Pinning, Run-NAF, Q_sigma1 Collapse, Q=0 Impossibility, 1D Kernels)
#print axioms ShadowNAF.xor_diff_pinning_iff
#print axioms ShadowNAF.linear_mod_diff_iff
#print axioms ShadowNAF.runCount32_xor_le
#print axioms ShadowNAF.runCount_le_signed_weight
#print axioms ShadowNAF.runStarts_naf_realizable
#print axioms ShadowNAF.Q_sigma1_carry_run_collapse_exact
#print axioms ShadowNAF.sigma1_shr_zero_wt1_family
#print axioms ShadowNAF.sigma0_shr_zero_wt1_family
#print axioms ShadowNAF.long_run_J4_witnesses
#print axioms ShadowNAF.no_weight1_Q_sigma1_cancel
#print axioms ShadowNAF.no_weight1_Q_neg_sigma0_cancel
#print axioms ShadowNAF.ker_I_xor_sigma0_exact
#print axioms ShadowNAF.ker_I_xor_sigma1_exact

-- SemiBijective (Track 3: Universal Sparse Δσ₀, Round Bijection, t*=k_L+15, t**=k_L+16 σ₀⁻¹, Sharpness)
#print axioms ShadowNAF.sparse_linear_mod_diff
#print axioms ShadowNAF.sparse_sigma0_mod_diff
#print axioms ShadowNAF.sigma0_sparse_param_counts
#print axioms ShadowNAF.sha256RoundBwd_fwd
#print axioms ShadowNAF.sha256RoundFwd_bwd
#print axioms ShadowNAF.prefix_boundary_semibijection
#print axioms ShadowNAF.prefix_boundary_sparse_iff
#print axioms ShadowNAF.state_absorbed_sigma0_inv_semibijection
#print axioms ShadowNAF.corollary_3A_zero_pinning
#print axioms ShadowNAF.corollary_3B_msb_pinning
#print axioms ShadowNAF.corollary_3C_shr0_p0_pinning
#print axioms ShadowNAF.sharpness_f_kL_breaks_absorption

-- ProbTail (Track 4: p=2^-r Gates, P-Rank, Mod-Add NB, 7-Round A4.5 Iff, β_msg=11/12)
#print axioms ShadowNAF.maj_exact_prob_law
#print axioms ShadowNAF.ch_exact_prob_law
#print axioms ShadowNAF.xor3_exact_prob_law
#print axioms ShadowNAF.fa_exact_prob_law
#print axioms ShadowNAF.prank_multiturn_gain
#print axioms ShadowNAF.mod_add_diff_exact
#print axioms ShadowNAF.mod_add_nb_preserves_diff
#print axioms ShadowNAF.xor_nb_breaks_active_diff_witness
#print axioms ShadowNAF.low12_nb_no_msb_carry
#print axioms ShadowNAF.a45_target_injective_iff
#print axioms ShadowNAF.a45_7round_tail_path_iff
#print axioms ShadowNAF.a45_sigma1_msb_taps_disjoint
#print axioms ShadowNAF.a45_msg_sigma1_budget_exact

-- CDCLT (Track 5: GF(2)-Farkas, XOR Cancellation, MSB Basis Completeness + O(Δ) Backtracking, A4Inverse RREF)
#print axioms ShadowNAF.farkas_conflict_sound
#print axioms ShadowNAF.farkas_unit_prop_sound
#print axioms ShadowNAF.combineRev_xor
#print axioms ShadowNAF.farkas_xor_cancels_shared_pivot_witness
#print axioms ShadowNAF.incBasis_backtrack_exact
#print axioms ShadowNAF.incInsert_preserves_inv
#print axioms ShadowNAF.incBasis_conflict_complete
#print axioms ShadowNAF.a4_inv_row_farkas_exact
#print axioms ShadowNAF.sha256_a4_farkas_exact
#print axioms ShadowNAF.sha256_Sigma_inv_row_weight_17

-- ParityInjector (Synthesis #1, #2, #3 CPL, #4 Backward-Mirror Lock)
#print axioms ShadowNAF.prefix_comp_step_invariance
#print axioms ShadowNAF.prefix_comp_24r_exact
#print axioms ShadowNAF.parity_decoupled_7round_tail
#print axioms ShadowNAF.fixed_diff_xor_invariance
#print axioms ShadowNAF.fixed_diff_kernel_preserves_f
#print axioms ShadowNAF.fixed_diff_kernel_subspace
#print axioms ShadowNAF.fixed_diff_kernel_exact_dims
#print axioms ShadowNAF.maj_cpl_exact_10_and_zero_2eq
#print axioms ShadowNAF.ch_cpl_exact_10_and_zero_2eq
#print axioms ShadowNAF.cpl_hidden_parity_rules_sound
#print axioms ShadowNAF.canonRed_xor_linear
#print axioms ShadowNAF.a45_Sigma0_msb_taps_disjoint
#print axioms ShadowNAF.a45_mirror_target_injective_iff
#print axioms ShadowNAF.a45_backward_mirror_iff
