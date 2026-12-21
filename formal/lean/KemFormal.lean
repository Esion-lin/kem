import KemFormal.AlgebraicStates
import KemFormal.SubGaussian
import KemFormal.MomentAndKraft
import KemFormal.ChallengeAndReduction
import KemFormal.ParameterCertificates

/-!
# Root Formal Verification Manifest & Axiom Audit

Importing all five machine-checked modules and auditing axioms for every top-level theorem
(confirming ZERO `sorryAx` and ZERO custom axioms — only Lean 4's standard core axioms).
-/

#print axioms KemFormal.ntru_completion_mod_D
#print axioms KemFormal.layer1_congruence
#print axioms KemFormal.layer2_congruence
#print axioms KemFormal.layer2_projected_congruence
#print axioms KemFormal.exact_reconstruction
#print axioms KemFormal.ntru_projection_determinant
#print axioms KemFormal.lagrange_spectral_identity
#print axioms KemFormal.lagrange_spectral_identity_rational
#print axioms KemFormal.orientation_inverse_exact
#print axioms KemFormal.width3_taylor_dominance
#print axioms KemFormal.width3_taylor_tight_at_1
#print axioms KemFormal.width4_cosh_factorial_dominance
#print axioms KemFormal.width4_cosh_product_identity
#print axioms KemFormal.moment_quadratic_exponent_bound
#print axioms KemFormal.four_lift_dominance
#print axioms KemFormal.kraft_list_size_bound
#print axioms KemFormal.greedy_prepend_preserves_list_bound
#print axioms KemFormal.width3_embedding_exact
#print axioms KemFormal.width3_embedding_injective
#print axioms KemFormal.width3_embedding_surjective
#print axioms KemFormal.width4_row_signed_embedding_exact
#print axioms KemFormal.width4_row_signed_embedding_injective
#print axioms KemFormal.width4_row_signed_embedding_surjective
#print axioms KemFormal.projected_evolution_leakage_induction
#print axioms KemFormal.projected_evolution_error_induction
#print axioms KemFormal.sumPrefix_linear_identity
#print axioms KemFormal.seven_hop_cca2_triangle
#print axioms KemFormal.kem824_body_exact
#print axioms KemFormal.kem875_body_exact
#print axioms KemFormal.kem797_body_exact
#print axioms KemFormal.prop1_nonunit_129
#print axioms KemFormal.prop1_nonunit_193
#print axioms KemFormal.prop1_nonunit_111
#print axioms KemFormal.lemma3_kem824
#print axioms KemFormal.lemma3_kem875
#print axioms KemFormal.lemma3_kem797
#print axioms KemFormal.path_rounding_factor_bound
#print axioms KemFormal.tape_exhaustion_bounds
#print axioms KemFormal.dfr_kem824_lt_2_neg_200_27
#print axioms KemFormal.dfr_kem797_lt_2_neg_200_57
#print axioms KemFormal.kem875_p_acc_lower
#print axioms KemFormal.kem875_retry_exhaustion_bound
#print axioms KemFormal.dfr_kem875_lt_2_neg_200_61
#print axioms KemFormal.cross_cov_128bit_no_overflow
