import ChromaticDetailedBalance

/-!
# Axiom Audit for `ChromaticDetailedBalance`

Every theorem below must depend ONLY on the standard Lean 4 core axioms
`[propext, Classical.choice, Quot.sound]` (zero `sorryAx`, zero `Lean.ofReduceBool`,
zero `Lean.trustCompiler`, zero custom axioms).
-/

#print axioms ChromaticDetailedBalance.gram_quad_eq_normSq
#print axioms ChromaticDetailedBalance.gram_quad_nonneg
#print axioms ChromaticDetailedBalance.diag_dom_quad_nonneg
#print axioms ChromaticDetailedBalance.cholesky_dd_psd
#print axioms ChromaticDetailedBalance.chromatic_pinching_norm_sum
#print axioms ChromaticDetailedBalance.chromatic_pinching_quad_sum
#print axioms ChromaticDetailedBalance.chromatic_pinching_ceiling
#print axioms ChromaticDetailedBalance.bipartite_norm_preserved
#print axioms ChromaticDetailedBalance.bipartite_quad_negated
#print axioms ChromaticDetailedBalance.wh_cyclic_subgroup_commutes
#print axioms ChromaticDetailedBalance.wh3_four_coloring_valid
#print axioms ChromaticDetailedBalance.wh3_single_line_three_coloring
#print axioms ChromaticDetailedBalance.wh4_six_coloring_valid
#print axioms ChromaticDetailedBalance.kn_even_one_factorization_valid
#print axioms ChromaticDetailedBalance.gm3_chromatic_number_seven
#print axioms ChromaticDetailedBalance.reciprocal_kernel_hadamard_exact
#print axioms ChromaticDetailedBalance.jMinusI_all_ones_eig
#print axioms ChromaticDetailedBalance.jMinusI_orth_eig
#print axioms ChromaticDetailedBalance.jMinusI_spectral_lower_bound
#print axioms ChromaticDetailedBalance.prime_power_strict_separation_arith
#print axioms ChromaticDetailedBalance.witM_first_principles
#print axioms ChromaticDetailedBalance.witM_rayleigh
#print axioms ChromaticDetailedBalance.witM_global_lower_bound
#print axioms ChromaticDetailedBalance.su3_gellmann_strictly_beats_all_chiral_wh3
