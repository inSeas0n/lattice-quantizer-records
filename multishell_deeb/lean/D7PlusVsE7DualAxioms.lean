import LatticeQuantizer.D7PlusVsE7Dual

/-! Axiom audit for the 100% pure-Lean Zero-Monte-Carlo `G(D_7^+) < G(E_7^*)` formalization.
Every headline theorem must depend ONLY on `propext`, `Classical.choice`, `Quot.sound`. -/

open LatticeQuantizer

#print axioms LatticeQuantizer.e7DualGram_det
#print axioms LatticeQuantizer.e7DualGram_dual_even_E7
#print axioms LatticeQuantizer.gram_e7DualBasis
#print axioms LatticeQuantizer.exists_e7Dual_basis
#print axioms LatticeQuantizer.e7Dual_shell56_inner_products
#print axioms LatticeQuantizer.cap_empty_of_one_le
#print axioms LatticeQuantizer.cap_inter_subset_mid_cap
#print axioms LatticeQuantizer.cap_disjoint_of_neg_inner
#print axioms LatticeQuantizer.s6_cap_fraction_poly
#print axioms LatticeQuantizer.bathtub_radial_lb
#print axioms LatticeQuantizer.e7Dual_G_lb
#print axioms LatticeQuantizer.d7PlusSet_not_lattice
#print axioms LatticeQuantizer.d7Plus_exact_volume
#print axioms LatticeQuantizer.d7Plus_exact_G
#print axioms LatticeQuantizer.G_d7Plus_eq_periodic_nsm
#print axioms LatticeQuantizer.d7Plus_lt_e7Dual_zero_mc
#print axioms LatticeQuantizer.d7Plus_periodic_nsm_lt_e7Dual
#print axioms LatticeQuantizer.d7Plus_lt_e7Dual_strict
#print axioms LatticeQuantizer.d7Plus_lt_e7Dual_concrete
