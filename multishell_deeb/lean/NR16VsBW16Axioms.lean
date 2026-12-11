import LatticeQuantizer.NR16VsBW16

/-! Axiom audit for the Zero-Monte-Carlo `G(NR_16) < G(BW_16)` formalization.
Every headline theorem must depend ONLY on `propext`, `Classical.choice`, `Quot.sound`. -/

open LatticeQuantizer

#print axioms LatticeQuantizer.dawson_sankoff_pointwise_int
#print axioms LatticeQuantizer.dawson_sankoff_pointwise_real
#print axioms LatticeQuantizer.sum_indicator_choose2
#print axioms LatticeQuantizer.dawson_sankoff_measure
#print axioms LatticeQuantizer.nr16_sign_flip_coord
#print axioms LatticeQuantizer.nr16_base_integral
#print axioms LatticeQuantizer.binary_diff_simultaneous_same_sign
#print axioms LatticeQuantizer.radial_monotone_subinterval_lb
#print axioms LatticeQuantizer.nr16_bw16_certified_margin
#print axioms LatticeQuantizer.nr16_lt_bw16_certified_endpoint
