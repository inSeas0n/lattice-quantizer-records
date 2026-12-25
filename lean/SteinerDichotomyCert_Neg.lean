/-!
# Negative-Control Certificate for `SteinerDichotomyCert`

MUST fail to compile (`lean` exit code != 0).
Attempts to claim that unstretched `s = 1` lies inside the constant-topology Voronoi phase
`(sqrt(7/6), sqrt(6/5))` (which is FALSE since `1^2 = 1 < 7/6`) and that `Lambda_17*` has
isotropic minimal-shell eigenvalues `eig_oct = eig_bw` (`1032 = 1272`, FALSE).
-/

namespace SteinerDichotomyCertNeg

/-- FALSE claim: unstretched `s = 1` satisfies `7/6 < 1^2` and `1032 = 1272`. -/
theorem impossible_n17_isotropic_and_unstretched_in_phase :
    7 * 1 < 6 * 1 ∧ (1032 : Nat) = 1272 := by
  decide

end SteinerDichotomyCertNeg
