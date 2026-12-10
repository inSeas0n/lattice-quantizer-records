/-!
# Negative Soundness Control for `LatticeQuantizerCRN`

MUST FAIL Lean 4.36.0 typechecking (`exit code != 0`):
Attempts to claim that an arbitrary non-unimodular integer matrix (here `V = 2 * I`)
is invertible modulo `M = 2^53` on all torus points `r ∈ {0, ..., M-1}^n`.
Because `det(2 * I) = 2` is NOT a unit mod `2^53`, `r = 2^52` maps to `0 mod 2^53`,
collapsing `0` and `2^52` (destroying torus uniformity).
-/

namespace LatticeQuantizerCRN_Neg

def badDouble (M : Int) (r : Int) : Int := (2 * r) % M

-- False claim: multiplying by 2 is injective mod 2^53 (MUST FAIL!)
theorem false_non_unimodular_injective :
    ∀ r1 r2 : Int,
      0 ≤ r1 → r1 < (2 ^ 53 : Int) →
      0 ≤ r2 → r2 < (2 ^ 53 : Int) →
      badDouble (2 ^ 53 : Int) r1 = badDouble (2 ^ 53 : Int) r2 →
      r1 = r2 := by
  intro r1 r2 h1a h1b h2a h2b heq
  omega

end LatticeQuantizerCRN_Neg
