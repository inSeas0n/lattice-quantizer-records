/-!
# Negative-Control Certificate for `D7PlusSeparationCert`

MUST fail to compile (`lean` exit code != 0).
Attempts to claim that the closed-form `E_7^*` lower bound exceeds `G(D_7^+)` by
more than `1.5 × 10^-5`, which is strictly FALSE (`0.072747945969 - 0.072733968099 ≈ 1.3978 × 10^-5 < 1.5 × 10^-5`).
-/

namespace D7PlusSeparationCertNeg

def gD7PlusNum : Nat := 178751
def gD7PlusDen : Nat := 2457600
def gE7DualCertLbNum : Nat := 72747945969
def gE7DualCertLbDen : Nat := 1000000000000

theorem impossible_15e6_margin :
    gD7PlusNum * gE7DualCertLbDen * 1000000 + 15 * gD7PlusDen * gE7DualCertLbDen <
      gE7DualCertLbNum * gD7PlusDen * 1000000 := by
  decide

end D7PlusSeparationCertNeg
