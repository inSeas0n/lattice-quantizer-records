/-!
# Negative-Control Certificate for `NR16SeparationCert`

MUST fail to compile (`lean` exit code != 0).
Attempts to claim that the coarse `L = 2` upper bound separates `NR_16` from `BW_16`,
which is strictly FALSE (`0.0683997 > 0.0681242`).
-/

namespace NR16SeparationCertNeg

def gNR16L2UbNum : Nat := 248070657308315996141540
def gNR16L2UbDen : Nat := 3626777458843887524118528
def gBW16LbNum : Nat := 68124209041980
def gBW16LbDen : Nat := 1000000000000000

theorem impossible_l2_separation :
    gNR16L2UbNum * gBW16LbDen < gBW16LbNum * gNR16L2UbDen := by
  decide

end NR16SeparationCertNeg
