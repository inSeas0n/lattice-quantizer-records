import LatticeQuantizer.NR16VsBW16

/-! Negative-control test (NOT part of default build):
Demonstrates that using the insufficient `L = 2` upper bound
(`G_NR16_L2_ub = 248070657308315996141540 / 3626777458843887524118528 ≈ 0.0683997`)
cannot separate `NR_16` from `BW_16`, so Lean MUST reject this file (exit code != 0). -/

open LatticeQuantizer

theorem l2_insufficient_refinement_cannot_separate :
    ((248070657308315996141540 : ℝ) / (3626777458843887524118528 : ℝ)) <
      ((gBW16LbNum : ℝ) / (gBW16LbDen : ℝ)) := by
  unfold gBW16LbNum gBW16LbDen
  norm_num
