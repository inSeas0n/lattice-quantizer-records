import LatticeQuantizer.D7PlusVsE7Dual

/-! Negative-control test (NOT part of default build):
Demonstrates that claiming a margin of `15 / 1000000 = 1.5 × 10^-5` against the
closed-form Bathtub lower bound `72747945969 / 10^12 = 0.072747945969` is strictly FALSE
(the certified Bathtub margin is `~1.39778 × 10^-5 < 1.5 × 10^-5`), so Lean MUST reject
this file with exit code != 0. -/

open LatticeQuantizer

theorem overclaimed_bathtub_margin_false :
    G_d7Plus + (15 / 1000000 : ℝ) < (72747945969 / 1000000000000 : ℝ) := by
  rw [d7Plus_exact_G]
  norm_num
