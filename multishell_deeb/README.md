# Multi-Shell Deeb Local Optimality Certification (Track 1A)

Zero-Monte-Carlo, zero-external-covering-radius-theorem computer-assisted local optimality
certification for three 22D–23D lattice quantizers:

- Primal laminated lattice **$\Lambda_{22}$** (single-shell Deeb theorem; requires zero new Lean theorems)
- Dual laminated lattice **$\Lambda_{23}^{\ast}$** (multi-shell Deeb theorem + Arb Reverse Facet Stratification)
- Dual laminated lattice **$\Lambda_{22}^{\ast}$** (multi-shell Deeb theorem + Arb Reverse Facet Stratification)

## Certified Results Summary

All lower bounds (`theta_lb`, `lam_eff`, `Deeb RHS_lb`, `margin`) are **downward-truncated** from
`python-flint 0.9.0` Arb ball lower endpoints (`x.lower()`); all upper bounds (`G_ub`) are
**upward-rounded** from 400-bit Arb upper endpoints (`x.upper()`) produced by unmodified
`6/clank-lab` `check_pair.py` + `count_norms.c`. Every pass checks exact Arb `G_ub.upper() < RHS_lb.lower()`.

| Lattice | Mode | Cutoff $B$ | Full Vectors | `G_ub` (Pure DS, 400-bit Arb) | Certified `lam_eff` (unscaled) | `Deeb RHS_lb` | Certified Margin |
|---|---|---|---|---|---|---|---|
| **$\Lambda_{22}$** | Single-shell (`check_local.py` ACCEPT) | `11` (`10`) | `520,800,918` | `<= 0.0690322` (`<= 0.0694711`) | `4.0000000` | `>= 0.0711967` | **`>= +3.1356%`** (`+2.4840%`) |
| **$\Lambda_{23}^{\ast}$** | Multi-shell Reverse Facet Stratification | `35` | `372,681,514` | `<= 0.0692437` | `>= 3.4536779` | `>= 0.0703080` | **`>= +1.5370%`** |
| **$\Lambda_{22}^{\ast}$** | Multi-shell Reverse Facet Stratification | `53` (`51`) | `541,307,388` (`317,773,308`) | `<= 0.0687614` (`<= 0.0691514`) | `>= 3.1046512` | `>= 0.0692660` | **`>= +0.7339%`** (`+0.1657%`) |

Per-shell Arb-certified cone-volume lower bounds (all shells 100% single-orbit transitive under $\langle \Gamma, -I \rangle$ via exact integer BFS, with $S = 5$ and elementary $d_{\mathrm{unlisted}}^2$):

- **$\Lambda_{23}^{\ast}$** (`scale = 4`, `det_scaled = 4^22`, $R_{\mathrm{Babai}}^2 = 481/72$):
  - $r = 15/4$ ($N = 94{,}208$): $\theta(15/4) \ge 0.4314205$
  - $r = 4$ ($N = 93{,}150$): $\theta(4) \ge 0.1301125$
- **$\Lambda_{22}^{\ast}$** (`scale = 6`, `det_scaled = 6^22 / 12`, $R_{\mathrm{Babai}}^2 = 189/32$):
  - $r = 3$ ($N = 8{,}448$): $\theta(3) \ge 0.3104760$
  - $r = 11/3$ ($N = 124{,}416$): $\theta(11/3) \ge 0.3120564$
  - $r = 4$ ($N = 49{,}896$): $\theta(4) \ge 0.0168270$

Deterministic OS/BLAS-independent Pure-DeepLLL SHA-256 prefixes (`sha256(A)` / `sha256({"A","gens"})`):
- $\Lambda_{22}$: `56b94834f70c39b7` / `b41edf7f759e776c`
- $\Lambda_{23}^{\ast}$: `ebfa245240d7be10` / `2d8a562e207ae33d`
- $\Lambda_{22}^{\ast}$: `6649e44865d7222e` / `a8e6c8a9161a3c70`

## Upstream Provenance & Minimal Shims

- Vendored from `6/clank-lab@e3934ac3f21b2e4b8594bb6deeb8a4532352e809` (`results/locally-optimal-lattice-quantizers/`); upstream Apache-2.0 license preserved in `LICENSE_CLANK_LAB` and upstream README in `UPSTREAM_README.md`.
- **Unmodified upstream checkers** in `checks/`: `check_local.py`, `check_pair.py`, `count_norms.c`, `corrupt.py`, `identify.py`, `run.sh`.
- **Lean 4.36.0 compatibility shims** in `lean/`: updated `lean-toolchain` (`v4.34.0` -> `v4.36.0`), `lakefile.toml`, `lake-manifest.json`, and 4 minor upstream Mathlib v4.36 API adjustments (`Whiteness.lean`, `CdIdentity.lean`, `ConeDecomp.lean`, plus `set_option synthInstance.maxHeartbeats 80000 in` on `exists_isometries` in `Certificate.lean`).
- **New Lean 4 formalizations** exported from `LatticeQuantizer.lean`:
  - `lean/LatticeQuantizer/MultiShell.lean`: proves `sum_hJ_le_multishell`, `faceArea_eq_of_word`, `coneVol_sum_eq_of_transitive`, `mem_Z0_of_faceArea_pos`, `sum_coneVol_filter_Z0`, `c_lt_of_eq3_multishell`, `five_of_seven_eff`, and `certificate_endpoint_int_multishell` with **0 `sorry`** and **only** `[propext, Classical.choice, Quot.sound]` (audited by `MultiShellAxioms.lean`; invalid overlapping-shell negative control rejected by `MultiShellNeg.lean`).
  - `lean/LatticeQuantizer/NR16VsBW16.lean`: proves measure-theoretic Dawson–Sankoff (`dawson_sankoff_measure`), exact Construction-A sign-flip and `1/12` base integration, simultaneous same-sign reduction (`binary_diff_simultaneous_same_sign`), exact $`r^{16}`$ monotone subinterval integration (`radial_monotone_subinterval_lb`), and the strict endpoint `nr16_lt_bw16_certified_endpoint` with **0 `sorry`** and **only** `[propext, Classical.choice, Quot.sound]` (audited by `NR16VsBW16Axioms.lean`; insufficient `L = 2` negative control rejected by `NR16VsBW16Neg.lean`).
  - `lean/LatticeQuantizer/D7PlusVsE7Dual.lean`: 100% pure-Lean 4.36.0 + Mathlib closed-form zero-MC proof of $G(D_7^+) = \frac{178{,}751}{2{,}457{,}600} < \frac{72{,}747{,}945{,}969}{10^{12}} < G(E_7^{\ast})$ across 19 exported theorems (`e7DualGram_det`, `e7DualGram_dual_even_E7`, `gram_e7DualBasis`, `exists_e7Dual_basis`, `e7Dual_shell56_inner_products`, `cap_empty_of_one_le`, `cap_inter_subset_mid_cap`, `cap_disjoint_of_neg_inner`, `s6_cap_fraction_poly`, `bathtub_radial_lb`, `e7Dual_G_lb`, `d7PlusSet_not_lattice`, `d7Plus_exact_volume`, `d7Plus_exact_G`, `G_d7Plus_eq_periodic_nsm`, `d7Plus_lt_e7Dual_zero_mc`, `d7Plus_periodic_nsm_lt_e7Dual`, `d7Plus_lt_e7Dual_strict`, `d7Plus_lt_e7Dual_concrete`) with zero Arb, zero C++, zero discretization, **0 `sorry`**, **0 warnings** under `-D warningAsError=true`, and **only** `[propext, Classical.choice, Quot.sound]` (audited by `D7PlusVsE7DualAxioms.lean`; overclaimed `1.5e-5` margin negative control rejected by `D7PlusVsE7DualNeg.lean`).

## Reproduction Commands

```bash
# 1. Lean 4 build, axiom audits, and failing negative controls
(cd multishell_deeb/lean && lake build LatticeQuantizer Challenge && lake env lean MultiShellAxioms.lean && lake env lean NR16VsBW16Axioms.lean && lake env lean D7PlusVsE7DualAxioms.lean)
(cd multishell_deeb/lean && ! lake env lean MultiShellNeg.lean)      # MUST exit non-zero (unsolved goals: False)
(cd multishell_deeb/lean && ! lake env lean NR16VsBW16Neg.lean)      # MUST exit non-zero (unsolved goals: False)
(cd multishell_deeb/lean && ! lake env lean D7PlusVsE7DualNeg.lean)  # MUST exit non-zero (unsolved goals: False)

# 2. Build C shell enumerators (for full Arb recomputation) and install optional Arb dependencies
cc -O3 -fopenmp -o multishell_deeb/checks/count_norms multishell_deeb/checks/count_norms.c -lm
cc -O3 -o multishell_deeb/checks/enumerate_shells multishell_deeb/checks/enumerate_shells.c -lm
uv sync --extra arb

# 3. Unmodified check_local.py (Lambda22 ACCEPT) and unmodified check_pair.py (all 3 ACCEPT)
uv run python multishell_deeb/checks/check_local.py multishell_deeb/checks/certs/Lambda22.json
uv run python multishell_deeb/checks/check_pair.py --counter multishell_deeb/checks/count_norms --threads 16 --prec 400 multishell_deeb/checks/pair/Lambda22.json
uv run python multishell_deeb/checks/check_pair.py --counter multishell_deeb/checks/count_norms --threads 16 --prec 400 multishell_deeb/checks/pair/Lambda23dual.json
uv run python multishell_deeb/checks/check_pair.py --counter multishell_deeb/checks/count_norms --threads 16 --prec 400 multishell_deeb/checks/pair/Lambda22dual.json

# 4. End-to-end Arb Reverse Facet Stratification & proof receipt regeneration (~6 min total)
uv run python multishell_deeb/checks/check_facet_arb.py

# 5. Fast CPU verification of receipts, check_local invariants, and Lean hygiene (no Arb build required)
uv run pytest -v tests/test_v12_breakthroughs.py
```
